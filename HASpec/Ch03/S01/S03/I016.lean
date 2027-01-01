module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialLeftCone simplicialOvercategory
  simplicialOvercategoryHomEquiv simplicialOvercategoryProjection simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeFunctor simplicialUndercategoryChange
  simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse boundaryFirstVertex
  cylinderToPrefixJoin
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInl)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.1.3.16 (p. 347). Let `M` be a correspondence of
∞-operads with initial fiber `A`, and let `q : C ⟶ O` be a fibration of ∞-operads.
For a positive-dimensional simplex, fix a generalized-operad map
`g : M × Δ[n] ⟶ O` and a lift `f₀` on
`(A × Δ[n]) ∐_{A × ∂Δ[n]} (M × ∂Δ[n])`.
If its restriction to `A × Δ[n]` and to `M × σ` for every boundary simplex `σ`
preserves inert edges, and its restriction to `M × {0}` is an operadic
`q`-left Kan extension, then `f₀` extends to a generalized-operad map over `g`.

As in HA 3.1.2.3, the local Kan extension predicate uses the active comma
cones and the weak colimit comparison over `⟨1⟩`. -/
def operadicLeftKanBoundaryLifting : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let inlProj (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ => if h : k.val < M.arity then some ⟨⟨k.val, h⟩⟩ else none, rfl⟩
  let inrProj (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
          if h : M.arity ≤ k.val then
            some ⟨⟨k.val - M.arity, by have hk : k.val < M.arity + N.arity := k.isLt; omega⟩⟩
          else none, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {x | ∀ θ : ⦋1⦌ ⟶ n.unop,
        let e := s.app (op ⦋1⦌) (X.map θ.op x)
        active (e.map' 0 1)}
      map g x hx θ := by
        have hmap : X.map θ.op (X.map g x) = X.map (θ ≫ g.unop).op x := by
          rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, Quiver.Hom.op_unop]
        dsimp only
        rw [hmap]
        exact hx (θ ≫ g.unop) }
  let restrictAct {X Y : SSet.{u}} {s : X ⟶ FinitePointed.nerve.{u}}
      {t : Y ⟶ FinitePointed.nerve.{u}} (F : X ⟶ Y) (h : F ≫ t = s) :
      (actSub s : SSet.{u}) ⟶ (actSub t : SSet.{u}) :=
    Subcomplex.lift ((actSub s).ι ≫ F) fun n _ ⟨x, hx⟩ θ ↦ by
      rw [← hx]
      have hcomm : t.app (op ⦋1⦌) (Y.map θ.op (((actSub s).ι ≫ F).app n x)) =
          s.app (op ⦋1⦌) (X.map θ.op x.val) := by
        rw [← NatTrans.naturality_apply]
        change (((actSub s).ι ≫ F) ≫ t).app (op ⦋1⦌) ((actSub s).toSSet.map θ.op x) = _
        rw [Category.assoc, h]
        rfl
      dsimp only
      rw [hcomm]
      exact x.property θ
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiberToAct {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) :
      pullback s (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ⟶
        (actSub s : SSet.{u}) :=
    Subcomplex.lift (pullback.fst _ _) fun n _ ⟨x, hx⟩ θ ↦ by
      rw [← hx]
      have hcomm : s.app (op ⦋1⦌) (X.map θ.op ((pullback.fst s (SSet.const one)).app n x)) =
          FinitePointed.nerve.map (⦋1⦌.const ⦋0⦌ 0).op one := by
        rw [← NatTrans.naturality_apply]
        change (pullback.fst s (SSet.const one) ≫ s).app (op ⦋1⦌) _ = _
        rw [pullback.condition]
        rfl
      dsimp only
      rw [hcomm]
      change active (𝟙 (FinitePointed.obj 1))
      ext a
      exact Iff.rfl
  let isWeakOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pBar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct := restrictAct q rfl
    let p := simplicialRightConeDiagram.app K ≫ pBar
    let iC := fiberToAct (q ≫ r)
    let iO := fiberToAct r
    let qOne : pullback (q ≫ r) (SSet.const one) ⟶ pullback r (SSet.const one) :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    let hq : iC ≫ qAct = qOne ≫ iO := by
      apply (cancel_mono (actSub r).ι).1
      rw [Category.assoc, show qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q from rfl,
        ← Category.assoc, show iC ≫ (actSub (q ≫ r)).ι = pullback.fst _ _ from rfl,
        Category.assoc, show iO ≫ (actSub r).ι = pullback.fst _ _ from rfl,
        pullback.lift_fst]
    let cPBar := pullback (simplicialUndercategoryProjection pBar) iC
    let cP := pullback (simplicialUndercategoryProjection p) iC
    let oPBar := pullback (simplicialUndercategoryProjection (pBar ≫ qAct)) iO
    let oP := pullback (simplicialUndercategoryProjection (p ≫ qAct)) iO
    let cRes : cPBar ⟶ cP :=
      pullback.lift (pullback.fst _ _ ≫
        simplicialUndercategoryChange (r := p) pBar (simplicialRightConeDiagram.app K) (𝟙 _)
          (by rw [Category.comp_id]))
        (pullback.snd _ _) (by
          rw [Category.assoc, HigherToposTheory.simplicialUndercategoryChange_projection,
            Category.comp_id, pullback.condition])
    let oRes : oPBar ⟶ oP :=
      pullback.lift (pullback.fst _ _ ≫
        simplicialUndercategoryChange (r := p ≫ qAct) (pBar ≫ qAct) (simplicialRightConeDiagram.app K)
          (𝟙 _) (by rw [Category.comp_id, Category.assoc]))
        (pullback.snd _ _) (by
          rw [Category.assoc, HigherToposTheory.simplicialUndercategoryChange_projection,
            Category.comp_id, pullback.condition])
    let cPostP : cP ⟶ oP :=
      pullback.lift (pullback.fst _ _ ≫
        simplicialUndercategoryChange (r := p ≫ qAct) p (𝟙 _) qAct (Category.id_comp _))
        (pullback.snd _ _ ≫ qOne) (by
          rw [Category.assoc, HigherToposTheory.simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc, hq, ← Category.assoc])
    let cPostPBar : cPBar ⟶ oPBar :=
      pullback.lift (pullback.fst _ _ ≫
        simplicialUndercategoryChange (r := pBar ≫ qAct) pBar (𝟙 _) qAct (Category.id_comp _))
        (pullback.snd _ _ ≫ qOne) (by
          rw [Category.assoc, HigherToposTheory.simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc, hq, ← Category.assoc])
    let ψ : cPBar ⟶ pullback cPostP oRes :=
      pullback.lift cRes cPostPBar (by
        apply pullback.hom_ext
        · rw [Category.assoc cRes cPostP, Category.assoc cPostPBar oRes]
          dsimp only [cPostP, oRes]
          rw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc cRes,
            ← Category.assoc cPostPBar]
          dsimp only [cRes, cPostPBar]
          simp only [pullback.lift_fst, Category.assoc,
            HigherToposTheory.simplicialUndercategoryChange_comp, Category.id_comp,
            Category.comp_id]
        · simp only [cRes, cPostP, cPostPBar, oRes, Category.assoc, pullback.lift_snd_assoc,
            pullback.lift_snd])
    trivialKanFibrations ψ
  let IsConcatenation {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u})
      (G : (actSub s : SSet.{u}) ⊗ (actSub s : SSet.{u}) ⟶ (actSub s : SSet.{u})) : Prop :=
    ∃ (H₁ H₂ : ((actSub s : SSet.{u}) ⊗ (actSub s : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ X),
      SSet.ι₀ ≫ H₁ = G ≫ (actSub s).ι ∧
      SSet.ι₁ ≫ H₁ = CartesianMonoidalCategory.fst _ _ ≫ (actSub s).ι ∧
      SSet.ι₀ ≫ H₂ = G ≫ (actSub s).ι ∧
      SSet.ι₁ ≫ H₂ = CartesianMonoidalCategory.snd _ _ ≫ (actSub s).ι ∧
      ∀ (x y : (actSub s : SSet.{u}) _⦋0⦌) (M N : FinitePointed.{u}),
        s.app (op ⦋0⦌) x.val = ComposableArrows.mk₀ M →
        s.app (op ⦋0⦌) y.val = ComposableArrows.mk₀ N →
        let e₁ := CartesianMonoidalCategory.lift (SSet.const (x, y)) (𝟙 (Δ[1] : SSet.{u})) ≫ H₁
        let e₂ := CartesianMonoidalCategory.lift (SSet.const (x, y)) (𝟙 (Δ[1] : SSet.{u})) ≫ H₂
        (e₁ ≫ s = nerveEdge (inlProj M N) ∧ IsCocartesianEdge s e₁) ∧
        (e₂ ≫ s = nerveEdge (inrProj M N) ∧ IsCocartesianEdge s e₂)
  let isOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pBar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    ∀ (G : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u})),
      IsConcatenation (q ≫ r) G →
      ∀ c : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
        isWeakOperadicColimit r q
          (pBar ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const c) ≫ G)
  let coneEdge (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
      (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) ≫ cylinderToPrefixJoin _
  let isOperadFamily (B M : SSet.{u}) [B.Quasicategory] [M.Quasicategory]
      (p : M ⟶ FinitePointed.nerve.{u} ⊗ B) : Prop :=
    IsCategoricalFibration p ∧
    (∀ (b : B _⦋0⦌) (X Y : FinitePointed.{u}) (f : X ⟶ Y), inert f →
      ∀ x : M _⦋0⦌, p.app (op ⦋0⦌) x = (ComposableArrows.mk₀ X, b) →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ M,
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
          e ≫ p = CartesianMonoidalCategory.lift (nerveEdge f) (SSet.const b) ∧
          IsCocartesianEdge p e) ∧
    (∀ (b : B _⦋0⦌) (N : FinitePointed.{u})
      (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ M),
      (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ c ≫ p).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = (ComposableArrows.mk₀ N, b) →
      (∀ i : ULift.{u} (Fin N.arity),
        IsCocartesianEdge p (coneEdge N i ≫ c) ∧
        coneEdge N i ≫ c ≫ p =
          CartesianMonoidalCategory.lift (nerveEdge (ρ N i)) (SSet.const b)) →
      IsRelativeLimitDiagram p c) ∧
    (∀ b : B _⦋0⦌,
      let fiberB : SSet.{u} :=
        pullback p (CartesianMonoidalCategory.lift (𝟙 FinitePointed.nerve.{u}) (SSet.const b))
      ∃ (_ : fiberB.Quasicategory), isInfinityOperad fiberB (pullback.snd _ _))
  let isOperadicLeftKan {M C O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (rM : M ⟶ FinitePointed.nerve.{u}) (p : M ⟶ (Δ[1] : SSet.{u}))
      (F : M ⟶ C) (hF : F ≫ q ≫ r = rM) : Prop :=
    let MAct := actSub rM
    let FAct := restrictAct F hF
    ∀ B : (MAct : SSet.{u}) _⦋0⦌,
      p.app (op ⦋0⦌) B.val = stdSimplex.obj₀Equiv.symm 1 →
      let kLeft := simplicialOvercategoryProjection (SSet.const B : (Δ[0] : SSet.{u}) ⟶ MAct) ≫
        MAct.ι ≫ p
      let kRight : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      let overCone : simplicialRightCone (simplicialOvercategory (SSet.const B)) ⟶ (MAct : SSet.{u}) :=
        (simplicialOvercategoryHomEquiv (SSet.const B) _ (𝟙 _)).val
      isOperadicColimit r q (simplicialRightConeFunctor.map (pullback.fst kLeft kRight) ≫ overCone ≫ FAct)
  ∀ (C O M : SSet.{u}) [C.Quasicategory] [O.Quasicategory] [M.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (p : M ⟶ FinitePointed.nerve.{u} ⊗ (Δ[1] : SSet.{u})),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    isOperadFamily (Δ[1] : SSet.{u}) M p →
    ∀ m : ℕ,
      let vertexZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      let A := pullback (p ≫ snd _ _) vertexZero
      let a : A ⟶ M := pullback.fst _ _
      let s := p ≫ fst _ _
      let D : SSet.{u} := Δ[m + 1]
      let B : SSet.{u} := ∂Δ[m + 1]
      let glued := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) a (boundary (m + 1)).ι
      let structureMap := fst M D ≫ s
      let atZero : M ⟶ glued.pt :=
        lift (𝟙 M) (SSet.const (boundaryFirstVertex m)) ≫ glued.inl
      ∀ (g : M ⊗ D ⟶ O) (f₀ : glued.pt ⟶ C),
        ∀ (hg : isOperadMap structureMap r g) (hcomm : f₀ ≫ q = glued.ι ≫ g),
        isOperadMap (fst A D ≫ a ≫ s) (q ≫ r) (glued.inr ≫ f₀) →
        (∀ (k : ℕ) (σ : (Δ[k] : SSet.{u}) ⟶ B), Mono σ →
          isOperadMap (fst M (Δ[k] : SSet.{u}) ≫ s) (q ≫ r)
            ((M ◁ σ) ≫ glued.inl ≫ f₀)) →
        isOperadicLeftKan r q s (p ≫ snd _ _) (atZero ≫ f₀) (by
          simp only [Category.assoc, atZero]
          rw [← Category.assoc f₀ q r, hcomm]
          simp only [Category.assoc, hg.1, glued.inl_ι_assoc, structureMap]
          change lift (𝟙 M) _ ≫ (𝟙 M ⊗ₘ (boundary (m + 1)).ι) ≫ fst M D ≫ s = s
          rfl) →
        ∃ f : M ⊗ D ⟶ C, glued.ι ≫ f = f₀ ∧ f ≫ q = g ∧
          isOperadMap structureMap (q ≫ r) f

end HASpec
