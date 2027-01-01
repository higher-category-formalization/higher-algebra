module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import HigherToposTheory.Chapter4.GeneralLeftExtension
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import LeanFormalizations.Quasicategories.PointFatJoinComparison

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv relativeSimplicialUndercategory
  simplicialOvercategory simplicialOvercategoryHomEquiv simplicialOvercategoryProjection
  simplicialRightCone simplicialRightConeDiagram simplicialRightConeFunctor
  simplicialRightConePoint simplicialUndercategoryProjection
  simplicialUndercategoryRelativeComparison trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open HigherToposTheory (LeftExtensionCylinder simplicialLeftCone simplicialUndercategoryChange)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (cylinderToPrefixJoin simplicialJoinInl)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 3.1.3.15 (pp. 346–347). The edge of algebras and its target
give a diagram on the mapping cylinder glued at time one. It factors through an
∞-category by a categorical equivalence. For every such factorization the induced
map to `N(Fin∗) × Δ¹` is a correspondence of ∞-operads, and the projection to `C`
is an operadic `q`-left Kan extension exactly when the given edge exhibits generation.

The generation test of 3.1.3.1 uses objects over `⟨1⟩`. The indexed test of 3.1.2.2,
as in 3.1.2.3, uses every object at time one and the active slice at time zero. -/
def GenerationAndOperadicLeftKanExtension : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
        activeEdge p (SSet.yonedaEquiv.symm (X.map e.op s))}
      map f s hs e := by
        have h := hs (e ≫ f.unop)
        rwa [op_comp, Functor.map_comp_apply] at h }
  let actMap {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
      (f : X ⟶ Y) (hf : f ≫ q = p) : (actSub p : SSet.{u}) ⟶ (actSub q : SSet.{u}) :=
    Subcomplex.lift ((actSub p).ι ≫ f) (by
      rintro n _ ⟨s, rfl⟩ e
      rcases s.2 e with ⟨M, N, g, hg, hact⟩
      refine ⟨M, N, g, ?_, hact⟩
      have hnat : Y.map e.op (((actSub p).ι ≫ f).app n s) = f.app (op ⦋1⦌) (X.map e.op s.1) :=
        (NatTrans.naturality_apply f e.op s.1).symm
      have hyon : SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (X.map e.op s.1)) =
          SSet.yonedaEquiv.symm (X.map e.op s.1) ≫ f :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      rw [hnat, hyon, Category.assoc, hf, hg])
  let ActFin : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
      activeEdge (𝟙 FinitePointed.nerve.{u})
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv α))
  let isOplus {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (G : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let Env : SSet.{u} :=
      pullback p (ActFin.ι ≫ evalAtVertex (vertex 0) FinitePointed.nerve.{u})
    let qEnv : Env ⟶ FinitePointed.nerve.{u} :=
      pullback.snd _ _ ≫ ActFin.ι ≫ evalAtVertex (vertex 1) FinitePointed.nerve.{u}
    let fib (M : FinitePointed.{u}) : SSet.{u} :=
      pullback qEnv (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let ind {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fib M ⟶ fib N) : Prop :=
      ∃ H : fib M ⊗ Δ[1] ⟶ Env,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        H ≫ qEnv = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ c : (fib M) _⦋0⦌, IsCocartesianEdge qEnv (lift (SSet.const c) (𝟙 _) ≫ H)
    let two : FinitePointed.{u} := FinitePointed.obj 2
    ∃ e : fib (FinitePointed.obj 1) ≅ (actSub p : SSet.{u}),
      e.hom ≫ (actSub p).ι = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      ∃ (F : ULift.{u} (Fin 2) → (fib two ⟶ fib (FinitePointed.obj 1)))
        (L : fib two ⟶ fib (FinitePointed.obj 1)),
        (∀ i, ind (ρ two i) (F i)) ∧ ind (β two) L ∧
          AreHomotopic (lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom)
  let isWeakOperadicColimit {C O : SSet.{u}} {sC : C ⟶ FinitePointed.nerve.{u}}
      {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hq : q ≫ r = sC)
      {K : SSet.{u}} (pBar : simplicialRightCone K ⟶ (actSub sC : SSet.{u})) : Prop :=
    let qAct : (actSub sC : SSet.{u}) ⟶ (actSub r : SSet.{u}) := actMap q hq
    let diag : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
    let comp := simplicialUndercategoryRelativeComparison diag pBar qAct
    let Base := relativeSimplicialUndercategory diag pBar qAct
    let BaseOne : Base.Subcomplex := fullSubcategory Base fun b ↦
      sC.app (op ⦋0⦌) ((actSub sC).ι.app (op ⦋0⦌)
        ((pullback.fst _ _ ≫ simplicialUndercategoryProjection (diag ≫ pBar)).app (op ⦋0⦌)
          (HomotopyCategory.objEquiv b))) = one
    trivialKanFibrations (pullback.snd comp BaseOne.ι)
  let isOperadicColimit {C O : SSet.{u}} {sC : C ⟶ FinitePointed.nerve.{u}}
      {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hq : q ≫ r = sC)
      {K : SSet.{u}} (pBar : simplicialRightCone K ⟶ (actSub sC : SSet.{u})) : Prop :=
    ∃ G, isOplus sC G ∧ ∀ c : (actSub sC : SSet.{u}) _⦋0⦌,
      isWeakOperadicColimit hq (pBar ≫ lift (𝟙 (actSub sC : SSet.{u})) (SSet.const c) ≫ G)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  -- The indexed condition uses the active subcomplex and concatenation of 3.1.2.3.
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
  let kanActSub {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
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
      (kanActSub s : SSet.{u}) ⟶ (kanActSub t : SSet.{u}) :=
    Subcomplex.lift ((kanActSub s).ι ≫ F) fun n _ ⟨x, hx⟩ θ ↦ by
      rw [← hx]
      have hcomm : t.app (op ⦋1⦌) (Y.map θ.op (((kanActSub s).ι ≫ F).app n x)) =
          s.app (op ⦋1⦌) (X.map θ.op x.val) := by
        rw [← NatTrans.naturality_apply]
        change (((kanActSub s).ι ≫ F) ≫ t).app (op ⦋1⦌) ((kanActSub s).toSSet.map θ.op x) = _
        rw [Category.assoc, h]
        rfl
      dsimp only
      rw [hcomm]
      exact x.property θ
  let fiberToAct {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) :
      pullback s (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ⟶
        (kanActSub s : SSet.{u}) :=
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
  let kanWeakColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pBar : simplicialRightCone K ⟶ (kanActSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct := restrictAct q rfl
    let p := simplicialRightConeDiagram.app K ≫ pBar
    let iC := fiberToAct (q ≫ r)
    let iO := fiberToAct r
    let qOne : pullback (q ≫ r) (SSet.const one) ⟶ pullback r (SSet.const one) :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    let hq : iC ≫ qAct = qOne ≫ iO := by
      apply (cancel_mono (kanActSub r).ι).1
      rw [Category.assoc, show qAct ≫ (kanActSub r).ι = (kanActSub (q ≫ r)).ι ≫ q from rfl,
        ← Category.assoc, show iC ≫ (kanActSub (q ≫ r)).ι = pullback.fst _ _ from rfl,
        Category.assoc, show iO ≫ (kanActSub r).ι = pullback.fst _ _ from rfl,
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
        · calc (cRes ≫ cPostP) ≫ pullback.fst _ _
              = cRes ≫ (cPostP ≫ pullback.fst _ _) := Category.assoc _ _ _
            _ = cRes ≫ (pullback.fst _ _ ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) p (𝟙 _) qAct (Category.id_comp _)) := by
                rw [pullback.lift_fst]
            _ = (cRes ≫ pullback.fst _ _) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) p (𝟙 _) qAct (Category.id_comp _) :=
                (Category.assoc _ _ _).symm
            _ = (pullback.fst _ _ ≫
                  simplicialUndercategoryChange (r := p) pBar (simplicialRightConeDiagram.app K) (𝟙 _)
                    (by rw [Category.comp_id])) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) p (𝟙 _) qAct (Category.id_comp _) := by
                rw [pullback.lift_fst]
            _ = pullback.fst _ _ ≫
                  (simplicialUndercategoryChange (r := p) pBar (simplicialRightConeDiagram.app K) (𝟙 _)
                    (by rw [Category.comp_id]) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) p (𝟙 _) qAct (Category.id_comp _)) :=
                Category.assoc _ _ _
            _ = pullback.fst _ _ ≫
                  (simplicialUndercategoryChange (r := pBar ≫ qAct) pBar (𝟙 _) qAct (Category.id_comp _) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) (pBar ≫ qAct)
                    (simplicialRightConeDiagram.app K) (𝟙 _) (by rw [Category.comp_id, Category.assoc])) := by
                rw [HigherToposTheory.simplicialUndercategoryChange_comp,
                  HigherToposTheory.simplicialUndercategoryChange_comp]
                congr 1
            _ = (pullback.fst _ _ ≫
                  simplicialUndercategoryChange (r := pBar ≫ qAct) pBar (𝟙 _) qAct (Category.id_comp _)) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) (pBar ≫ qAct)
                    (simplicialRightConeDiagram.app K) (𝟙 _) (by rw [Category.comp_id, Category.assoc]) :=
                (Category.assoc _ _ _).symm
            _ = (cPostPBar ≫ pullback.fst _ _) ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) (pBar ≫ qAct)
                    (simplicialRightConeDiagram.app K) (𝟙 _) (by rw [Category.comp_id, Category.assoc]) := by
                rw [pullback.lift_fst]
            _ = cPostPBar ≫ (pullback.fst _ _ ≫
                  simplicialUndercategoryChange (r := p ≫ qAct) (pBar ≫ qAct)
                    (simplicialRightConeDiagram.app K) (𝟙 _) (by rw [Category.comp_id, Category.assoc])) :=
                Category.assoc _ _ _
            _ = cPostPBar ≫ (oRes ≫ pullback.fst _ _) := by
                rw [pullback.lift_fst]
            _ = (cPostPBar ≫ oRes) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
        · calc (cRes ≫ cPostP) ≫ pullback.snd _ _
              = cRes ≫ (cPostP ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = cRes ≫ (pullback.snd _ _ ≫ qOne) := by rw [pullback.lift_snd]
            _ = (cRes ≫ pullback.snd _ _) ≫ qOne := (Category.assoc _ _ _).symm
            _ = pullback.snd _ _ ≫ qOne := by rw [pullback.lift_snd]
            _ = cPostPBar ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
            _ = cPostPBar ≫ (oRes ≫ pullback.snd _ _) :=
                congrArg (cPostPBar ≫ ·) (pullback.lift_snd _ _ _).symm
            _ = (cPostPBar ≫ oRes) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm)
    trivialKanFibrations ψ
  let IsConcatenation {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u})
      (G : (kanActSub s : SSet.{u}) ⊗ (kanActSub s : SSet.{u}) ⟶ (kanActSub s : SSet.{u})) : Prop :=
    ∃ (H₁ H₂ : ((kanActSub s : SSet.{u}) ⊗ (kanActSub s : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ X),
      SSet.ι₀ ≫ H₁ = G ≫ (kanActSub s).ι ∧
      SSet.ι₁ ≫ H₁ = CartesianMonoidalCategory.fst _ _ ≫ (kanActSub s).ι ∧
      SSet.ι₀ ≫ H₂ = G ≫ (kanActSub s).ι ∧
      SSet.ι₁ ≫ H₂ = CartesianMonoidalCategory.snd _ _ ≫ (kanActSub s).ι ∧
      ∀ (x y : (kanActSub s : SSet.{u}) _⦋0⦌) (M N : FinitePointed.{u}),
        s.app (op ⦋0⦌) x.val = ComposableArrows.mk₀ M →
        s.app (op ⦋0⦌) y.val = ComposableArrows.mk₀ N →
        let e₁ := CartesianMonoidalCategory.lift (SSet.const (x, y)) (𝟙 (Δ[1] : SSet.{u})) ≫ H₁
        let e₂ := CartesianMonoidalCategory.lift (SSet.const (x, y)) (𝟙 (Δ[1] : SSet.{u})) ≫ H₂
        (e₁ ≫ s = nerveEdge (inlProj M N) ∧ IsCocartesianEdge s e₁) ∧
        (e₂ ≫ s = nerveEdge (inrProj M N) ∧ IsCocartesianEdge s e₂)
  let kanColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pBar : simplicialRightCone K ⟶ (kanActSub (q ≫ r) : SSet.{u})) : Prop :=
    ∀ (G : (kanActSub (q ≫ r) : SSet.{u}) ⊗ (kanActSub (q ≫ r) : SSet.{u}) ⟶ (kanActSub (q ≫ r) : SSet.{u})),
      IsConcatenation (q ≫ r) G →
      ∀ c : (kanActSub (q ≫ r) : SSet.{u}) _⦋0⦌,
        kanWeakColimit r q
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
      (p : M ⟶ FinitePointed.nerve.{u} ⊗ (Δ[1] : SSet.{u})) (F : M ⟶ C)
      (hF : F ≫ q ≫ r = p ≫ CartesianMonoidalCategory.fst _ _) : Prop :=
    let rM := p ≫ CartesianMonoidalCategory.fst _ _
    let MAct := kanActSub rM
    let FAct := restrictAct F hF
    ∀ B : (MAct : SSet.{u}) _⦋0⦌,
      (p ≫ CartesianMonoidalCategory.snd _ _).app (op ⦋0⦌) B.val = stdSimplex.obj₀Equiv.symm 1 →
      let kLeft := simplicialOvercategoryProjection (SSet.const B : (Δ[0] : SSet.{u}) ⟶ MAct) ≫
        MAct.ι ≫ p ≫ CartesianMonoidalCategory.snd _ _
      let kRight : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      let overCone : simplicialRightCone (simplicialOvercategory (SSet.const B)) ⟶ (MAct : SSet.{u}) :=
        (simplicialOvercategoryHomEquiv (SSet.const B) _ (𝟙 _)).val
      kanColimit r q (simplicialRightConeFunctor.map (pullback.fst kLeft kRight) ≫ overCone ≫ FAct)
  ∀ (O C A B : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [A.Quasicategory] [B.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (sC : C ⟶ FinitePointed.nerve.{u})
    (sA : A ⟶ FinitePointed.nerve.{u}) (sB : B ⟶ FinitePointed.nerve.{u})
    (q : C ⟶ O) (i : A ⟶ B) (j : B ⟶ O),
    isInfinityOperad O r → isInfinityOperad C sC → isInfinityOperad A sA → isInfinityOperad B sB →
    ∀ (hq : isOperadFibration sC r q) (hi : isOperadMap sA sB i) (hj : isOperadMap sB r j),
      let AlgB := AlgOver r j q
      let AlgA := AlgOver r (i ≫ j) q
      let qAct : (actSub sC : SSet.{u}) ⟶ (actSub r : SSet.{u}) := actMap q hq.1.1
      let iAct : (actSub sA : SSet.{u}) ⟶ (actSub sB : SSet.{u}) := actMap i hi.1
      let jAct : (actSub sB : SSet.{u}) ⟶ (actSub r : SSet.{u}) := actMap j hj.1
      ∀ θ : (AlgB : SSet.{u}) ⟶ (AlgA : SSet.{u}),
        θ ≫ AlgA.ι ≫ pullback.fst _ _ = AlgB.ι ≫ pullback.fst _ _ ≫ (pre i).app C →
        ∀ (F : (AlgA : SSet.{u}) _⦋0⦌) (F' : (AlgB : SSet.{u}) _⦋0⦌)
          (f : Edge F (θ.app (op ⦋0⦌) F')),
          let mapF'Act : (actSub sB : SSet.{u}) ⟶ (actSub sC : SSet.{u}) :=
            actMap (map F'.1) (by
              have hw : map F'.1 ≫ q = j :=
                (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F'.1).w
              rw [← hq.1.1, ← Category.assoc, hw, hj.1])
          let η : A ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge ≫ AlgA.ι ≫ pullback.fst _ _)
          let isFree : Prop :=
            ∀ b : (actSub sB : SSet.{u}) _⦋0⦌, sB.app (op ⦋0⦌) ((actSub sB).ι.app (op ⦋0⦌) b) = one →
              let BOver := simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)
              let Kb : SSet.{u} := pullback iAct (simplicialOvercategoryProjection (SSet.const b))
              let canB : simplicialRightCone BOver ⟶ (actSub sB : SSet.{u}) :=
                (simplicialOvercategoryHomEquiv (SSet.const b) BOver (𝟙 BOver)).val
              let coneB : simplicialRightCone Kb ⟶ (actSub sB : SSet.{u}) :=
                simplicialRightConeFunctor.map (pullback.snd _ _) ≫ canB
              let coneO : simplicialRightCone Kb ⟶ (actSub r : SSet.{u}) := coneB ≫ jAct
              let αbar' : simplicialRightCone Kb ⟶ (actSub sC : SSet.{u}) := coneB ≫ mapF'Act
              ∃ G : simplicialRightCone (Kb ⊗ (Δ[1] : SSet.{u})) ⟶ (actSub sC : SSet.{u}),
                simplicialRightConeDiagram.app _ ≫ G ≫ (actSub sC).ι =
                  ((pullback.fst _ _ ≫ (actSub sA).ι) ▷ (Δ[1] : SSet.{u})) ≫ η ∧
                simplicialRightConePoint.app _ ≫ G = SSet.const (mapF'Act.app (op ⦋0⦌) b) ∧
                simplicialRightConeFunctor.map ι₁ ≫ G = αbar' ∧
                G ≫ qAct = simplicialRightConeFunctor.map (fst Kb (Δ[1] : SSet.{u})) ≫ coneO ∧
                isOperadicColimit hq.1.1 (simplicialRightConeFunctor.map ι₀ ≫ G)
          let D := LeftExtensionCylinder i
          let factors (h : D ⟶ C ⊗ Δ[1]) {M : SSet.{u}} (h' : D ⟶ M)
              (h'' : M ⟶ C ⊗ Δ[1]) : Prop :=
            h' ≫ h'' = h ∧ HigherToposTheory.SimplicialMap.IsCategoricalEquivalence h'
          ∃ h : D ⟶ C ⊗ Δ[1],
            LeftExtensionCylinder.prismIn i ≫ h = lift η (snd A Δ[1]) ∧
            LeftExtensionCylinder.targetIn i ≫ h = lift (map F'.1) (SSet.const (vertex 1)) ∧
            (∃ (M : SSet.{u}) (_ : M.Quasicategory) (h' : D ⟶ M) (h'' : M ⟶ C ⊗ Δ[1]),
              factors h h' h'') ∧
            ∀ (M : SSet.{u}) [M.Quasicategory] (h' : D ⟶ M) (h'' : M ⟶ C ⊗ Δ[1]),
              factors h h' h'' →
              let H := h'' ≫ fst C Δ[1]
              let p := lift (H ≫ q ≫ r) (h'' ≫ snd C Δ[1])
              isOperadFamily Δ[1] M p ∧
              isOperadMap (p ≫ fst _ _) (q ≫ r) H ∧
              (isFree ↔ isOperadicLeftKan r q p H (by simp [p]))

end HASpec
