module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge comp_evalAtVertex edgeSource edgeTarget evalAtVertex
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  relativeSimplicialUndercategory simplicialUndercategoryChange_projection
  simplicialUndercategoryProjection simplicialUndercategoryRelativeComparison
  simplicialUndercategoryRelativeComparison_fst trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin
  simplicialJoinInl simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.4.2.1 (p. 417). Let `q : C ⟶ O` be a fibration of ∞-operads over
a coherent ∞-operad `r : O ⟶ N(Fin∗)`, and let `A ∈ Alg_{/O}(C)` be a trivial `O`-algebra object
(Definition 3.2.1.7).

Then the forgetful functor `δ_A : Mod_A^O(C)^⊗ ⟶ C^⊗` (induced by the diagonal `O^⊗ ⟶ K_O`) is an
equivalence of ∞-operads (`isOperadMap (q_A ≫ r) s δ_A ∧ categoricalEquivalences δ_A`). -/
def operadicModulesOverTrivialAlgebra : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let semiInert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∀ x y : Option (ULift.{u} (Fin M.arity)),
      f.toFun x = some i → f.toFun y = some i → x = y
  let isNull {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ x : Option (ULift.{u} (Fin M.arity)), f.toFun x = none
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let add (M N : FinitePointed.{u}) : FinitePointed.{u} := FinitePointed.obj (M.arity + N.arity)
  let pr₁ (M N : FinitePointed.{u}) : add M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨⟨i, _⟩⟩ => if h : i < M.arity then some ⟨⟨i, h⟩⟩ else none, rfl⟩
  let pr₂ (M N : FinitePointed.{u}) : add M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨⟨i, hi⟩⟩ => if h : M.arity ≤ i then some ⟨⟨i - M.arity, by lia⟩⟩ else none, rfl⟩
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
  let semiInertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ semiInert f) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ σ = e →
        inertEdge p (stdSimplex.δ 0 ≫ σ) →
        (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), (stdSimplex.δ 1 ≫ σ) ≫ p = nerveEdge g ∧
          inert g) → inertEdge p (stdSimplex.δ 1 ≫ σ)
  let nullEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ isNull f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isFlatFibration {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    IsCategoricalFibration f ∧
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      categoricalEquivalences
        (pullback.map ((horn 2 1).ι ≫ σ) f σ f (horn 2 1).ι (𝟙 X) (𝟙 S)
          (by simp) (by simp))
  let actSub {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj d := {t | ∀ e : ⦋1⦌ ⟶ d.unop, activeEdge q (SSet.yonedaEquiv.symm (X.map e.op t))}
      map f t ht e := by simpa using ht (e ≫ f.unop) }
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    let s : C ⟶ FinitePointed.nerve.{u} := q ≫ r
    let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let ArrO : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
    let KO : ArrO.Subcomplex :=
      fullSubcategory ArrO fun v ↦
        semiInertEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))
    let K0O : (KO : SSet.{u}).Subcomplex :=
      fullSubcategory (KO : SSet.{u}) fun v ↦
        nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).1)
    let e₀ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v0 O
    let e₁ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v1 O
    let e0Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₀
    let e1Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₁
    let O₁ : SSet.{u} :=
      pullback r (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let isCoherent : Prop := IsPointed O ∧ KanComplex O₁ ∧ isFlatFibration e₀
    let Cact := actSub s
    let Oact := actSub r
    let qAct : (Cact : SSet.{u}) ⟶ (Oact : SSet.{u}) :=
      SSet.Subcomplex.lift (Cact.ι ≫ q) (by
        rintro d _ ⟨t, rfl⟩ e
        obtain ⟨M, N, f, hf, hact⟩ := t.2 e
        refine ⟨M, N, f, ?_, hact⟩
        calc SSet.yonedaEquiv.symm (O.map e.op (q.app d t.1)) ≫ r
            = SSet.yonedaEquiv.symm (C.map e.op t.1) ≫ s := by
              apply SSet.yonedaEquiv.injective
              simp [s, SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply]
          _ = nerveEdge f := hf)
    let c₁ : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve :=
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
    let C₁ : SSet.{u} := pullback s c₁
    let iC₁ : C₁ ⟶ (Cact : SSet.{u}) :=
      SSet.Subcomplex.lift (pullback.fst s c₁) (by
        rintro d _ ⟨t, rfl⟩ e
        refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, rfl⟩
        apply SSet.yonedaEquiv.injective
        have ht : (pullback.fst s c₁ ≫ s).app d t = (pullback.snd s c₁ ≫ c₁).app d t :=
          congrArg (fun f : C₁ ⟶ FinitePointed.nerve ↦ f.app d t) pullback.condition
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          show SSet.yonedaEquiv (nerveEdge (𝟙 (FinitePointed.obj 1))) =
            ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1)) from Equiv.apply_symm_apply _ _]
        have h1 : s.app (op ⦋1⦌) (C.map e.op ((pullback.fst s c₁).app d t)) =
            c₁.app (op ⦋1⦌) ((Δ[0] : SSet.{u}).map e.op ((pullback.snd s c₁).app d t)) := by
          rw [NatTrans.naturality_apply s, NatTrans.naturality_apply c₁]
          exact congrArg (FinitePointed.nerve.map e.op) ht
        change s.app (op ⦋1⦌) (C.map e.op ((pullback.fst s c₁).app d t)) = _
        rw [h1]
        exact ComposableArrows.ext₁ rfl rfl (by simp [c₁]; rfl))
    let isWeakOperadicColimit (g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ (Cact : SSet.{u})) :
        Prop :=
      let i := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
      let g₀ := i ≫ g
      let comp := simplicialUndercategoryRelativeComparison i g qAct
      let projR : relativeSimplicialUndercategory i g qAct ⟶ (Cact : SSet.{u}) :=
        pullback.fst _ _ ≫ simplicialUndercategoryProjection g₀
      let ψc : pullback (simplicialUndercategoryProjection g) iC₁ ⟶ pullback projR iC₁ :=
        pullback.lift (pullback.fst _ _ ≫ comp) (pullback.snd _ _) (by
          rw [Category.assoc, show comp ≫ projR = simplicialUndercategoryProjection g by
            dsimp only [comp, projR]
            rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst,
              simplicialUndercategoryChange_projection, Category.comp_id]]
          exact pullback.condition)
      trivialKanFibrations ψc
    let isConcat (f : (Δ[1] : SSet.{u}) ⟶ C) (D : C _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      let M₀ : FinitePointed.{u} := (s.app (op ⦋0⦌) (edgeSource f)).obj 0
      let M₁ : FinitePointed.{u} := (s.app (op ⦋0⦌) (edgeTarget f)).obj 0
      let N : FinitePointed.{u} := (s.app (op ⦋0⦌) D).obj 0
      ∃ H₁ H₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        ι₀ ≫ H₁ = g ∧ ι₁ ≫ H₁ = f ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₁) ≫ s =
          nerveEdge (pr₁ M₀ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₁) ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₁) ≫ s =
          nerveEdge (pr₁ M₁ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₁) ∧
        ι₀ ≫ H₂ = g ∧ ι₁ ≫ H₂ = SSet.const D ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₂) ≫ s =
          nerveEdge (pr₂ M₀ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₂) ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₂) ≫ s =
          nerveEdge (pr₂ M₁ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₂)
    let isOperadicColimit (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      activeEdge s f ∧
      ∀ (D : C _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ C), isConcat f D g →
        ∃ gAct : (Δ[1] : SSet.{u}) ⟶ (Cact : SSet.{u}),
          gAct ≫ Cact.ι = g ∧ isWeakOperadicColimit ((simplicialJoinStdIso 0 0).hom ≫ gAct)
    let overZero (x : C _⦋0⦌) : Prop :=
      s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)
    let overOne (x : C _⦋0⦌) : Prop :=
      s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)
    let exhibitsXUnit (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      overZero (edgeSource f) ∧ overOne (edgeTarget f) ∧ isOperadicColimit f
    let exhibitsUnitObject (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      overZero (edgeSource f) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = f →
        inertEdge s (stdSimplex.δ 0 ≫ σ) → overOne (edgeTarget (stdSimplex.δ 0 ≫ σ)) →
          exhibitsXUnit (stdSimplex.δ 1 ≫ σ)
    let isTrivial (A : O ⟶ C) : Prop :=
      ∀ (z : O _⦋0⦌), IsZero O z → ∀ (X : O _⦋0⦌) (u : (Δ[1] : SSet.{u}) ⟶ O),
        stdSimplex.δ 1 ≫ u = SSet.const z → stdSimplex.δ 0 ≫ u = SSet.const X →
          exhibitsUnitObject (u ≫ A)
    let isPushforward (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C)
        (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) : Prop :=
      ∀ (Y : SSet.{u}) (f : Y ⟶ O),
        Function.Bijective
          (fun g : { g : Y ⟶ P // g ≫ π = f } ↦
            (⟨pullback.map f a₀ π a₀ g.1 (𝟙 K) (𝟙 O) (by simpa using g.2.symm) (by simp) ≫ ev, by
                rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd,
                  Category.comp_id]⟩ :
              { F : pullback f a₀ ⟶ C // F ≫ q = pullback.snd f a₀ ≫ a₁ }))
    let fiberPreservesInert (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C) (v : P _⦋0⦌) : Prop :=
      let vx : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
      let fibMap : pullback (vx ≫ π) a₀ ⟶ pullback π a₀ :=
        pullback.map (vx ≫ π) a₀ π a₀ vx (𝟙 K) (𝟙 O) (by simp) (by simp)
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ π) a₀,
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₀) →
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₁) →
        inertEdge s (e ≫ fibMap ≫ ev)
    let FunOver : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let mapOver (F : FunOver _⦋0⦌) : O ⟶ C :=
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) F).left
    let Alg : FunOver.Subcomplex :=
      fullSubcategory FunOver fun F ↦ isOperadMap r s (mapOver (HomotopyCategory.objEquiv F))
    let evAlg : O ⊗ (Alg : SSet.{u}) ⟶ C :=
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    isInfinityOperad O r → isCoherent → isInfinityOperad C s → isOperadFibration s r q →
      ∀ (MMod : SSet.{u}) (πM : MMod ⟶ O) (evM : pullback πM e₀ ⟶ C)
        (hevM : evM ≫ q = pullback.snd πM e₀ ≫ e₁),
        isPushforward (KO : SSet.{u}) e₀ e₁ MMod πM evM hevM →
        ∀ (AAlg : SSet.{u}) (πA : AAlg ⟶ O) (evA : pullback πA e0Null ⟶ C)
          (hevA : evA ≫ q = pullback.snd πA e0Null ≫ e1Null),
          isPushforward (K0O : SSet.{u}) e0Null e1Null AAlg πA evA hevA →
          let ModTilde : MMod.Subcomplex :=
            fullSubcategory MMod fun v ↦
              fiberPreservesInert (KO : SSet.{u}) e₀ e₁ MMod πM evM (HomotopyCategory.objEquiv v)
          let pAlg : AAlg.Subcomplex :=
            fullSubcategory AAlg fun v ↦
              fiberPreservesInert (K0O : SSet.{u}) e0Null e1Null AAlg πA evA
                (HomotopyCategory.objEquiv v)
          ∀ (θ : (ModTilde : SSet.{u}) ⟶ (pAlg : SSet.{u}))
            (hθπ : θ ≫ pAlg.ι ≫ πA = ModTilde.ι ≫ πM),
            pullback.map (ModTilde.ι ≫ πM) e0Null πA e0Null (θ ≫ pAlg.ι) (𝟙 _) (𝟙 O)
                (by simpa [Category.assoc] using hθπ.symm) (by simp) ≫ evA =
              pullback.map (ModTilde.ι ≫ πM) e0Null πM e₀ ModTilde.ι K0O.ι (𝟙 O)
                (by simp) (by simp [e0Null]) ≫ evM →
            ∀ (φAlg : (Alg : SSet.{u}) ⊗ O ⟶ (pAlg : SSet.{u}))
              (hφπ : φAlg ≫ pAlg.ι ≫ πA = snd (Alg : SSet.{u}) O),
              pullback.map (snd (Alg : SSet.{u}) O) e0Null πA e0Null (φAlg ≫ pAlg.ι) (𝟙 _) (𝟙 O)
                  (by simpa [Category.assoc] using hφπ.symm) (by simp) ≫ evA =
                lift (pullback.snd _ _ ≫ e1Null) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫
                  evAlg →
              ∀ (diagO : O ⟶ (KO : SSet.{u}))
                (hdiag : diagO ≫ KO.ι = curry (snd (Δ[1] : SSet.{u}) O)),
                let hdiag0 : diagO ≫ e₀ = 𝟙 O := by
                  change diagO ≫ KO.ι ≫ evalAtVertex v0 O = 𝟙 O
                  rw [← Category.assoc, hdiag, comp_evalAtVertex, uncurry_curry]
                  simp
                let δMMod : MMod ⟶ C :=
                  pullback.lift (𝟙 MMod) (πM ≫ diagO) (by simp [Category.assoc, hdiag0]) ≫ evM
                let ModOC : SSet.{u} := pullback θ φAlg
                let ψ : ModOC ⟶ (Alg : SSet.{u}) ⊗ O := pullback.snd θ φAlg
                let δ : ModOC ⟶ C := pullback.fst θ φAlg ≫ ModTilde.ι ≫ δMMod
                ∀ A : (Alg : SSet.{u}) _⦋0⦌, isTrivial (mapOver A.1) →
                  let ModA : SSet.{u} :=
                    pullback (ψ ≫ fst (Alg : SSet.{u}) O)
                      (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u}))
                  let qA : ModA ⟶ O := pullback.fst _ _ ≫ ψ ≫ snd (Alg : SSet.{u}) O
                  let δA : ModA ⟶ C := pullback.fst _ _ ≫ δ
                  isOperadMap (qA ≫ r) s δA ∧ categoricalEquivalences δA

end HASpec
