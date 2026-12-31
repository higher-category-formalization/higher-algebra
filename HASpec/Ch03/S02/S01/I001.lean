module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (AreHomotopic IsCocartesianEdge edgeSource edgeTarget nerveEdge
  relativeSimplicialUndercategory simplicialUndercategoryChange_projection
  simplicialUndercategoryProjection simplicialUndercategoryRelativeComparison
  simplicialUndercategoryRelativeComparison_fst trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinInl
  simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 3.2.1.1 (p. 354). Let `p : C ⟶ O` be a fibration of ∞-operads over
`r : O ⟶ N(Fin∗)`, with `s = p ≫ r`.

`actSub` is the active subcategory `O^⊗_act` / `C^⊗_act` (Notation 3.1.1.1). For an active diagram
`g : Δ⁰ ⋆ Δ⁰ ⟶ C^⊗_act`, `isWeakOperadicColimit` states Definition 3.1.1.2: the induced map
`C^{act}_{g/} ⟶ C^{act}_{g₀/} ×_{O^{act}_{pg₀/}} O^{act}_{pg/}` (restricting to cone points in
`C = C^⊗_{⟨1⟩}`) is a trivial Kan fibration. For an active edge `f : Δ¹ ⟶ C` and an object `D` of
`C`, `isConcat f D g` characterizes the concatenated edge `g ≃ f ⊕ id_D` (Remark 2.2.4.6) via its
inert-projection squares over `pr₁` and `pr₂`. Then `isOperadicColimit f` says that every
concatenation `f ⊕ id_D` is a weak operadic `p`-colimit diagram (Definition 3.1.1.2).

* `exhibitsXUnit f` is the first part of Definition 3.2.1.1: the source of `f` lies over `⟨0⟩`,
  the target of `f` lies over `⟨1⟩`, and `f` is an operadic `p`-colimit diagram.
* `exhibitsUnitObject f` is the general part of Definition 3.2.1.1: the source of `f` lies over
  `⟨0⟩`, and for every inert edge from the target of `f` to an object over `⟨1⟩`, every composite
  with `f` satisfies `exhibitsXUnit`.

The proposition states the basic consistency of Definition 3.2.1.1:
* For a morphism `f` whose target lies over `⟨1⟩`, `exhibitsUnitObject f ↔ exhibitsXUnit f`.
* Both `exhibitsXUnit` and `exhibitsUnitObject` are invariant under homotopy (`AreHomotopic`). -/
def operadicUnitObject : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj d := {t | ∀ e : ⦋1⦌ ⟶ d.unop, activeEdge q (SSet.yonedaEquiv.symm (X.map e.op t))}
      map f t ht e := by simpa using ht (e ≫ f.unop) }
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    let s : C ⟶ FinitePointed.nerve.{u} := p ≫ r
    isInfinityOperad O r → isInfinityOperad C s → isOperadFibration s r p →
      let Cact := actSub s
      let Oact := actSub r
      let pAct : (Cact : SSet.{u}) ⟶ (Oact : SSet.{u}) :=
        SSet.Subcomplex.lift (Cact.ι ≫ p) (by
          rintro d _ ⟨t, rfl⟩ e
          obtain ⟨M, N, f, hf, hact⟩ := t.2 e
          refine ⟨M, N, f, ?_, hact⟩
          calc SSet.yonedaEquiv.symm (O.map e.op (p.app d t.1)) ≫ r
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
        let comp := simplicialUndercategoryRelativeComparison i g pAct
        let projR : relativeSimplicialUndercategory i g pAct ⟶ (Cact : SSet.{u}) :=
          pullback.fst _ _ ≫ simplicialUndercategoryProjection g₀
        let ψ : pullback (simplicialUndercategoryProjection g) iC₁ ⟶ pullback projR iC₁ :=
          pullback.lift (pullback.fst _ _ ≫ comp) (pullback.snd _ _) (by
            rw [Category.assoc, show comp ≫ projR = simplicialUndercategoryProjection g by
              dsimp only [comp, projR]
              rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst,
                simplicialUndercategoryChange_projection, Category.comp_id]]
            exact pullback.condition)
        trivialKanFibrations ψ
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
      (∀ f : (Δ[1] : SSet.{u}) ⟶ C, overOne (edgeTarget f) →
        (exhibitsUnitObject f ↔ exhibitsXUnit f)) ∧
      (∀ f f' : (Δ[1] : SSet.{u}) ⟶ C, AreHomotopic f f' →
        (exhibitsXUnit f ↔ exhibitsXUnit f') ∧ (exhibitsUnitObject f ↔ exhibitsUnitObject f'))

end HASpec
