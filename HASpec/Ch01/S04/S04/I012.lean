module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.4.4.12 (p. 160), together with the paragraph immediately following
it. Let `C` be a presentable stable ∞-category. A t-structure on `C` is accessible if the full
subcategory `C≥0 ⊆ C` is presentable. The following paragraph summarizes Proposition 1.4.4.11: any
small collection of objects `{X_α}` of `C` determines an accessible t-structure on `C`, which is
minimal among t-structures such that each `X_α` belongs to `C≥0`.

Small refers to the universe `u`, and presentable ∞-categories live in `SSet.{u + 1}`.
`AccessibleTStructure P Q` expresses the printed definition: `(P, Q)` is a t-structure on `C` and
`fullSubcategory C P` (`C≥0`) is presentable (`IsPresentableQuasicategory.{u, u + 1}`).

The first clause records two basic comparisons for the definition on any t-structure `(P, Q)`:
presentability of `C≥0` via `IsPresentableQuasicategory` agrees with literal `Ind_κ`-accessibility
(HTT Definition 5.4.2.1) paired with all `u`-small colimits (HTT Definition 5.5.0.1), and it holds
if and only if every shifted subcategory `C≥n` is presentable. The second clause formalizes the
printed summary of 1.4.4.11: every `u`-small family `X : I → C _⦋0⦌` determines a unique accessible
t-structure `(P, Q)` on `C` with every `X i` in `C≥0` that is minimal (`P ≤ P'`) among all
t-structures `(P', Q')` on `C` with every `X i` in `C'≥0`.

`Stable` lists the conditions of 1.1.1.9. `IsTStructure P Q` says that `P` and `Q` are the classes
`C≥0` and `C≤0` of a t-structure on `C`, and `shift P n` is `C≥n`, as in 1.2.1.4. -/
@[expose] public def HASpec.accessibleTStructure : Prop :=
  let vertex {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u + 1}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u + 1}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u + 1}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u + 1}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  let AccessibleTStructure {C : SSet.{u + 1}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    IsTStructure P Q ∧ IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1})
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C → Stable C →
    (∀ P Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q →
      (IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) ↔
        IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) ∧
        PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (fullSubcategory C P : SSet.{u + 1})) ∧
      (IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) ↔
        ∀ n : ℤ,
          IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C (shift P n) : SSet.{u + 1}))) ∧
    ∀ (I : Type u) (X : I → C _⦋0⦌),
      ∃! PQ : ObjectProperty C.HomotopyCategory × ObjectProperty C.HomotopyCategory,
        AccessibleTStructure PQ.1 PQ.2 ∧
        (∀ i : I, PQ.1 (SSet.HomotopyCategory.mk (X i))) ∧
        ∀ P' Q' : ObjectProperty C.HomotopyCategory, IsTStructure P' Q' →
          (∀ i : I, P' (SSet.HomotopyCategory.mk (X i))) → PQ.1 ≤ P'
