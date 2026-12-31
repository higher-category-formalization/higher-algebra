module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.4.11 (p. 160). Let `C` be a presentable stable ∞-category.
(1) If `C' ⊆ C` is a full subcategory which is presentable, closed under small colimits, and closed
    under extensions, then there exists a t-structure on `C` such that `C' = C≥0`.
(2) Let `{X_α}` be a small collection of objects of `C`, and let `C'` be the smallest full
    subcategory of `C` which contains each `X_α` and is closed under extensions and small colimits.
    Then `C'` is presentable.

Small refers to the universe `u`, and presentable ∞-categories live in `SSet.{u + 1}`. Presentability
is `IsPresentableQuasicategory.{u, u + 1}`, which agrees on `SSet.{u + 1}` with literal
`Ind_κ`-accessibility (HTT Definition 5.4.2.1) together with all `u`-small colimits (HTT
Definition 5.5.0.1). Stability under `u`-small colimits is `IsStableUnderSmallColimits.{u, u + 1}`
(HTT Definition 5.1.5.7), which in particular implies closure under equivalence in `hC`.

`Stable` lists the conditions of 1.1.1.9. `IsTStructure P Q` says that `P` and `Q` are the classes
`C≥0` and `C≤0` of a t-structure on `C`, as in 1.2.1.4. `ClosedUnderExtensions` is the condition
of 1.2.1.15. In (1), the t-structure with `C≥0 = C'` is uniquely determined, as noted in the proof
of 1.4.4.11, so the conclusion records uniqueness of `Q`. In (2), `{X_α}` is a family of objects
indexed by a `u`-small type `I : Type u`, and `Generated X P` states that `P` is the least object
property containing each `X i` that is closed under extensions and `u`-small colimits; the clause
also records that this least property exists and is unique. -/
@[expose] public def HASpec.generatedTStructure : Prop :=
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
  let ClosedUnderExtensions {C : SSet.{u + 1}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
    let C' : C.Subcomplex := fullSubcategory C P
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      vertex σ 0 0 ∈ C'.obj (op ⦋0⦌) → vertex σ 1 1 ∈ C'.obj (op ⦋0⦌) →
        vertex σ 1 0 ∈ C'.obj (op ⦋0⦌)
  let Generated {C : SSet.{u + 1}} {I : Type u} (X : I → C _⦋0⦌)
      (P : ObjectProperty C.HomotopyCategory) : Prop :=
    IsLeast {U |
      (∀ i : I, U (SSet.HomotopyCategory.mk (X i))) ∧
      ClosedUnderExtensions U ∧
      IsStableUnderSmallColimits.{u, u + 1} U} P
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C → Stable C →
    (∀ P : ObjectProperty C.HomotopyCategory,
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) →
      IsStableUnderSmallColimits.{u, u + 1} P →
      ClosedUnderExtensions P →
      ∃! Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q) ∧
    (∀ (I : Type u) (X : I → C _⦋0⦌),
      (∃! P : ObjectProperty C.HomotopyCategory, Generated X P) ∧
      ∀ P : ObjectProperty C.HomotopyCategory, Generated X P →
        IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}))
