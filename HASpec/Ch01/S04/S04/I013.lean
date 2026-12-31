module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.4.13 (pp. 160–161). Let `C` be a presentable stable ∞-category
equipped with a t-structure. The following conditions are equivalent:
(1) The ∞-category `C≥0` is presentable (equivalently: the t-structure on `C` is accessible).
(2) The ∞-category `C≥0` is accessible.
(3) The ∞-category `C≤0` is presentable.
(4) The ∞-category `C≤0` is accessible.
(5) The truncation functor `τ≤0 : C → C` is accessible.
(6) The truncation functor `τ≥0 : C → C` is accessible.

Small refers to the universe `u`, and presentable and accessible ∞-categories live in
`SSet.{u + 1}`. Presentability is `IsPresentableQuasicategory.{u, u + 1}` (HTT Definition 5.5.0.1),
accessibility of ∞-categories is `IsAccessibleQuasicategory.{u, u + 1}` (HTT Definition 5.4.2.1 /
Proposition 5.4.2.2), and accessibility of functors is
`AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}` (HTT Definition 5.4.2.5: accessible domain
and `κ`-continuity for some `u`-small regular cardinal `κ`).

As in 1.2.1.7, `τle : C ⟶ C≤0` is a left adjoint of the inclusion `below.ι : C≤0 ↪ C`, and
`τge : C ⟶ C≥0` is a right adjoint of the inclusion `above.ι : C≥0 ↪ C`. The truncation
endofunctors `τ≤0, τ≥0 : C → C` are the composites `τle ≫ below.ι` and `τge ≫ above.ι`. As an
addition ensuring non-vacuity, the statement first records that both adjoints `τle` and `τge` exist,
and then asserts the six-way equivalence for every choice of `τle` and `τge`.

`Stable` lists the conditions of 1.1.1.9. `IsTStructure P Q` says that `P` and `Q` are the classes
`C≥0` and `C≤0` of a t-structure on `C`, as in 1.2.1.4. -/
@[expose] public def HASpec.accessibleTStructureEquivalences : Prop :=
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
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C → Stable C →
    ∀ P Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q →
      let above : C.Subcomplex := fullSubcategory C P
      let below : C.Subcomplex := fullSubcategory C Q
      (∃ τle : C ⟶ below, IsQuasicategoryLeftAdjoint τle below.ι) ∧
      (∃ τge : C ⟶ above, IsQuasicategoryLeftAdjoint above.ι τge) ∧
      ∀ (τle : C ⟶ below) (τge : C ⟶ above),
        IsQuasicategoryLeftAdjoint τle below.ι →
        IsQuasicategoryLeftAdjoint above.ι τge →
        List.TFAE [
          IsPresentableQuasicategory.{u, u + 1} (above : SSet.{u + 1}),
          IsAccessibleQuasicategory.{u, u + 1} (above : SSet.{u + 1}),
          IsPresentableQuasicategory.{u, u + 1} (below : SSet.{u + 1}),
          IsAccessibleQuasicategory.{u, u + 1} (below : SSet.{u + 1}),
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (τle ≫ below.ι),
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (τge ≫ above.ι)
        ]
