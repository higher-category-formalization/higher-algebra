module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsStableQuasicategory IsZero)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.4.2.2 (p. 141). Let the source of a functor be pointed
and admit finite colimits. If the source is stable, being reduced and excisive is
equivalent to preserving finite limits. If the target is stable, it is equivalent
to preserving finite colimits. If both are stable, it is equivalent to exactness.

The shared stability predicate agrees with that of 1.1.1.9 by 1.1.3.4. As in 1.1.4.1,
exactness means preserving zero objects and fiber sequences. The latter are pullback
squares with a zero object at vertex 01. Both preservation tests quantify over all
finite simplicial indexing sets, including the empty one. -/
@[expose] public def HASpec.reducedExcisiveIffExact : Prop :=
  let FiberSequence {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
    IsZero X (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C → ∀ F : C ⟶ D,
    (IsStableQuasicategory C → (IsReduced F ∧ IsExcisive F ↔ PreservesFiniteLimits F)) ∧
    (IsStableQuasicategory D → (IsReduced F ∧ IsExcisive F ↔ PreservesFiniteColimits F)) ∧
    (IsStableQuasicategory C → IsStableQuasicategory D → (IsReduced F ∧ IsExcisive F ↔ Exact F))
