module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories
public import Mathlib.Data.List.TFAE

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsStableQuasicategory IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.2.27 (p. 149). Let `C` be a pointed
quasicategory. The following three conditions are equivalent:
(1) `C` is stable;
(2) `C` admits finite colimits and the suspension functor `Σ_C : C → C` is a
    categorical equivalence;
(3) `C` admits finite limits and the loop functor `Ω_C : C → C` is a
    categorical equivalence.

Suspension and loop functors are given by sections into pushout and pullback
squares with zero off-diagonal corners, matching Notation 1.1.2.7 and
Remark 1.1.2.8. -/
@[expose] public def HASpec.stableCriterionSuspensionLoop : Prop :=
  let FiniteLimits (X : SSet.{u}) : Prop :=
    ∀ (J : SSet.{u}) [J.Finite] (p : J ⟶ X), ∃ q : simplicialLeftCone J ⟶ X,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
      (functionSpaceVertexEquiv _ C).symm S
    let ZeroCorners (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌, ZeroCorners (square (s.app (op ⦋0⦌) x)) ∧
          IsPushoutSquare (square (s.app (op ⦋0⦌) x))
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌, ZeroCorners (square (t.app (op ⦋0⦌) x)) ∧
          IsPullbackSquare (square (t.app (op ⦋0⦌) x))
    [IsStableQuasicategory C,
     AdmitsFiniteColimits C ∧ ∀ s : C ⟶ Squares, SuspensionSection s →
       SimplicialMap.IsCategoricalEquivalence (s ≫ evalAtVertex (squareShapeVertex 1 1) C),
     FiniteLimits C ∧ ∀ t : C ⟶ Squares, LoopSection t →
       SimplicialMap.IsCategoricalEquivalence (t ≫ evalAtVertex (squareShapeVertex 0 0) C)].TFAE
