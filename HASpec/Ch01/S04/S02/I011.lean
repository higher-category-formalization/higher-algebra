module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsStableQuasicategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.11 (pp. 142–143). In a pointed quasicategory
with finite limits and colimits, fully faithful suspension makes every pushout
a pullback. Fully faithful loops make every pullback a pushout. If the loop
functor is an equivalence, the quasicategory is stable.

As in 1.1.2.8, the sections choose squares coherently. Suspension evaluates a
pushout at 11 with 00 fixed, and loops evaluate a pullback at 00 with 11 fixed.
We include existence of both sections and quantify over each choice separately.
Full faithfulness is tested on mapping spaces. The stability predicate agrees
with the fiber and cofiber formulation by 1.1.3.4. -/
@[expose] public def HASpec.stabilityOfLoopEquivalence : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      (∃ c, IsInfinityLimit p c) ∧ ∃ c, IsInfinityColimit p c) →
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let Squares := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : Square := (SSet.functionSpaceVertexEquiv _ C).symm S
    let ZeroCorners (σ : Square) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))
    (∃ s, SuspensionSection s) ∧ (∃ t, LoopSection t) ∧
    (∀ s, SuspensionSection s →
      SimplicialMap.IsFullyFaithful (s ≫ evalAtVertex (squareShapeVertex 1 1) C) →
        ∀ σ : Square, IsPushoutSquare σ → IsPullbackSquare σ) ∧
    (∀ t, LoopSection t →
      SimplicialMap.IsFullyFaithful (t ≫ evalAtVertex (squareShapeVertex 0 0) C) →
        ∀ σ : Square, IsPullbackSquare σ → IsPushoutSquare σ) ∧
    ∀ t, LoopSection t →
      SSet.categoricalEquivalences (t ≫ evalAtVertex (squareShapeVertex 0 0) C) →
        IsStableQuasicategory C
