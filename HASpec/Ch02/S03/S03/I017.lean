module

public import HASpec.Ch02.S03.S03.I007
public import HASpec.Ch04.S04.S02.I008
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

open CategoryTheory HigherAlgebra
open HigherToposTheory (IsRightFibration)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open HASpec.Ch04S04S02I008Helpers (activeMap activeSubcomplex)

universe u

/-- Higher Algebra, Corollary 2.3.3.17 (September 2017, pp. 264–265).
When both unary fibers are Kan, approximation and weak approximation
coincide. They are detected by factoring the restriction to the active
subcategories as a categorical equivalence followed by a right fibration. -/
@[expose] public def HASpec.approximationIffActiveRightFibration : Prop :=
  ∀ (C O : SSet.{u}) [C.Quasicategory] [O.Quasicategory]
    (q : C ⟶ FinitePointed.nerve.{u}) (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad C q → isInfinityOperad O p → unaryKan q → unaryKan p →
    ∀ (f : C ⟶ O) (hf : isOperadMap q p f),
      (isApproximation p f ↔ isWeakApproximation p f) ∧
      (isWeakApproximation p f ↔
        ∃ (D : SSet.{u}) (i : (activeSubcomplex q : SSet.{u}) ⟶ D)
          (r : D ⟶ (activeSubcomplex p : SSet.{u})),
          i ≫ r = activeMap f hf.1 ∧ IsCategoricalEquivalence i ∧ IsRightFibration r)
