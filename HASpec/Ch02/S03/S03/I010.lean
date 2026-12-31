module

public import HASpec.Ch02.S03.S03.I007

open CategoryTheory HigherAlgebra HASpec.Ch02S03S03 HASpec.Ch04S05S01

universe u

/-- Higher Algebra, Lemma 2.3.3.10 (September 2017, pp. 260–261).
Every approximation to an ∞-operad is a weak approximation. -/
@[expose] public def HASpec.approximationImpliesWeakApproximation : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O),
      isApproximation p f → isWeakApproximation p f
