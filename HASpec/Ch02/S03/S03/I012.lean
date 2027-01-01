module

public import HASpec.Ch02.S03.S03.I014

open CategoryTheory HigherAlgebra
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HASpec.Ch02S03S03 HASpec.Ch04S05S01

universe u

/-- Higher Algebra, Remark 2.3.3.12 (September 2017, p. 261).
A fibration of generalized ∞-operads satisfies condition (∗) of 2.3.3.11.
The lifts are coCartesian over the arity nerve and have inert image. -/
@[expose] public def HASpec.generalizedOperadFibrationHasInertLifts : Prop :=
  ∀ (C O : SSet.{u}) [C.Quasicategory] [O.Quasicategory]
    (q : C ⟶ FinitePointed.nerve.{u}) (p : O ⟶ FinitePointed.nerve.{u}),
    isGeneralizedInfinityOperad C q → isGeneralizedInfinityOperad O p →
    ∀ f : C ⟶ O, isOperadMap q p f → IsCategoricalFibration f → hasInertLifts p f
