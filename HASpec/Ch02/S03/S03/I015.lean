module

public import HASpec.Ch02.S03.S03.I014

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HASpec

open Ch02S03S03 Ch04S05S01

/-- Higher Algebra, Remark 2.3.3.15 (September 2017, p. 263).
Under the hypotheses of Proposition 2.3.3.14 the target of the tuple
comparison is Kan. The same hypotheses allow a non-Kan source. -/
def tupleComparisonKan : Prop :=
  (∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p → unaryKan p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O), hasInertLifts p f →
      ∀ c : C _⦋0⦌,
        (pullback (onSlice p (f.app (op ⦋0⦌) c))
          (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))).KanComplex) ∧
  (∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p ∧ unaryKan p ∧
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (f : C ⟶ O) (c : C _⦋0⦌),
      hasInertLifts p f ∧
      ¬ (pullback (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c))
        (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))).KanComplex)

end HASpec
