module

public import HASpec.Ch02.S03.S03.I007

open CategoryTheory HigherAlgebra
open HASpec.Ch02S03S03 HASpec.Ch04S05S01

universe u

/-- Higher Algebra, Corollary 2.3.3.18 (September 2017, p. 265).
Postcomposition with an approximation preserves and reflects approximation
for maps of ∞-operads whose three unary fibers are Kan. -/
@[expose] public def HASpec.approximationCancellation : Prop :=
  ∀ (C D O : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (q : D ⟶ FinitePointed.nerve.{u})
    (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad C s → isInfinityOperad D q → isInfinityOperad O p →
    unaryKan s → unaryKan q → unaryKan p →
    ∀ (f : C ⟶ D) (g : D ⟶ O),
      isOperadMap s q f → isOperadMap q p g → isApproximation p g →
      (isApproximation q f ↔ isApproximation p (f ≫ g))
