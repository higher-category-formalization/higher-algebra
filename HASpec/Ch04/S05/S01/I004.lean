module

public import HASpec.Ch04.S05.S01.I003
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks

@[expose] public section

open CategoryTheory HigherAlgebra SSet
open HigherToposTheory (IsJoyalHomotopyPullback)

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.5.1.4 (Sept 2017, p. 593). Let `p : C⊗ ⟶ N(Fin∗)` be an
∞-operad. Then Construction 4.5.1.3 determines a homotopy pullback diagram of ∞-categories
`Mod(C) ⟶ LMod^{A∞}(C)` over `CAlg(C) ⟶ Alg^{A∞}(C)`. -/
def commModulesHomotopyPullback : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    Ch04S05S01.isInfinityOperad C p →
      IsJoyalHomotopyPullback (Ch04S05S01.commModSquare p)

end HASpec
