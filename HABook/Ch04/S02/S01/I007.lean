module

public import HASpec.Ch04.S02.S01.I007
import HigherAlgebra.ColoredOperad.Operators

open CategoryTheory HigherAlgebra

universe u

namespace HABook

/-- The color condition at each ordered fiber is exactly the condition on the two
subsets of module inputs in Notation 4.2.1.6. -/
private theorem leftModuleFiberConditions {S T : FinitePointed.{u}} (f : S ⟶ T)
    (X : ULift.{u} (Fin S.arity) → Bool) (Y : ULift.{u} (Fin T.arity) → Bool)
    (r : ∀ j, FinitePointed.Fiber f j → FinitePointed.Fiber f j → Prop) :
    (∀ j, (Y j = false → ∀ i : FinitePointed.Fiber f j, X i.1 = false) ∧
      (Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a)) ↔
    (∀ i, X i = true → ∀ j, f.toFun (some i) = some j → Y j = true) ∧
      (∀ j, Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a) := by
  constructor
  · intro h
    refine ⟨fun i hi j hij ↦ ?_, fun j ↦ (h j).2⟩
    cases hj : Y j
    · exact Bool.noConfusion (hi.symm.trans ((h j).1 hj ⟨i, hij⟩))
    · rfl
  · intro h j
    refine ⟨fun hj i ↦ ?_, h.2 j⟩
    cases hi : X i.1
    · rfl
    · exact Bool.noConfusion (hj.symm.trans (h.1 i.1 hi j i.2))

end HABook
