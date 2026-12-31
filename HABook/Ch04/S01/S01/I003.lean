module

public import HASpec.Ch04.S01.S01.I003
import HigherAlgebra.ColoredOperad.Associative
import HigherAlgebra.Operad.Associative

public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HABook

private abbrev IsOrder {I : Type u} (r : I → I → Prop) : Prop :=
  (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a)

private abbrev OrderRel (I : Type u) := {r : I → I → Prop // IsOrder r}

private def orderRel {I : Type u} (o : LinearOrder I) : OrderRel I :=
  ⟨o.le, @le_refl I o.toPreorder, fun _ _ _ ↦ @le_trans I o.toPreorder _ _ _,
    fun _ _ ↦ @le_antisymm I o.toPartialOrder _ _, o.le_total⟩

@[instance_reducible]
private noncomputable def linearOrder {I : Type u} (r : OrderRel I) : LinearOrder I := by
  classical
  exact
    { le := r.1
      le_refl := r.2.1
      le_trans := r.2.2.1
      le_antisymm := r.2.2.2.1
      le_total := r.2.2.2.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }

private theorem orderRel_substitution {I J : Type u} {F : J → Type u}
    (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinearOrder (F j)) (ψ : LinearOrder J) (a b : I) :
    (orderRel (ColoredOperad.substitutionOrder e φ ψ)).1 a b ↔
      ψ.le (e.symm a).1 (e.symm b).1 ∧
        ∀ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2 := by
  let _ : LinearOrder J := ψ
  let _ : ∀ j, LinearOrder (F j) := φ
  change toLex (e.symm a) ≤ toLex (e.symm b) ↔ _
  rw [Sigma.Lex.le_def]
  change (e.symm a).1 < (e.symm b).1 ∨
      (∃ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2) ↔ _
  constructor
  · rintro (hlt | ⟨h, hh⟩)
    · exact ⟨hlt.le, fun h ↦ (hlt.ne h).elim⟩
    · exact ⟨h.le, fun _ ↦ hh⟩
  · rintro ⟨hle, hh⟩
    exact (lt_or_eq_of_le hle).imp id fun h ↦ ⟨h, hh h⟩

end HABook
