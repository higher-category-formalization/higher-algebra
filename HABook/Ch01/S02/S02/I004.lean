module

public import HASpec.Ch01.S02.S02.I004
import HigherAlgebra.GappedObjects.Restriction

public section

open HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.2.4. The restriction of complexes to the pairs that start at the
least element is a trivial Kan fibration. In particular it is a categorical equivalence. -/
theorem gapRestriction : HASpec.gapRestriction.{u} := by
  intro C _ hC hP I _ _ I₀ embed embed_mono restrict
  have h : trivialKanFibrations restrict :=
    HigherAlgebra.GappedObjects.trivialKanFibrations_restriction hC hP fun _ => rfl
  refine ⟨fun i j => ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩, ?_, h⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms h

end HABook
