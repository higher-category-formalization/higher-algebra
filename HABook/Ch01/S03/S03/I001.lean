module

public import HASpec.Ch01.S03.S03.I001
import HigherAlgebra.Stable.TExactFunctor

public section

open CategoryTheory HigherAlgebra.Stable HigherToposTheory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 1.3.3.1. The object and all-degree tests for
right and left t-exactness, including the cohomologically indexed comparison. -/
theorem tExactFunctors : HASpec.tExactFunctors.{u} := by
  intro C D _ _ P Q P' Q' hC hD _ _ F
  refine ⟨?_, ?_, ?_⟩
  · tfae_have 1 ↔ 2 := and_congr_right fun _ => restrictsTo_iff_map_objects F P P'
    tfae_have 2 ↔ 3 := by
      constructor
      · rintro ⟨h, hP⟩
        exact ⟨(preservesFiniteColimits_iff_isExact hC hD).mpr h,
          (restrictsTo_suspension_shifts_iff hC hD h P P').mp hP⟩
      · rintro ⟨h, hs⟩
        have hf : IsExact F := (preservesFiniteColimits_iff_isExact hC hD).mp h
        exact ⟨hf, (restrictsTo_suspension_shifts_iff hC hD hf P P').mpr hs⟩
    tfae_finish
  · tfae_have 1 ↔ 2 := and_congr_right fun _ => restrictsTo_iff_map_objects F Q Q'
    tfae_have 2 ↔ 3 := by
      constructor
      · rintro ⟨h, hQ⟩
        exact ⟨(preservesFiniteLimits_iff_isExact hC hD).mpr h,
          (restrictsTo_suspension_shifts_iff hC hD h Q Q').mp hQ⟩
      · rintro ⟨h, hs⟩
        have hf : IsExact F := (preservesFiniteLimits_iff_isExact hC hD).mp h
        exact ⟨hf, (restrictsTo_suspension_shifts_iff hC hD hf Q Q').mpr hs⟩
    tfae_finish
  · intro _ _ _ _ _ _ _ _ _ _ _ _ c d t t' p q p' q'
    subst P Q P' Q'
    constructor
    · refine and_congr_right fun hf => (restrictsTo_iff_map_objects F (t.le 0) (t'.le 0)).trans
        ⟨IsExact.maps_degree_bounds hf hC hD t.le t'.le ?_ ?_, fun h => h 0⟩
      · intro n σ hσ hz
        obtain ⟨i⟩ := c.1 _ _ ⟨σ, hσ, hz, rfl, rfl⟩
        rw [(t.le n).prop_iff_of_iso i, t.le_iff_isLE, t.le_iff_isLE]
        exact (t.isLE_shift_iff _ (n + 1) 1 n).symm
      · intro n σ hσ hz
        obtain ⟨i⟩ := d.1 _ _ ⟨σ, hσ, hz, rfl, rfl⟩
        rw [(t'.le n).prop_iff_of_iso i, t'.le_iff_isLE, t'.le_iff_isLE]
        exact (t'.isLE_shift_iff _ (n + 1) 1 n).symm
    · refine and_congr_right fun hf => (restrictsTo_iff_map_objects F (t.ge 0) (t'.ge 0)).trans
        ⟨IsExact.maps_degree_bounds hf hC hD t.ge t'.ge ?_ ?_, fun h => h 0⟩
      · intro n σ hσ hz
        obtain ⟨i⟩ := c.1 _ _ ⟨σ, hσ, hz, rfl, rfl⟩
        rw [(t.ge n).prop_iff_of_iso i, t.ge_iff_isGE, t.ge_iff_isGE]
        exact (t.isGE_shift_iff _ (n + 1) 1 n).symm
      · intro n σ hσ hz
        obtain ⟨i⟩ := d.1 _ _ ⟨σ, hσ, hz, rfl, rfl⟩
        rw [(t'.ge n).prop_iff_of_iso i, t'.ge_iff_isGE, t'.ge_iff_isGE]
        exact (t'.isGE_shift_iff _ (n + 1) 1 n).symm

end HABook
