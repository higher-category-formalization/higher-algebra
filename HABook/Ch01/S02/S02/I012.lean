module

public import HASpec.Ch01.S02.S02.I012
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.SequentialDiagrams
import HigherAlgebra.Stable.TStructureColimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

public section

open HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Stable

universe v w

namespace HABook

/-- Higher Algebra, Definition 1.2.2.12. Sequential colimits can be tested on the integers and in
ordinary categories, and compatibility of a t-structure with them has several equivalent forms. -/
theorem sequentialColimitCompatible : HASpec.sequentialColimitCompatible.{v, w} := by
  intro C _
  refine ⟨hasColimitsOfShape_sequenceShape_iff_int,
    fun A _ ↦ hasColimitsOfShape_sequenceShape_nerve_iff A, fun hC hK P Q h ↦ ?_⟩
  replace hC : IsStable C := hC
  replace h : IsTStructure P Q := h
  have h₀ := h.hasColimitsOfShape_fullSubcategory_shift hC hK 0
  have h₁ : StableUnderColimitsOfShape (shift Q 0) sequenceShape ↔
      StableUnderColimitsOfShape Q sequenceShape := by rw [shift_zero hC h.2.1]
  exact ⟨stableUnderColimitsOfShape_iff.symm,
    stableUnderColimitsOfShape_iff.symm.trans (stableUnderColimitsOfShape_iff_exists h.2.1 hK),
    ⟨fun H n ↦ stableUnderColimitsOfShape_iff.1
      (stableUnderColimitsOfShape_shift hC h.2.1 (stableUnderColimitsOfShape_iff.2 H) n),
      fun H ↦ stableUnderColimitsOfShape_iff.1 (h₁.1 (stableUnderColimitsOfShape_iff.2 (H 0)))⟩,
    h₀, stableUnderColimitsOfShape_iff.symm.trans (h₁.symm.trans
      (stableUnderColimitsOfShape_iff_preservesColimitsOfShape
        (isClosedUnderIsomorphisms_shift hC h.2.1 0) hK h₀))⟩

end HABook
