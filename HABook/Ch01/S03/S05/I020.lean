module

public import HASpec.Ch01.S03.S05.I020
import HigherAlgebra.Limits.ColimitPreservation
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

public section

open CategoryTheory Opposite HigherToposTheory HigherAlgebra.Limits
open scoped Simplicial

universe w u

namespace HABook

/-- Higher Algebra, Definition 1.3.5.20. Closure of the nonpositive part under small filtered
colimits can be tested on cone vertices or by existence and preservation of these colimits
along the inclusion. -/
theorem tStructureCompatibleWithFilteredColimits :
    HASpec.tStructureCompatibleWithFilteredColimits.{w, u} := by
  intro C _ P Q _ hT admits CLeZero Compatible
  -- The closure condition is pointwise in the filtered shape, with smallness relative to w.
  have closure : Compatible ↔ ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K],
      IsFiltered K → StableUnderColimitsOfShape Q K := by
    constructor
    · intro h K _ hK
      refine stableUnderColimitsOfShape_iff.2 fun q hq vertices ↦ ?_
      have hr := h K hK q hq (range_le_fullSubcategory_of_vertices Q _ vertices)
      apply (mem_fullSubcategory_obj_zero Q _).1
      exact hr _ ⟨SSet.yonedaEquiv (simplicialRightConePoint.app K),
        (SSet.yonedaEquiv_comp _ q).symm⟩
    · intro h K _ hK q hq base
      have vertices (k : K _⦋0⦌) :
          Q (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :=
        (mem_fullSubcategory_obj_zero Q _).1 (base _ ⟨k, rfl⟩)
      obtain ⟨r, rfl, -⟩ := hq.exists_lift_fullSubcategory vertices
        (stableUnderColimitsOfShape_iff.1 (h K hK) q hq vertices)
      rintro n _ ⟨x, rfl⟩
      exact (r.app n x).property
  refine ⟨closure.trans ?_, closure.trans ?_⟩
  · exact ⟨fun h K _ hK ↦ stableUnderColimitsOfShape_iff.1 (h K hK),
      fun h K _ hK ↦ stableUnderColimitsOfShape_iff.2 (h K hK)⟩
  · constructor
    · exact fun h ↦ ⟨fun K _ hK ↦ (h K hK).exists_isColimitDiagram (admits K hK),
        fun K _ hK _ hq ↦ (h K hK).isColimitDiagram_comp_ι (admits K hK) hq⟩
    · rintro ⟨existsCone, preserves⟩ K _ hK
      exact (stableUnderColimitsOfShape_iff_preservesColimitsOfShape hT.2.1
        (admits K hK) (existsCone K hK)).2 (preserves K hK)

end HABook
