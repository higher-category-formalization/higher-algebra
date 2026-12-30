module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Colimits in the first class of a truncation pair

Let `(A, B)` be a truncation pair on a stable quasicategory `C`, for example the objects in degrees
`≥ n` and `≤ n - 1` of a t-structure. The class `A` is closed under all colimits that exist in `C`.
So the full subcategory on `A` has the colimits that `C` has. The inclusion is a left adjoint, so
it preserves colimits, and it also detects them.

In particular the full subcategory on `A` has finite colimits. Hence a functor from it to a
quasicategory is right exact if and only if it preserves finite colimits.
-/

public section

open CategoryTheory Opposite HigherToposTheory HigherAlgebra.Limits
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u}}

namespace IsTruncationPair

variable {A B : ObjectProperty C.HomotopyCategory}

/-- The first class of a truncation pair is closed under colimits. -/
theorem stableUnderColimitsOfShape_left (hC : IsStable C) (h : IsTruncationPair A B) :
    StableUnderColimitsOfShape A K :=
  stableUnderColimitsOfShape_iff.2 fun _ hq hk ↦ (mem_fullSubcategory_obj_zero _ _).1
    (h.range_le_of_isColimitDiagram hC hq (range_le_fullSubcategory_of_vertices _ _ hk) _ ⟨_, rfl⟩)

/-- The full subcategory on the first class of a truncation pair has the colimits of shape `K` of
the stable quasicategory. -/
theorem hasColimitsOfShape_fullSubcategory_left (hC : IsStable C) (h : IsTruncationPair A B)
    (hK : HasColimitsOfShape K C) : HasColimitsOfShape K (fullSubcategory C A : SSet.{u}) := by
  intro p
  obtain ⟨c, hc, hc'⟩ := hK (p ≫ (fullSubcategory C A).ι)
  have hr := h.range_le_of_isColimitDiagram hC hc' (by
    change SSet.Subcomplex.range (simplicialJoinInl K Δ[0] ≫ c) ≤ _
    rw [hc]
    exact range_le_fullSubcategory_of_vertices _ _ fun k ↦
      (mem_fullSubcategory_obj_zero _ _).1 (p.app _ k).2)
  exact ⟨SSet.Subcomplex.lift c hr, (cancel_mono (fullSubcategory C A).ι).1 hc,
    isColimitDiagram_of_fullSubcategory _ _ hc'⟩

/-- The inclusion of the first class of a truncation pair preserves colimits. -/
theorem preservesColimitsOfShape_left_ι (hC : IsStable C) (h : IsTruncationPair A B) :
    PreservesColimitsOfShape K (fullSubcategory C A).ι := by
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨R, hR⟩ := h.exists_isQuasicategoryLeftAdjoint_ι hC
  exact fun c hc ↦ hR.isColimitDiagram_comp c hc

/-- A cone in the first class of a truncation pair is a colimit cone if and only if it is one in the
stable quasicategory. -/
theorem isColimitDiagram_comp_ι_iff (hC : IsStable C) (h : IsTruncationPair A B)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C A : SSet.{u})) :
    IsColimitDiagram (q ≫ (fullSubcategory C A).ι) ↔ IsColimitDiagram q :=
  ⟨isColimitDiagram_of_fullSubcategory A q, h.preservesColimitsOfShape_left_ι hC q⟩

variable {D : SSet.{u}} [D.Quasicategory]

/-- A functor from the first class of a truncation pair to a quasicategory is right exact if and
only if it preserves finite colimits. -/
theorem isRightExact_iff_preservesFiniteColimits (hC : IsStable C) (h : IsTruncationPair A B)
    (F : (fullSubcategory C A : SSet.{u}) ⟶ D) : IsRightExact F ↔ PreservesFiniteColimits F := by
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact HigherToposTheory.isRightExact_iff_preservesFiniteColimits
    ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits _).2
      fun K _ ↦ h.hasColimitsOfShape_fullSubcategory_left hC (hC.admitsFiniteColimits K)) F

/-- A functor between the first classes of two truncation pairs is right exact if and only if it
preserves finite colimits as a functor to the second stable quasicategory. -/
theorem isRightExact_iff_preservesFiniteColimits_comp_ι (hC : IsStable C) (hD : IsStable D)
    (h : IsTruncationPair A B) {A' B' : ObjectProperty D.HomotopyCategory}
    (h' : IsTruncationPair A' B')
    (F : (fullSubcategory C A : SSet.{u}) ⟶ (fullSubcategory D A' : SSet.{u})) :
    IsRightExact F ↔ PreservesFiniteColimits (F ≫ (fullSubcategory D A').ι) := by
  have : (fullSubcategory D A' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  rw [h.isRightExact_iff_preservesFiniteColimits hC]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun q ↦
    imp_congr_right fun _ ↦ ?_
  exact (h'.isColimitDiagram_comp_ι_iff hD (q ≫ F)).symm

end IsTruncationPair

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- For a t-structure the full subcategory of the objects in degrees `≥ n` has the colimits of shape
`K` of the stable quasicategory. -/
theorem hasColimitsOfShape_fullSubcategory_shift_left (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape K C) (n : ℤ) :
    HasColimitsOfShape K (fullSubcategory C (shift P n) : SSet.{u}) :=
  (h.isTruncationPair hC n).hasColimitsOfShape_fullSubcategory_left hC hK

/-- For a t-structure the inclusion of the full subcategory of the objects in degrees `≥ n`
preserves colimits. -/
theorem preservesColimitsOfShape_shift_left_ι (hC : IsStable C) (h : IsTStructure P Q) (n : ℤ) :
    PreservesColimitsOfShape K (fullSubcategory C (shift P n)).ι :=
  (h.isTruncationPair hC n).preservesColimitsOfShape_left_ι hC

end IsTStructure

end HigherAlgebra.Stable
