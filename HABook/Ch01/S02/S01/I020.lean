module

public import HASpec.Ch01.S02.S01.I020
import HigherAlgebra.Stable.RightCompleteTStructure
import HigherAlgebra.Stable.RightCompletionBounded
import HigherAlgebra.Stable.RightCompletionTStructure
import HigherAlgebra.Stable.TStructureOpposite

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Nerve HigherAlgebra.Stable
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open SSet.HomotopyCategory (mk)

universe u

namespace HABook

/-- The class `oppositeObjectProperty R`, written out. -/
private theorem oppositeObjectProperty_iff {C : SSet.{u}} (R : ObjectProperty C.HomotopyCategory)
    (X : C.op.HomotopyCategory) : oppositeObjectProperty R X ↔
      R (mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv X))) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  exact oppositeObjectProperty_mk R (SSet.opObjEquiv x)

/-- Higher Algebra, Remark 1.2.1.20. The results on left completions have duals for right
completions. The opposite of the right completion is the left completion of the opposite, so a
t-structure is right complete exactly when the opposite one is left complete. The right completion
is stable and right complete, it only depends on the right bounded objects, and there is a criterion
for right completeness if countable coproducts exist and `C≤0` is closed under them. -/
theorem rightCompletion : HASpec.rightCompletion.{u} := by
  unfold HASpec.rightCompletion
  extract_lets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opposite
  have hop : @opposite = @oppositeObjectProperty := by
    funext C R X
    exact propext (oppositeObjectProperty_iff R X).symm
  clear_value opposite
  subst hop
  intro C _ P Q hC h
  replace hC : IsStable C := hC
  replace h : IsTStructure P Q := h
  have hP := h.isClosedUnderFiberSequences_bounded_left hC
  refine ⟨⟨isStable_op_iff.2 hC, h.op hC, fun n ↦ ⟨shift_oppositeObjectProperty hC h.1 n,
        shift_oppositeObjectProperty hC h.2.1 n⟩,
      ⟨intReflection, intReflection_hom_app, rightCompletionOpIso hC h.1,
        opFunctor_map_uncurry_rightCompletion_ι hC h.1⟩,
      isRightComplete_iff_isLeftComplete_op hC h.1⟩,
    ⟨h.isStable_rightCompletion hC, h.isTStructure_rightCompletion hC,
      h.isRightComplete_rightCompletion hC⟩,
    ⟨h.exists_isRightCompletionFunctor hC, fun θ θ' hθ hθ' ↦
      IsRightCompletionFunctor.areHomotopic hC h hθ hθ', fun θ hθ ↦ ?_⟩,
    ⟨⟨hP.isStable_fullSubcategory hC, h.isTStructure_bounded_left hC,
      hP.bounded_inverseImage hC h.1 le_rfl⟩, ?_⟩, h.isRightComplete_iff hC⟩
  · replace hθ : IsRightCompletionFunctor P θ := hθ
    obtain ⟨θ₁, e, hθ₁⟩ := hθ.exists_categoricalEquivalences_bounded hC h
    exact ⟨hθ.isTExact hC h, hθ.exists_categoricalEquivalences_left hC h, θ₁, e, hθ₁,
      hθ.restrictClass_iff_of_comp_ι_eq hC h e⟩
  · obtain ⟨i, hi, _⟩ := h.exists_isIso_rightCompletion_bounded hC
    exact ⟨i, hi, SSet.categoricalEquivalences.of_isIso i, fun X ↦
      ⟨rightCompletionClass_inverseImage_iff hi P X, rightCompletionClass_inverseImage_iff hi Q X⟩⟩

end HABook
