module

public import HASpec.Ch01.S02.S01.I018
import HigherAlgebra.Stable.BoundedCompleteComparison
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherAlgebra.Stable.LeftCompletionIdempotent

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.1.18. Left bounded and left complete t-structures determine each
other. The left bounded objects form a stable subcategory, and the left completion is left complete.
Both constructions are functorial in t-exact functors. The restriction to left bounded objects is an
equivalence on t-exact functors between left complete t-structures, and the passage to left
completions is one for left bounded t-structures. -/
theorem leftBoundedLeftComplete : HASpec.leftBoundedLeftComplete.{u} := by
  refine ⟨fun C _ P Q hC h ↦ ?_, fun C D _ _ P Q P' Q' hC h hD h' ↦ ?_⟩
  · replace hC : IsStable C := hC
    replace h : IsTStructure P Q := h
    have hQ := h.isClosedUnderFiberSequences_bounded_right hC
    have hP := h.isClosedUnderFiberSequences_bounded_left hC
    have hQ₁ := hQ.isStable_fullSubcategory hC
    have h₁ := h.isTStructure_bounded_right hC
    have hι : IsTExact _ _ P Q _ := IsTExact.ι hC hQ
    refine ⟨⟨(isClosedUnderFiberSequences_iff_mem (mem_fullSubcategory_obj_zero _)).1 hQ,
        (isClosedUnderFiberSequences_iff_mem (mem_fullSubcategory_obj_zero _)).1 hP,
        (isClosedUnderFiberSequences_iff_mem fun x ↦ and_congr (mem_fullSubcategory_obj_zero _ x)
          (mem_fullSubcategory_obj_zero _ x)).1 (hQ.inf hP)⟩,
      ⟨hQ₁, h₁, hQ.bounded_inverseImage hC h.2.1 le_rfl⟩,
      ⟨h.isStable_leftCompletion hC, h.isTStructure_leftCompletion hC,
        h.isLeftComplete_leftCompletion hC⟩, ?_, fun θ hθ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hι.exists_leftCompletion hQ₁ hC h₁ h
      have := h.isIso_leftCompletion_bounded hC hi
      exact ⟨i, hi, SSet.categoricalEquivalences.of_isIso i, fun X ↦
        ⟨leftCompletionClass_inverseImage_iff hi P X, leftCompletionClass_inverseImage_iff hi Q X⟩⟩
    · replace hθ : IsLeftCompletionFunctor Q θ := hθ
      obtain ⟨θ₁, e, hθ₁⟩ := hθ.exists_categoricalEquivalences_bounded hC h
      exact ⟨hθ.isTExact hC h, θ₁, e, hθ₁, hθ.restrictClass_iff_of_comp_ι_eq hC h e⟩
  · replace hC : IsStable C := hC
    replace h : IsTStructure P Q := h
    replace hD : IsStable D := hD
    replace h' : IsTStructure P' Q' := h'
    refine ⟨existsUnique_isBoundedRestriction hC hD h h',
      existsUnique_isCompletionFunctor hC hD h h',
      fun hc hc' r hr ↦ IsBoundedRestriction.categoricalEquivalences_of_isLeftComplete
        hC hD h h' hc hc' hr,
      fun hb hb' c hc ↦ IsCompletionFunctor.categoricalEquivalences_of_bounded
        hC hD h h' hb hb' hc, fun F θ θ' hF hθ hθ' ↦ ?_⟩
    replace hF : IsTExact P Q P' Q' F := hF
    obtain ⟨F', e⟩ := hF.exists_leftCompletion hC hD h h'
    exact ⟨F', e, hF.areHomotopic_leftCompletion hC hD h h' hθ hθ' e⟩

end HABook
