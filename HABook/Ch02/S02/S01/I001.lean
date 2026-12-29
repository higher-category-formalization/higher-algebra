module

public import HASpec.Ch02.S02.S01.I001
import HigherAlgebra.Operad.MonoidalColocalization
import HigherAlgebra.Operad.TensorFunctorStability
import HigherAlgebra.Quasicategory.CocartesianHomotopies

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Opposite SSet

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.2.1.1. -/
theorem operadFullSubcategory : HASpec.operadFullSubcategory.{u} := by
  refine ⟨fun X _ q hq P hP ↦ ?_, fun O X _ _ r p hr ⟨hp, hq⟩ P hP ↦ ?_⟩
  · have hD := isRepleteClass_fiberClass (p := q) P
    exact ⟨⟨inferInstance, hD.isInfinityOperad hq⟩, (hD.isSuboperad hq.1).isOperadMap_ι hq.1,
      fun c ↦ (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).trans
        ((hD.directSums_iff_of_one (nerveFiber_over c)).trans (fiberClass_iff c))⟩
  have hD := isRepleteClass_fiberClass (p := p ≫ r) P
  have hs := isStableUnderOperations_iff_exists hr hp hq hD
  simp only [isTensorFunctor_iff] at hs
  have hs' := isStableUnderOperations_iff_forall hr hp hq hD
  simp only [isTensorFunctor_iff] at hs'
  refine ⟨hs.symm.trans hs', fun h ↦ ?_⟩
  replace h := hs.2 h
  refine ⟨⟨inferInstance, h.isCocartesianFibration hp hr.1 hD, hD.isInfinityOperad hq⟩,
    ⟨rfl, (hD.isSuboperad hq.1).isOperadMap_ι hq.1, fun e he ↦ ?_⟩, fun hR ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    rw [SSet.yonedaEquiv_symm_comp]
    exact (h.isCocartesianEdge_iff hp hr.1 hD (e := Edge.mk' e)).1 he
  · have H := h.hasFiberColocalizations hp hr.1 hD hR
    refine ⟨?_, fun L α ⟨hL, _, _, hα, _⟩ ↦ H.isOperadMap hp hr hq hD hL α fun x z hz ↦
      (hα x).2 z ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 hz)⟩
    obtain ⟨L, α, hL, hadj, hα, hαp⟩ := h.exists_colocalization H hp hr hq hD
    refine ⟨L, α, ⟨hL, app_homEdge_edge_of_comp_eq α ?_, hadj, fun x ↦ ⟨(L.app _ x).property,
      fun d hd ↦ hα x d ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 hd)⟩,
        isIso_homMk_homEdge_of_isColocalizing α hα⟩, hαp⟩
    rw [hαp, Category.id_comp]

end HABook
