module

public import HASpec.Ch02.S02.S01.I002
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory SSet

universe u

namespace HABook

/-- Higher Algebra, Remark 2.2.1.2. -/
theorem symmetricMonoidalSubcategory : HASpec.symmetricMonoidalSubcategory.{u} := by
  intro X _ q ⟨hq, hq'⟩ C isUnit isProduct
  have hq₁ : IsInfinityOperad q := by
    have h : IsInfinityOperad (q ≫ 𝟙 _) := hq'
    rwa [Category.comp_id] at h
  refine ⟨exists_unitObject hq hq₁, (exists_tensorProduct hq hq₁).imp fun _ ↦ isTensorFunctor_iff.1,
    fun u G hu hG P hP ↦ ?_⟩
  refine Iff.trans ?_ (isStableUnderOperations_fiberClass_iff hq hq₁ hu (isTensorFunctor_iff.2 hG))
  have hD : IsRepleteClass (q ≫ 𝟙 _) (fiberClass P) := by
    rw [Category.comp_id]
    exact isRepleteClass_fiberClass P
  have h := isStableUnderOperations_iff_exists isInfinityOperad_id hq hq' hD
  simp only [isTensorFunctor_iff] at h
  exact h.symm

end HABook
