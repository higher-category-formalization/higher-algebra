module

public import HASpec.Ch02.S02.S01.I007
import HigherAlgebra.Operad.SymmetricCompatibleLocalization
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory

public section

open CategoryTheory HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Example 2.2.1.7. -/
theorem compatibleSymmetricLocalization : HASpec.compatibleSymmetricLocalization.{u} := by
  intro X _ q ⟨hq, hq'⟩ C
  have hq₁ : IsInfinityOperad q := by
    have h : IsInfinityOperad (q ≫ 𝟙 _) := hq'
    rwa [Category.comp_id] at h
  refine ⟨(exists_tensorProduct hq hq₁).imp fun _ ↦ isTensorFunctor_iff.1, fun G hG L _ ↦ ?_⟩
  refine Iff.trans ?_ (isCompatibleFamily_id_iff hq hq₁ (isTensorFunctor_iff.2 hG))
  simp only [IsCompatibleFamily, isTensorFunctor_iff]
  rfl

end HABook
