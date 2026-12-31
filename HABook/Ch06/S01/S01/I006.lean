module

public import HASpec.Ch06.S01.S01.I006
import HigherAlgebra.Excision.Differentiable
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

public section

open HigherAlgebra.Limits HigherAlgebra.Excision
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

namespace HABook

/-- Higher Algebra, Definition 6.1.1.6. Colimit functors for sequences exist and are unique up to
homotopy, and a quasicategory is differentiable exactly when sequential colimits commute with finite
limits. -/
theorem differentiableCategory : HASpec.differentiableCategory.{u} := by
  intro C _
  have hC := admitsFiniteLimits_iff_exists_isLimitDiagram C
  exact ⟨fun h ↦ ⟨HasColimitsOfShape.exists_isColimitFunctor h,
      fun _ _ hL hL' ↦ IsColimitFunctor.areHomotopic hL hL'⟩,
    fun h L _ ↦ preservesFiniteLimitDiagrams_iff_isLeftExact (hC.2 h) L,
    (and_congr_left' hC.symm).trans ((isDifferentiable_iff C).trans (and_congr_left' hC))⟩

end HABook
