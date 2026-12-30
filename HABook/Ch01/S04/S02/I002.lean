module

public import HASpec.Ch01.S04.S02.I002
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Stable.FiniteLimits

public section

open HigherAlgebra.Excision HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Remark 1.4.2.2. Reduced excision characterizes finite
limit preservation for stable sources, finite colimit preservation for
stable targets, and exactness when both categories are stable. -/
theorem reducedExcisiveIffExact : HASpec.reducedExcisiveIffExact.{u} := by
  intro C D _ _ hC fin F
  exact ⟨fun hc => reduced_excisive_iff_preservesFiniteLimits
      (isStable_iff_isStableQuasicategory.2 hc),
    fun hd => reduced_excisive_iff_preservesFiniteColimits hC fin
      (isStable_iff_isStableQuasicategory.2 hd),
    fun hc hd => reduced_excisive_iff_isExact (isStable_iff_isStableQuasicategory.2 hc)
      (isStable_iff_isStableQuasicategory.2 hd)⟩

end HABook
