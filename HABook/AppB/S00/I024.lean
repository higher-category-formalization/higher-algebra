module

public import HASpec.AppB.S00.I024
import HigherAlgebra.MarkedSimplicialSet.ConstantCategoricalPattern

public section

open HigherAlgebra HigherAlgebra.Quasicategory

universe u

namespace HABook

/-- Higher Algebra, Remark B.0.24, with the correction for condition (6) and the example that shows
that the correction is necessary. -/
theorem constantWeaklyContractibleDiagrams :
    HASpec.constantWeaklyContractibleDiagrams.{u} := by
  unfold HASpec.constantWeaklyContractibleDiagrams
  intro _ _ _ _ _ _
  refine ⟨?_, exists_not_cocartesianSectionsAreLimits.{u, u}⟩
  rintro X S K f p hf hK ⟨s, rfl⟩
  exact ⟨isCocartesianFibration_pullback_snd_const f s,
    isClassifiedByLimitDiagram_pullback_snd_const f hK s,
    cocartesianSectionsAreLimits_const f hK s⟩

end HABook
