module

public import HASpec.Ch01.S01.S04.I004
import HigherAlgebra.Stable.StableSubcategory

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Theorem 1.1.4.4. The quasicategory of stable quasicategories and exact functors
has small limits, and the inclusion in the quasicategory of quasicategories preserves them. -/
theorem stableCategoriesLimits : HASpec.stableCategoriesLimits.{u} :=
  ⟨quasicategory_stableQuasicategories, fun _ _ =>
    ⟨exists_isLimitDiagram_stableQuasicategories, isLimitDiagram_iff_comp_ι_stableQuasicategories⟩⟩

end HABook
