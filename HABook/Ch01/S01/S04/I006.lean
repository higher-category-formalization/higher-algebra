module

public import HASpec.Ch01.S01.S04.I006
import HigherAlgebra.Stable.FilteredColimits

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.1.4.6. The quasicategory of stable quasicategories and exact
functors has small filtered colimits, and the inclusion in the quasicategory of quasicategories
preserves them. -/
theorem stableCategoriesFilteredColimits : HASpec.stableCategoriesFilteredColimits.{u} :=
  fun _ _ hK => ⟨exists_isColimitDiagram_stableQuasicategories hK,
    isColimitDiagram_iff_comp_ι_stableQuasicategories hK⟩

end HABook
