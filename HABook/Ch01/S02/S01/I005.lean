module

public import HASpec.Ch01.S02.S01.I005
import HigherAlgebra.Stable.TruncationFunctors

public section

open HigherToposTheory
open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.1.5. For a t-structure the full subcategory `C≤n` is
reflective. -/
theorem tStructureLocalization : HASpec.tStructureLocalization.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) n
  exact IsTruncationPair.isReflectiveSubcategory hC (h.isTruncationPair_add_one hC n)

end HABook
