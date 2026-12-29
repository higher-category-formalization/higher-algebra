module

public import HASpec.Ch01.S02.S01.I006
import HigherAlgebra.Stable.TruncationFunctors

public section

open HigherToposTheory
open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Corollary 1.2.1.6. The full subcategory `C≤n` is closed under limits, and
`C≥n` is closed under colimits. -/
theorem tStructureClosure : HASpec.tStructureClosure.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) n K
  exact ⟨fun p hp hK ↦
      IsTruncationPair.range_le_of_isLimitDiagram hC (h.isTruncationPair_add_one hC n) hp hK,
    fun p hp hK ↦
      IsTruncationPair.range_le_of_isColimitDiagram hC (h.isTruncationPair hC n) hp hK⟩

end HABook
