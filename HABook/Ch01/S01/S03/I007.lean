module

public import HASpec.Ch01.S01.S03.I007
import HigherAlgebra.Stable.IdempotentCompletion
import HigherToposTheory.Chapter5.FreeCocompletionIdempotent

public section

universe u

namespace HABook

/-- Higher Algebra, Corollary 1.1.3.7. A stable quasicategory has an idempotent completion, and
every idempotent completion of it is stable. -/
theorem idempotentCompletionStable : HASpec.idempotentCompletionStable.{u} := by
  intro C _ hC
  exact ⟨HigherToposTheory.exists_sameUniverse_idempotentCompletion C, fun _ _ _ hf =>
    HigherAlgebra.Stable.IsStable.of_isIdempotentCompletion hC hf⟩

end HABook
