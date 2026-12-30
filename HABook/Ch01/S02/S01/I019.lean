module

public import HASpec.Ch01.S02.S01.I019
import HigherAlgebra.Stable.CompleteTStructure

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.1.19. If a stable quasicategory with a t-structure has countable
products and `C≥0` is closed under them, then it is left complete if and only if every object that
lies in `C≥n` for all `n` is zero. -/
theorem leftCompleteCriterion : HASpec.leftCompleteCriterion.{u} :=
  fun _ _ _ _ hC h hp hP ↦ IsTStructure.isLeftComplete_iff hC h hp hP

end HABook
