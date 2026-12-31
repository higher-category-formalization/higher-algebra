module

public import HASpec.Ch01.S04.S02.I010
import HigherAlgebra.Excision.PointedFiniteLimits

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.4.2.10 (p. 142). -/
theorem reducedExcisivePointedFiniteLimits :
    HASpec.reducedExcisivePointedFiniteLimits.{u} := by
  intro C D _ _ hC _ hD
  exact HigherAlgebra.Excision.reducedExcisivePointedFiniteLimits hC hD

end HABook
