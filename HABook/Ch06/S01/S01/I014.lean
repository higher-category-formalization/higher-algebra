module

public import HASpec.Ch06.S01.S01.I014
import HigherAlgebra.Excision.NExcisive

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Corollary 6.1.1.14. An `n`-excisive functor is `m`-excisive for every
`m ≥ n`. -/
theorem excisiveOfLargerDegree : HASpec.excisiveOfLargerDegree.{u} := by
  intro _ _ _ _ _ _ _ _ _ hnm h
  exact IsNExcisive.of_le h hnm

end HABook
