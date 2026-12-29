module

public import HASpec.Ch01.S04.S02.I015
import HigherAlgebra.Excision.LoopedComparison

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.4.2.15 (September 2017, pp. 144–145). -/
theorem loopedExcisionComparison : HASpec.loopedExcisionComparison.{u} :=
  HigherAlgebra.Excision.loopedExcisionComparison

end HABook
