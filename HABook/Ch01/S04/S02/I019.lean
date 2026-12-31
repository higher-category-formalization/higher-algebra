module

public import HASpec.Ch01.S04.S02.I019
import HigherAlgebra.Excision.FreePointingEquivalence

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.4.2.19. -/
theorem excisionAlongFreePointing : HASpec.excisionAlongFreePointing.{u} :=
  HigherAlgebra.Excision.excisionAlongFreePointing.{u}

end HABook
