module

public import HASpec.Ch05.S02.S01.I008
import HigherAlgebra.Quasicategory.FiberFinalObjects

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 5.2.1.8. Universal objects and representability of pairings of
∞-categories. -/
theorem universalObjectsOfPairings : HASpec.universalObjectsOfPairings.{u} :=
  HigherAlgebra.Quasicategory.pairing_universalObjects_properties

end HABook
