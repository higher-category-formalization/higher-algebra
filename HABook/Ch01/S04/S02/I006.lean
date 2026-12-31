module

public import HASpec.Ch01.S04.S02.I006
import HigherAlgebra.FiniteSpaces.UniversalProperty

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.4.2.6: evaluation at the one-point space induces an equivalence
from right exact functors on finite spaces to any quasicategory admitting finite colimits. -/
theorem finiteSpacesUniversalProperty : HASpec.finiteSpacesUniversalProperty.{u} :=
  HigherAlgebra.FiniteSpaces.isCategoricalEquivalence_evalAtPoint_rightExact.{u}

end HABook
