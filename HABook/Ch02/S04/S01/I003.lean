module

public import HASpec.Ch02.S04.S01.I003
import HigherAlgebra.FinitePointed.ChosenSubset

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.4.1.3. Selecting all ordinary inputs gives a section
of the projection and of the induced map of nerves. -/
theorem pointedSubsetSection : HASpec.pointedSubsetSection.{u} :=
  HigherAlgebra.FinitePointed.ChosenSubset.sectionEquations.{u}

end HABook
