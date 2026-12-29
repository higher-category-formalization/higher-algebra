module

public import HASpec.Ch02.S04.S01.I002
import HigherAlgebra.FinitePointed.ChosenSubset

public section

universe u

namespace HABook

/-- Higher Algebra, Notation 2.4.1.2. The projection from Γ× is a Grothendieck fibration,
and its nerve is a Cartesian fibration. The chosen lift takes the inverse image. -/
theorem pointedSubsetFibration : HASpec.pointedSubsetFibration.{u} :=
  HigherAlgebra.FinitePointed.ChosenSubset.fibration.{u}

end HABook
