module

public import HASpec.Ch02.S01.S03.I009
import HigherAlgebra.Operad.PointedOperadAlgebras

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.3.9. -/
theorem unitalArrowRestriction : HASpec.unitalArrowRestriction.{u} :=
  ⟨inferInstanceAs HigherAlgebra.FinitePointed.atMostOnePreimage.{u}.IsMultiplicative,
    HigherAlgebra.Operad.nonempty_unique_pointedArrow, fun α _ _ _ h hp ↦
      HigherAlgebra.Operad.exists_trivialKanFibrations_pointedAlgebras h hp α⟩

end HABook
