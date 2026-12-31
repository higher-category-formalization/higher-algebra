module

public import HASpec.Ch02.S03.S02.I011
import HigherAlgebra.Operad.Generalized.FamilyCriterion

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.3.2.11. -/
theorem familyOfOperadsIffFibration : HASpec.familyOfOperadsIffFibration.{u} :=
  fun _ _ _ _ hp ↦ (HigherAlgebra.Operad.isOperadFamily_iff_isGeneralizedOperad hp).symm

end HABook
