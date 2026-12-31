module

public import HASpec.Ch05.S02.S01.I010
import HigherAlgebra.Quasicategories.TwistedArrowRepresentability

public section

open HigherAlgebra.Quasicategories

universe u

namespace HABook

/-- Higher Algebra, Proposition 5.2.1.10. For an ∞-category `X`, the twisted arrows pairing
`twistedArrowProjection X : twistedArrow X ⟶ X × Xᵒᵖ` is left and right representable, and a
twisted arrow is left universal or right universal if and only if it is an equivalence in `X`. -/
theorem twistedArrowsRepresentable : HASpec.twistedArrowsRepresentable.{u} :=
  twistedArrowRepresentability

end HABook
