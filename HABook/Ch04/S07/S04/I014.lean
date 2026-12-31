module

public import HASpec.Ch04.S07.S04.I014
import HigherAlgebra.Quasicategories.AdjointableSquares

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 4.7.4.14. Suppose that `G` and `G'` have left adjoints and that `U` and
`V` have right adjoints. Then a square of ∞-categories is left adjointable if and only if the
transposed square is right adjointable. -/
theorem leftRightAdjointable : HASpec.leftRightAdjointable.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
    HigherAlgebra.Quasicategories.leftAdjointable_iff_rightAdjointable_symm

end HABook
