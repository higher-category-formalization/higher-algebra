module

public import HASpec.Ch06.S01.S01.I017
import HigherAlgebra.Excision.StableCubes

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Corollary 6.1.1.17. A functor of stable quasicategories is `n`-excisive exactly
when its opposite is. -/
theorem excisiveOpposite : HASpec.excisiveOpposite.{u} := by
  intro _ _ _ _ hC hD n F
  exact (isNExcisive_op_iff hC hD n F).symm

end HABook
