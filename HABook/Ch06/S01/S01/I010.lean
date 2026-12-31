module

public import HASpec.Ch06.S01.S01.I010
import HigherAlgebra.Excision.NExcisive.Approximation
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

public section

open HigherAlgebra.Excision
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

namespace HABook

/-- Higher Algebra, Theorem 6.1.1.10. The left adjoint of the inclusion of the `n`-excisive functors
is the colimit of a sequence of functors, each of which is a finite limit of values of the previous
one. -/
theorem nExcisiveApproximation : HASpec.nExcisiveApproximation.{u} := by
  intro C D _ _ hC ht hD
  exact exists_leftAdjoint_nExcisiveFunctors_ι C D hC ht
    ⟨(admitsFiniteLimits_iff_exists_isLimitDiagram D).2 hD.1, hD.2⟩

end HABook
