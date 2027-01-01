module

public import HASpec.Ch06.S02.S01.I004
import HigherAlgebra.Differentiation.LeftExact

open HigherAlgebra.Differentiation
open HigherToposTheory.LeftExactInfinityCategories (admitsFiniteLimits_iff_exists_isLimitDiagram)

universe u

/-- Higher Algebra, Example 6.2.1.4. A left exact functor induces its derivative
by postcomposition on spectrum objects. -/
public theorem HABook.derivativeOfLeftExactFunctor : HASpec.derivativeOfLeftExactFunctor.{u} := by
  intro C D _ _ F hC hD hF
  exact exhibitsUnaryDerivative_of_preservesFiniteLimits
    ((admitsFiniteLimits_iff_exists_isLimitDiagram C).2 hC)
    ((admitsFiniteLimits_iff_exists_isLimitDiagram D).2 hD) hF
