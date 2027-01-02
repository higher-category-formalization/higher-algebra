module

public import HASpec.Ch03.S02.S04.I008
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.FiniteCoproducts

public section

open HigherAlgebra.Operad.CommutativeAlgebraCoproducts

universe u

namespace HABook

/-- Higher Algebra, Corollary 3.2.4.8 (p. 371). The ∞-category of commutative algebra objects of a
symmetric monoidal ∞-category admits all finite coproducts. -/
theorem commutativeAlgebrasFiniteCoproducts : HASpec.commutativeAlgebrasFiniteCoproducts.{u} := by
  unfold HASpec.commutativeAlgebrasFiniteCoproducts
  intro inert ρ isInfinityOperad inertEdge isOperadMap C _ p hp hp' CAlg I _ d
  exact exists_finiteCoproduct_commutativeAlgebras p hp hp' I d

end HABook
