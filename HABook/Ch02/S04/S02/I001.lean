module

public import HASpec.Ch02.S04.S02.I001
import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
-- Unfold the HTT alias for the simplex join isomorphism used in the specified legs.
import all HigherToposTheory.Chapter1.SimplicialJoin

public section

open CategoryTheory

universe u

/-- Higher Algebra, Definition 2.4.2.1. The product test on the projection edges and
the limit test on discrete cones define the same monoid objects and hence the same
full subcategory, including the condition at arity zero. -/
theorem HABook.operadMonoidCriterion : HASpec.operadMonoidCriterion.{u} := by
  unfold HASpec.operadMonoidCriterion
  intro leg X C _ _ p _ byLegs byCones span
  have h (M : X ⟶ C) : byLegs M ↔ byCones M :=
    (HigherAlgebra.Operad.isOperadMonoid_iff_isProductCone (p := p) (π := M)).symm.trans
      HigherAlgebra.Operad.isOperadMonoid_iff_projections
  exact ⟨h, congrArg span (funext fun M ↦ propext (h M))⟩
