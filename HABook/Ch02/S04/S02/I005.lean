module

public import HASpec.Ch02.S04.S02.I005
import HigherAlgebra.Operad.Cartesian.AlgebraComparison
import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
-- Identify the specified cone legs by unfolding the alias for the join isomorphism.
import all HigherToposTheory.Chapter1.SimplicialJoin

open CategoryTheory MonoidalClosed SSet HigherAlgebra HigherAlgebra.Operad
open HigherToposTheory (fullSubcategory)

universe u

/-- Higher Algebra, Proposition 2.4.2.5 (September 2017, p. 293).
Postcomposition with a Cartesian structure identifies operadic algebras
with monoids for the same operad. The product condition is imposed on
the images of the given projections, including the empty family. -/
public theorem HABook.cartesianAlgebrasEquivMonoids :
    HASpec.cartesianAlgebrasEquivMonoids.{u} := by
  unfold HASpec.cartesianAlgebrasEquivMonoids
  intro leg products X D O _ _ _ p π r hp hop hr hprod ha hv P B
  have hw : IsWeakCartesianStructure p π :=
    ⟨isOperadMonoid_iff_isProductCone.mpr hprod, ⟨hp, hop⟩, ha⟩
  have hB : B = operadMonoidSubcomplex r D := by
    apply congrArg (fullSubcategory _)
    exact funext fun _ ↦ propext isOperadMonoid_iff_isProductCone.symm
  rw [hB]
  exact exists_categoricalEquivalences_operadMonoids hw hv hr
