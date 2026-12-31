module

public import HASpec.Ch07.S03.S02.I001
import HigherAlgebra.Adjunction.RelativeUnit
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

public section

open HigherToposTheory.SimplicialMap (isCategoricalFibration_iff_categoricalFibrations)

universe u

namespace HABook

/-- Higher Algebra, Proposition 7.3.2.1. A right adjoint over a base whose unit projects to an
equivalence at every object can be replaced by a left adjoint strictly over the base whose unit
projects strictly to the identity transformation. -/
theorem relativeAdjointEquivalence : HASpec.relativeAdjointEquivalence.{u} := by
  intro C D E _ _ _ q p G hq hp over
  refine (HigherAlgebra.Adjunction.exists_leftAdjoint_over_iff
    ((isCategoricalFibration_iff_categoricalFibrations p).1 hp)
    ((isCategoricalFibration_iff_categoricalFibrations q).1 hq) over).trans ?_
  exact ⟨fun ⟨F, hF, u, hu, hm⟩ ↦ ⟨F, u, hu, hm, hF⟩,
    fun ⟨F, u, hu, hm, hF⟩ ↦ ⟨F, hF, u, hu, hm⟩⟩

end HABook
