module

public import HASpec.AppB.S03.I001
import HigherAlgebra.Fibrations.FlatCategoricalFibrations

universe u

open CategoryTheory SSet

/-- HA B.3.1. Flatness over the identity 2-simplex is the printed criterion on the inverse image
of the middle horn. -/
public theorem HABook.flatOverTwoSimplexCriterion :
    HASpec.FlatOverTwoSimplexCriterion.{u} := by
  intro X _ p
  exact HigherAlgebra.FlatFibration.pullbackMap_id_iff_pullback_fst p
