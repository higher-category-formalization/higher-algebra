module

public import HASpec.AppB.S03.I015
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

universe u

open CategoryTheory SSet
open HigherToposTheory.SimplicialMap (isCategoricalFibration_iff_categoricalFibrations)

/-- HA B.3.15. Pullback along a flat categorical fibration between quasicategories preserves
categorical equivalences over the base. -/
public theorem HABook.pullbackEquivalenceAlongFlatCategoricalFibration :
    HASpec.PullbackEquivalenceAlongFlatCategoricalFibration.{u} := by
  intro C D _ _ p hp A B g hg f
  exact HigherAlgebra.FlatFibration.categoricalEquivalences_pullbackMap_of_isFlat p
    ((isCategoricalFibration_iff_categoricalFibrations p).1 hp.1)
    (fun σ ↦ (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap p σ).2 (hp.2 σ)) g hg f
