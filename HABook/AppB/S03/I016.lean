module

public import HASpec.AppB.S03.I016
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

universe u

open CategoryTheory SSet
open HigherToposTheory.SimplicialMap (isCategoricalFibration_iff_categoricalFibrations)

/-- HA B.3.16. Flat categorical fibrations between quasicategories are closed under
composition. -/
public theorem HABook.flatCategoricalFibrationComp :
    HASpec.FlatCategoricalFibrationComp.{u} := by
  intro C D E _ _ _ f g hf hg
  have hf' := (isCategoricalFibration_iff_categoricalFibrations f).1 hf.1
  have hg' := (isCategoricalFibration_iff_categoricalFibrations g).1 hg.1
  have h := HigherAlgebra.FlatFibration.isFlat_comp f g hf'
    (fun σ ↦ (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap f σ).2 (hf.2 σ))
    (fun σ ↦ (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap g σ).2 (hg.2 σ))
  exact ⟨(isCategoricalFibration_iff_categoricalFibrations _).2
      (categoricalFibrations.comp_mem f g hf' hg'),
    fun σ ↦ (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap (f ≫ g) σ).1 (h σ)⟩
