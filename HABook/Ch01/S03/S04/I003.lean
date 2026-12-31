module

public import HASpec.Ch01.S03.S04.I003
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.InvertingEdges
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.Localizations

public section

universe u

open CategoryTheory HigherToposTheory HigherAlgebra.Localization
open scoped Simplicial

namespace HABook

/-- Higher Algebra, Example 1.3.4.3: a reflector onto a full subcategory inverts the edges that it
carries to equivalences, and the subcategory is equivalent to every such localization. -/
theorem localizationInvertsMorphisms : HASpec.localizationInvertsMorphisms.{u} := by
  intro C _ P L h W
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hW : (fun ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y) ↦ SSet.yonedaEquiv.symm e.edge ∈ W) =
      fun _ _ e ↦ IsIso (SSet.HomotopyCategory.homMk (e.map L)) := by
    funext x y e
    exact propext (isEquivalenceEdge_yonedaEquiv_symm_comp_iff e L)
  refine ⟨isLocalizationAt_mem_iff.1 ?_, fun D _ f hf ↦ ?_⟩
  · rw [hW]
    exact (isLocalizationFunctor_of_leftAdjoint_fullSubcategory P h).isLocalizationAt
  · replace hf := isLocalizationAt_mem_iff.2 hf
    rw [hW] at hf
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_inclusion_comp h (isFullyFaithful_fullSubcategory_ι P) hf)

end HABook
