module

public import HASpec.Ch01.S03.S04.I002
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.MarkedReplacement
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction

public section

universe u

open HigherToposTheory.MarkedSSet HigherAlgebra.Localization

namespace HABook

/-- Higher Algebra, Remark 1.3.4.2: a localization exists, and it can be computed by any fibrant
replacement of marked simplicial sets. -/
theorem existsInvertingMorphisms : HASpec.existsInvertingMorphisms.{u} := by
  intro C _ W
  refine ⟨?_, ?_, fun X hX i hi ↦ ?_⟩
  · obtain ⟨D, hD, f, hf⟩ :=
      exists_isLocalizationAt C fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W
    exact ⟨D, hD, f, isLocalizationAt_mem_iff.1 hf⟩
  · obtain ⟨_, p, hp, i, hi⟩ :=
      exists_markedAnodyne_to_natural (overPointFunctor.obj (ofEdges C W))
    exact ⟨_, i, isCartesianFibrant_natural p hp, isCartesianEquivalence_of_markedAnodyne i hi⟩
  · obtain ⟨hD, h⟩ := isLocalizationAt_of_isCartesianFibrant hX i hi
    exact ⟨hD, isLocalizationAt_mem_iff.1 h⟩

end HABook
