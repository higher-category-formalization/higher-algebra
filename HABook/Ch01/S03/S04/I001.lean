module

public import HASpec.Ch01.S03.S04.I001
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint

public section

universe u

open HigherAlgebra.Localization

namespace HABook

/-- Higher Algebra, Definition 1.3.4.1: the localization is unique up to equivalence. -/
theorem invertingMorphisms : HASpec.invertingMorphisms.{u} := by
  intro C _ W D₁ D₂ _ _ f₁ f₂ h₁ h₂
  replace h₁ := isLocalizationAt_mem_iff.2 h₁
  replace h₂ := isLocalizationAt_mem_iff.2 h₂
  obtain ⟨g, -, hg, -⟩ := h₁.exists_comparison h₂
  exact ⟨⟨g, hg⟩, fun _ ↦ categoricalEquivalences_of_isLocalizationAt h₁ h₂,
    fun _ _ h h' ↦ areHomotopic_of_isLocalizationAt h₁ (h.trans h'.symm)⟩

end HABook
