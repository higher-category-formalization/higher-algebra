module

public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Colimit diagrams in two localizations

Two localizations of a simplicial set at the same class of edges are equivalent under the simplicial
set. So a cocone in the simplicial set becomes a colimit diagram in one of them if and only if it
becomes a colimit diagram in the other one (`isColimitDiagram_comp_iff_of_isLocalizationAt`).
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

/-- A cocone in `C` becomes a colimit diagram in a localization of `C` if and only if it becomes a
colimit diagram in another localization of `C` at the same edges. -/
theorem isColimitDiagram_comp_iff_of_isLocalizationAt {K C D D' : SSet.{u}} [D.Quasicategory]
    [D'.Quasicategory] {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {L : C ⟶ D} {L' : C ⟶ D'}
    (hL : IsLocalizationAt S L) (hL' : IsLocalizationAt S L') (q : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (q ≫ L) ↔ IsColimitDiagram (q ≫ L') := by
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hL hL'.1
  refine (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_of_isLocalizationAt hL hL' hk) (q ≫ L)).symm.trans ?_
  exact isColimitDiagram_comp_iff_of_areHomotopic hk q

end HigherAlgebra.Localization
