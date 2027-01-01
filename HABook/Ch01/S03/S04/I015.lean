module

public import HASpec.Ch01.S03.S04.I015
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses

open CategoryTheory HigherToposTheory HigherAlgebra.Localization
open scoped Simplicial

universe v u

namespace HABook

/-- Given factorization through a fixed localization, the induced comparison is an
equivalence precisely when the second map is also a localization at the same edges. -/
private theorem isLocalizationAt_iff_exists_comparison {K D C : SSet.{u}}
    [D.Quasicategory] [C.Quasicategory] {W : ∀ ⦃x y : K _⦋0⦌⦄, K.Edge x y → Prop}
    {q : K ⟶ D} (hq : IsLocalizationAt W q) {f : K ⟶ C}
    (factor : InvertsMorphisms W f → ∃ g : D ⟶ C, AreHomotopic (q ≫ g) f) :
    IsLocalizationAt W f ↔
      ∃ g : D ⟶ C, SSet.categoricalEquivalences g ∧ AreHomotopic (q ≫ g) f := by
  constructor
  · intro hf
    obtain ⟨g, h⟩ := factor hf.1
    exact ⟨g, categoricalEquivalences_of_isLocalizationAt hq hf h, h⟩
  · rintro ⟨g, hg, h⟩
    exact isLocalizationAt_of_areHomotopic
      (isLocalizationAt_comp_of_categoricalEquivalences hq hg) h

/-- Higher Algebra, Definition 1.3.4.15. The comparison from the localization of the
cofibrant objects at weak equivalences characterizes the underlying ∞-category. -/
public theorem underlyingInfinityCategoryFromCofibrantLocalization :
    HASpec.UnderlyingInfinityCategoryFromCofibrantLocalization.{v, u} := by
  intro A _ _ W D _ q hq C _ f
  exact isLocalizationAt_iff_exists_comparison hq
    (exists_areHomotopic_comp_of_isLocalizationAt hq)

end HABook
