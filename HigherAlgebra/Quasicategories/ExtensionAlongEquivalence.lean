module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Extension of functors along a categorical equivalence

Let `f : X ⟶ Y` be a categorical equivalence of quasicategories. Every functor `g : X ⟶ Z` to a
quasicategory extends along `f`, and the extension is unique up to homotopy. If `g` is a categorical
equivalence, then so is the extension.
-/

public section

open CategoryTheory HigherToposTheory HigherToposTheory.PresheafToposCotensors

universe w

namespace HigherAlgebra

variable {X Y Z : SSet.{w}} [X.Quasicategory] {f : X ⟶ Y}

/-- A functor extends along a categorical equivalence of quasicategories, uniquely up to homotopy.
-/
theorem exists_extension_along_categoricalEquivalence [Y.Quasicategory]
    (hf : SSet.categoricalEquivalences f) (g : X ⟶ Z) : ∃ E : Y ⟶ Z, AreHomotopic (f ≫ E) g ∧
      ∀ E' : Y ⟶ Z, AreHomotopic (f ≫ E') g → AreHomotopic E' E := by
  obtain ⟨s, h, h'⟩ := exists_homotopyInverse hf
  refine ⟨s ≫ g, by simpa using h.comp_right g, fun E' hE => ?_⟩
  exact (by simpa using h'.comp_right E' : AreHomotopic (s ≫ f ≫ E') E').symm.trans
    (hE.comp_left s)

/-- A functor is a categorical equivalence if its composite with a categorical equivalence is
homotopic to a categorical equivalence. -/
theorem categoricalEquivalences_of_areHomotopic_comp [Z.Quasicategory] {g : X ⟶ Z} {E : Y ⟶ Z}
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g)
    (h : AreHomotopic (f ≫ E) g) : SSet.categoricalEquivalences E :=
  MorphismProperty.of_precomp _ _ _ hf ((categoricalEquivalences_iff_of_areHomotopic' h).2 hg)

end HigherAlgebra
