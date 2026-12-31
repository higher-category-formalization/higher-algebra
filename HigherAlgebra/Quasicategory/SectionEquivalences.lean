module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage

/-!
# Equivalences and strict sections

Let `F` be an equivalence of quasicategories. Two functors to the source of `F` are equivalent if
their composites with `F` are. Every strict section of `F` is right adjoint to `F`.
-/

public section

open CategoryTheory SSet HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

variable {A B T : SSet.{u}} [A.Quasicategory] [B.Quasicategory]

/-- Two functors are equivalent if their composites with an equivalence are equivalent. -/
theorem areHomotopic_of_comp_categoricalEquivalences {F : A ⟶ B} (hF : categoricalEquivalences F)
    {f g : T ⟶ A} (h : AreHomotopic (f ≫ F) (g ≫ F)) : AreHomotopic f g :=
  ColimitCompletion.areHomotopic_of_comp_isFullyFaithful
    (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences hF) h

/-- If `F` is an equivalence, then every strict section of `F` is right adjoint to `F`. -/
theorem isQuasicategoryLeftAdjoint_section_of_categoricalEquivalences {F : A ⟶ B} {G : B ⟶ A}
    (hF : categoricalEquivalences F) (h : G ≫ F = 𝟙 B) : IsQuasicategoryLeftAdjoint F G := by
  refine isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (areHomotopic_of_comp_categoricalEquivalences hF ?_) (h ▸ .refl _)
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]
  exact .refl _

end HigherAlgebra.Quasicategory
