module

public import HigherAlgebra.ModelCategory.RelativeNerveComparison
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
-- The localization given by a fibrant replacement of a marked nerve is private there.
import all HigherAlgebra.ModelCategory.RelativeNerveLocalization

/-!
# Strict diagrams in the underlying ∞-category of a combinatorial model category

Let `C` be a category with weak equivalences and let `L : nerve C ⟶ D` be its localization. We say
that `C` has strict diagrams of shape `I` if each diagram `nerve I ⟶ D` is homotopic to the image of
a functor `I ⥤ C`. This property can be transported along a functor that induces a Cartesian
equivalence of marked nerves.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.MarkedSSet
open HigherAlgebra.ModelCategory
open scoped Simplicial

universe u z

namespace HigherAlgebra.ModelCategory

/-- Every diagram of shape `I` in a localization of `C` at the weak equivalences is homotopic to the
image of a functor from `I` to `C`. -/
@[expose] def HasStrictDiagrams (I : Type u) [Category.{z} I] (C : Type u) [Category.{z} C]
    [CategoryWithWeakEquivalences C] : Prop :=
  ∀ (D : SSet.{max u z}) [D.Quasicategory] (L : nerve C ⟶ D), IsLocalizationAt
    (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L →
      ∀ p : nerve I ⟶ D, ∃ F : I ⥤ C, AreHomotopic (nerveMap F ≫ L) p

variable {C C' : Type u} [Category.{z} C] [Category.{z} C'] [CategoryWithWeakEquivalences C]
  [CategoryWithWeakEquivalences C'] [(weakEquivalences C).ContainsIdentities]
  [(weakEquivalences C').ContainsIdentities]

/-- If `G` induces a Cartesian equivalence of marked nerves, then the localization of the target
restricts to a localization of the source. -/
theorem isLocalizationAt_nerveMap_comp (G : C ⥤ C')
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (h : absoluteCartesianEquivalences (relativeNerveMap G hG)) {D : SSet.{max u z}}
    [D.Quasicategory] {L : nerve C' ⟶ D} (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C') (n := 1) e.edge)) L) :
    IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge))
      (nerveMap G ≫ L) := by
  obtain ⟨Z, p, hp, i, hi⟩ :=
    exists_markedAnodyne_to_natural (overPointFunctor.obj (relativeNerve C'))
  have hi' := isCartesianEquivalence_of_markedAnodyne i hi
  obtain ⟨hZ, h₁⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp) i hi'
  obtain ⟨-, h₂⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp)
    (overPointFunctor.map (relativeNerveMap G hG) ≫ i)
    ((cartesianEquivalences _).comp_mem _ _ h hi')
  obtain ⟨k, hk⟩ := Localization.exists_areHomotopic_comp_of_isLocalizationAt h₁ hL.1
  have hk' := Localization.categoricalEquivalences_of_isLocalizationAt h₁ hL hk
  have h₃ := Localization.isLocalizationAt_comp_of_categoricalEquivalences h₂ hk'
  refine Localization.isLocalizationAt_of_areHomotopic h₃ ?_
  have e : (overPointFunctor.map (relativeNerveMap G hG) ≫ i).left.hom ≫ k =
      nerveMap G ≫ i.left.hom ≫ k := Category.assoc (nerveMap G) i.left.hom k
  exact (congrArg (AreHomotopic · (nerveMap G ≫ L)) e).mpr (hk.comp_left (nerveMap G))

/-- Strict diagrams can be transported along a functor that induces a Cartesian equivalence of
marked nerves. -/
theorem HasStrictDiagrams.of_absoluteCartesianEquivalences {I : Type u} [Category.{z} I]
    (H : HasStrictDiagrams I C) (G : C ⥤ C')
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (h : absoluteCartesianEquivalences (relativeNerveMap G hG)) : HasStrictDiagrams I C' := by
  intro D _ L hL p
  obtain ⟨F, hF⟩ := H D (nerveMap G ≫ L) (isLocalizationAt_nerveMap_comp G hG h hL) p
  exact ⟨F ⋙ G, hF⟩

end HigherAlgebra.ModelCategory
