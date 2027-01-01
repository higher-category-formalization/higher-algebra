module

public import HigherAlgebra.ModelCategory.RelativeNerveComparison
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.MarkedReplacement
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction

/-!
# Localizations and Cartesian equivalences of marked nerves

Let `C` and `D` be categories with weak equivalences, and mark the weak equivalences in their
nerves. A Cartesian equivalence between the marked nerves induces a categorical equivalence between
the localizations at the weak equivalences (`exists_categoricalEquivalences_of_isLocalizationAt`).
Indeed, a fibrant replacement of the marked nerve of `D` is a localization of both nerves.

An equivalence of categories that preserves and reflects weak equivalences is an example
(`absoluteCartesianEquivalences_relativeNerveMap_of_isEquivalence`).
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u z

namespace HigherAlgebra.ModelCategory

variable {C D : Type u} [Category.{z} C] [Category.{z} D]
  [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]
  [(weakEquivalences C).ContainsIdentities] [(weakEquivalences D).ContainsIdentities]

/-- A map from the marked nerve of `C` to a fibrant marked simplicial set that is a Cartesian
equivalence over the point is a localization at the weak equivalences. -/
private theorem isLocalizationAt_of_relativeNerve {X : MarkedSSetOver (Δ[0] : SSet.{max u z})}
    (hX : IsCartesianFibrant X) (i : overPointFunctor.obj (relativeNerve C) ⟶ X)
    (hi : IsCartesianEquivalence i) : X.left.obj.Quasicategory ∧
      IsLocalizationAt (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge))
        (C := nerve C) i.left.hom := by
  have key (W : Set ((Δ[1] : SSet.{max u z}) ⟶ nerve C)) (hW)
      (h : (relativeNerve C).marked ∪ Set.range SSet.const = W)
      (j : overPointFunctor.obj ⟨nerve C, W, hW⟩ ⟶ X) (hj : IsCartesianEquivalence j) :
      X.left.obj.Quasicategory ∧ IsLocalizationAt
        (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ (relativeNerve C).marked) j.left.hom := by
    subst h
    exact Localization.isLocalizationAt_of_isCartesianFibrant hX j hj
  obtain ⟨hQ, h⟩ := key _ (relativeNerve C).const_mem (Set.union_eq_self_of_subset_right
    (Set.range_subset_iff.2 (relativeNerve C).const_mem)) i hi
  have hW : (fun x y (e : (nerve C).Edge x y) ↦ SSet.yonedaEquiv.symm e.edge ∈
      (relativeNerve C).marked) = fun x y (e : (nerve C).Edge x y) ↦
        WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge) := funext₃ fun _ _ e ↦ by
    change WeakEquivalence (ComposableArrows.hom (C := C) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = _
    rw [Equiv.apply_symm_apply]
  exact ⟨hQ, hW ▸ h⟩

/-- Two localizations of the same simplicial set at the same edges are equivalent. -/
private theorem exists_categoricalEquivalences {K X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {S : ∀ ⦃x y : K _⦋0⦌⦄, K.Edge x y → Prop} {L : K ⟶ X} {L' : K ⟶ Y}
    (hL : IsLocalizationAt S L) (hL' : IsLocalizationAt S L') :
    ∃ k : X ⟶ Y, SSet.categoricalEquivalences k :=
  (Localization.exists_areHomotopic_comp_of_isLocalizationAt hL hL'.1).imp fun _ hk ↦
    Localization.categoricalEquivalences_of_isLocalizationAt hL hL' hk

/-- A Cartesian equivalence between the marked nerves of `C` and `D` induces a categorical
equivalence between the localizations at the weak equivalences. -/
theorem exists_categoricalEquivalences_of_isLocalizationAt {g : relativeNerve C ⟶ relativeNerve D}
    (hg : absoluteCartesianEquivalences g) {X Y : SSet.{max u z}} [X.Quasicategory]
    [Y.Quasicategory] {L : nerve C ⟶ X} {L' : nerve D ⟶ Y}
    (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L)
    (hL' : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := D) (n := 1) e.edge)) L') :
    ∃ k : X ⟶ Y, SSet.categoricalEquivalences k := by
  obtain ⟨Z, p, hp, i, hi⟩ :=
    exists_markedAnodyne_to_natural (overPointFunctor.obj (relativeNerve D))
  have hi' := isCartesianEquivalence_of_markedAnodyne i hi
  obtain ⟨hZ, h₁⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp) i hi'
  obtain ⟨-, h₂⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp)
    (overPointFunctor.map g ≫ i) ((cartesianEquivalences _).comp_mem _ _ hg hi')
  obtain ⟨k, hk⟩ := exists_categoricalEquivalences hL h₂
  obtain ⟨l, hl⟩ := exists_categoricalEquivalences h₁ hL'
  exact ⟨k ≫ l, SSet.categoricalEquivalences.comp_mem _ _ hk hl⟩

/-- An equivalence of categories that preserves and reflects weak equivalences induces a Cartesian
equivalence of marked nerves. -/
theorem absoluteCartesianEquivalences_relativeNerveMap_of_isEquivalence
    [(weakEquivalences C).IsStableUnderComposition] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (hD : isomorphisms D ≤ weakEquivalences D) (F : C ⥤ D) [F.IsEquivalence]
    (hF : ∀ ⦃x y : C⦄ (f : x ⟶ y), WeakEquivalence (F.map f) ↔ WeakEquivalence f) :
    absoluteCartesianEquivalences (relativeNerveMap F fun _ _ f ↦ (hF f).2) := by
  have hD' {x y : D} (f : x ⟶ y) [IsIso f] : WeakEquivalence f :=
    (weakEquivalence_iff f).2 (hD f ‹_›)
  have hC {x y : C} (f : x ⟶ y) [IsIso f] : WeakEquivalence f := (hF f).1 (hD' _)
  refine absoluteCartesianEquivalences_relativeNerveMap_of_inverse F F.inv _ (fun x y f hf ↦ ?_)
    (𝟭 C) (𝟭 D) (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h) (𝟙 _) F.asEquivalence.unit
    F.asEquivalence.counit (𝟙 _) (fun _ ↦ hC _) (fun _ ↦ hC _) (fun _ ↦ hD' _) fun _ ↦ hD' _
  have := hD' (F.asEquivalence.counit.app x)
  have := hD' (F.asEquivalence.counit.app y)
  exact (hF _).1 (weakEquivalence_of_postcomp_of_fac (F.asEquivalence.counit.naturality f)
    (hfg := inferInstanceAs (WeakEquivalence (F.asEquivalence.counit.app x ≫ f))))

end HigherAlgebra.ModelCategory
