module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.SlicePresentability
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
-- The comparison with the small copy of a model category is private there.
import all HigherAlgebra.ModelCategory.UnderlyingPresentable

/-!
# Localizations of the nerve of the cofibrant objects

The underlying ∞-category of a model category `C` is the localization of the nerve of the category
of cofibrant objects at the weak equivalences. If every object of `C` is cofibrant, then a
localization of the nerve of `C` gives one of the nerve of the cofibrant objects. If `C` is
combinatorial, then every universe lift of its underlying ∞-category is presentable.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory
open scoped Simplicial

universe w v u t

namespace HigherAlgebra.ModelCategory

/-- Suppose that every object of a model category `C` is cofibrant. A localization of the nerve of
`C` at the weak equivalences restricts to one of the nerve of the cofibrant objects. -/
theorem isLocalizationAt_cofibrantObject_of_forall_isCofibrant {C : Type u} [Category.{v} C]
    [ModelCategory C] (hC : ∀ X : C, IsCofibrant X) {D : SSet.{max u v}} [D.Quasicategory]
    {L : nerve C ⟶ D}
    (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L) :
    IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject C) (n := 1) e.edge))
      (nerveMap CofibrantObject.ι ≫ L) := by
  let P : C ⥤ CofibrantObject C := (cofibrantObjects C).lift (𝟭 C) hC
  have : IsIso (nerveMap (CofibrantObject.ι (C := C))) :=
    ⟨nerveMap P, rfl, rfl⟩
  have hW {x y : nerve (CofibrantObject C) _⦋0⦌} (e : SSet.Edge x y) :
      WeakEquivalence (ComposableArrows.hom (C := CofibrantObject C) (n := 1) e.edge) ↔
        WeakEquivalence (ComposableArrows.hom (C := C) (n := 1)
          (e.map (nerveMap CofibrantObject.ι)).edge) :=
    weakEquivalence_iff_of_objectProperty C _
  refine Localization.isLocalizationAt_comp (Localization.isLocalizationAt_of_isIso _) hL
    (fun _ _ _ h ↦ h.elim) (fun _ _ e he ↦ (hW e).1 he) fun x y e he ↦
      ⟨_, _, e.map (nerveMap P), ?_, rfl⟩
  exact (hW _).2 he

/-- Let `C` be a combinatorial model category. Every universe lift of the localization of the nerve
of the category of cofibrant objects of `C` at the weak equivalences is presentable. -/
theorem isPresentableQuasicategory_ulift_of_isLocalizationAt {C : Type u} [Category.{v} C]
    [ModelCategory C] (hC : IsCombinatorialModelCategory.{w} C) {D : SSet.{max u v}}
    [D.Quasicategory] {L : nerve (CofibrantObject C) ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject C) (n := 1) e.edge)) L) :
    IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{t, max u v}).obj D) := by
  have := hC.isLocallyPresentable
  obtain ⟨_, hW, hF, hC'⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : C ≌ AsSmall.{t} _).symm inferInstance hC
  obtain ⟨Z, _, L', hL'⟩ := Localization.exists_isLocalizationAt
    (nerve (CofibrantObject (AsSmall.{t} C))) fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (AsSmall.{t} C)) (n := 1) e.edge)
  obtain ⟨l, hl⟩ := exists_categoricalEquivalences_cofibrantObject hW hF hL hL'
  have : ((SSet.uliftFunctor.{t, max u v}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences hl).2
    (isPresentableQuasicategory_of_isLocalizationAt hC' hL')

end HigherAlgebra.ModelCategory
