module

public import HigherAlgebra.Limits.NerveColimits
public import HigherAlgebra.ModelCategory.StrictDiagramLocalization.CurriedNerve
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter5.HomotopyReflection
-- The localization of the nerve of the small copy of a category is private there.
import all HigherAlgebra.ModelCategory.UnderlyingPresentable

/-!
# Diagram localizations in a larger universe

A functor `F : J × B ⥤ C` is a diagram localization if and only if the corresponding functor between
the small copies of these categories in a larger universe is a diagram localization.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open HigherToposTheory
open HigherAlgebra.Localization
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ v z u

namespace HigherAlgebra.ModelCategory

noncomputable section

variable {J B C : Type u} [Category.{z} J] [Category.{z} B] [Category.{z} C]

/-- The functor between small copies that is given by a functor `F : J × B ⥤ C`. -/
@[expose] def smallCopyDiagram {J : Type u₁} [Category.{v₁} J] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (F : J × B ⥤ C) :
    AsSmall.{w₁} J × AsSmall.{w₂} B ⥤ AsSmall.{w₃} C :=
  AsSmall.down.prod AsSmall.down ⋙ F ⋙ AsSmall.up

/-- The curried functor of the small copies is the lift of the curried functor, up to the comparison
of the diagrams in a lift with the lift of the diagrams. -/
private theorem curriedNerve_smallCopyDiagram (F : J × B ⥤ C) {D : SSet.{max u z}}
    (L : nerve C ⟶ D) :
    curriedNerve (smallCopyDiagram.{v, v, v} F)
        ((nerveAsSmallIso.{u, z, v} C).inv ≫ (SSet.uliftFunctor.{v, max u z}).map L) =
      (nerveAsSmallIso.{u, z, v} B).inv ≫ (SSet.uliftFunctor.{v, max u z}).map (curriedNerve F L) ≫
        simplicialULiftExpComparison.{max u z, v} (nerve J) D ≫
          (pre (nerveAsSmallIso.{u, z, v} J).inv).app _ := by
  apply uncurry_injective
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have h : uncurry ((SSet.uliftFunctor.{v, max u z}).map (curriedNerve F L) ≫
      simplicialULiftExpComparison.{max u z, v} (nerve J) D) =
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, max u z} (nerve J) (nerve B) ≫
          (SSet.uliftFunctor.{v, max u z}).map (uncurry (curriedNerve F L)) := by
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]
  rw [uncurry_curriedNerve_app, uncurry_natural_left,
    ← Category.assoc ((SSet.uliftFunctor.{v, max u z}).map _), uncurry_pre_app, h]
  let a := ULift.up.{v} (((AsSmall.down (C := J)).mapComposableArrows n.unop.len).obj x.1)
  let b := ULift.up.{v} (((AsSmall.down (C := B)).mapComposableArrows n.unop.len).obj x.2)
  refine Eq.trans ?_ (congrArg (((SSet.uliftFunctor.{v, max u z}).map
    (uncurry (curriedNerve F L))).app n)
      (uliftFunctor_μ_app (X := nerve J) (Y := nerve B) n a b)).symm
  exact (congrArg ULift.up (uncurry_curriedNerve_app F L n (a.down, b.down))).symm

/-- The weak equivalences of the small copy of a category. -/
@[expose, reducible] def smallCopyWeakEquivalences (C : Type u) [Category.{z} C]
    [CategoryWithWeakEquivalences C] : CategoryWithWeakEquivalences (AsSmall.{v} C) :=
  ⟨(weakEquivalences C).inverseImage AsSmall.down⟩

attribute [local instance] smallCopyWeakEquivalences

variable [CategoryWithWeakEquivalences B] [CategoryWithWeakEquivalences C]

/-- Weak equivalences in the small copy are the weak equivalences of the category. -/
theorem weakEquivalence_smallCopy_iff {x y : AsSmall.{v} C} (f : x ⟶ y) :
    WeakEquivalence f ↔ WeakEquivalence (AsSmall.down.map f) :=
  (weakEquivalence_iff _).trans (weakEquivalence_iff (AsSmall.down.map f)).symm

/-- Identities of the small copy are weak equivalences. -/
theorem containsIdentities_smallCopyWeakEquivalences [(weakEquivalences C).ContainsIdentities] :
    (weakEquivalences (AsSmall.{v} C)).ContainsIdentities :=
  inferInstanceAs ((weakEquivalences C).inverseImage _).ContainsIdentities

/-- Weak equivalences in the small copy are stable under composition. -/
theorem isStableUnderComposition_smallCopyWeakEquivalences
    [(weakEquivalences C).IsStableUnderComposition] :
    (weakEquivalences (AsSmall.{v} C)).IsStableUnderComposition :=
  inferInstanceAs ((weakEquivalences C).inverseImage _).IsStableUnderComposition

omit [CategoryWithWeakEquivalences B] in
/-- A localization of the small copy of a category gives one of the category. -/
theorem isLocalizationAt_nerveAsSmallIso_hom_comp {D : SSet.{max u z}} [D.Quasicategory]
    {L : nerve (AsSmall.{0} C) ⟶ D} (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := AsSmall.{0} C) (n := 1) e.edge)) L) :
    IsLocalizationAt (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge))
      ((Limits.nerveAsSmallIso C).hom ≫ L) := by
  let i := (Limits.nerveAsSmallIso C).inv
  let W : Set ((Δ[1] : SSet.{max u z}) ⟶ nerve C) :=
    {e | WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) (SSet.yonedaEquiv e))}
  have h := isLocalizationAt_of_isIso_comp (W := W) (i := i)
    (g := (Limits.nerveAsSmallIso C).hom ≫ L) ?_
  · refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_)) h
    change WeakEquivalence (ComposableArrows.hom (C := C) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = _
    rw [Equiv.apply_symm_apply]
  · refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_)) hL
    change _ = WeakEquivalence (ComposableArrows.hom (C := C) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ i)))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact propext (weakEquivalence_smallCopy_iff _)

/-- The comparison of the diagrams in a lift with the lift of the diagrams is an equivalence. -/
private theorem categoricalEquivalences_comparison (D : SSet.{max u z}) [D.Quasicategory] :
    SSet.categoricalEquivalences (simplicialULiftExpComparison.{max u z, v} (nerve J) D ≫
      (pre (nerveAsSmallIso.{u, z, v} J).inv).app ((SSet.uliftFunctor.{v, max u z}).obj D)) := by
  have := isIso_simplicialULiftExpComparison.{max u z, v} (nerve J) D
  have : ((SSet.uliftFunctor.{v, max u z}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    ((SSet.categoricalEquivalences_iff_pre (nerveAsSmallIso.{u, z, v} J).inv).1
      (SSet.categoricalEquivalences.of_isIso _) _)

variable {F : J × B ⥤ C}

/-- The small copy of a diagram localization is a diagram localization. -/
theorem IsDiagramLocalization.asSmall
    (H : IsDiagramLocalization F) : IsDiagramLocalization (smallCopyDiagram.{v, v, v} F) := by
  obtain ⟨D, _, L, hL⟩ := exists_isLocalizationAt (nerve C) fun _ _ e ↦
    WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)
  have : ((ihom (nerve J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((SSet.uliftFunctor.{v, max u z}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : ((SSet.uliftFunctor.{v, max u z}).obj ((ihom (nerve J)).obj D)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have (K : SSet.{max u z v}) :
      ((ihom K).obj ((SSet.uliftFunctor.{v, max u z}).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine isDiagramLocalization_of_isLocalizationAt (isLocalizationAt_asSmall.{v} hL) ?_
  rw [curriedNerve_smallCopyDiagram, ← Category.assoc]
  exact isLocalizationAt_comp_of_categoricalEquivalences
    (isLocalizationAt_asSmall.{v} (H D L hL)) (categoricalEquivalences_comparison D)

/-- Diagram localizations are detected by the small copies. -/
theorem IsDiagramLocalization.of_asSmall
    (hF : ∀ (j : J) ⦃x y : B⦄ (f : x ⟶ y), WeakEquivalence f →
      WeakEquivalence (F.map (X := (j, x)) (Y := (j, y)) (𝟙 j, f)))
    (H : IsDiagramLocalization (smallCopyDiagram.{v, v, v} F)) : IsDiagramLocalization F := by
  intro D _ L hL
  have : ((ihom (nerve J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨E, _, Q, hQ⟩ := exists_isLocalizationAt (nerve B) fun _ _ e ↦
    WeakEquivalence (ComposableArrows.hom (C := B) (n := 1) e.edge)
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hQ
    (invertsMorphisms_curriedNerve F hF hL.1)
  refine isLocalizationAt_of_areHomotopic (isLocalizationAt_comp_of_categoricalEquivalences hQ
    ((categoricalEquivalences_uliftFunctor_map_iff.{max u z, v} k).1 ?_)) hk
  have : ((SSet.uliftFunctor.{v, max u z}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : ((SSet.uliftFunctor.{v, max u z}).obj E).Quasicategory :=
    (quasicategory_ulift_iff E).2 inferInstance
  have : ((SSet.uliftFunctor.{v, max u z}).obj ((ihom (nerve J)).obj D)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have (K : SSet.{max u z v}) :
      ((ihom K).obj ((SSet.uliftFunctor.{v, max u z}).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let c := simplicialULiftExpComparison.{max u z, v} (nerve J) D ≫
    (pre (nerveAsSmallIso.{u, z, v} J).inv).app ((SSet.uliftFunctor.{v, max u z}).obj D)
  have hk' := ((hk.uliftFunctor_map.{max u z, v}).comp_right c).comp_left
    (nerveAsSmallIso.{u, z, v} B).inv
  rw [← curriedNerve_smallCopyDiagram, Functor.map_comp, Category.assoc, ← Category.assoc] at hk'
  have h := categoricalEquivalences_of_isLocalizationAt (isLocalizationAt_asSmall.{v} hQ)
    (H _ _ (isLocalizationAt_asSmall.{v} hL)) hk'
  exact SSet.categoricalEquivalences.of_postcomp _ c (categoricalEquivalences_comparison D) h

end

end HigherAlgebra.ModelCategory
