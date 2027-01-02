module

public import HigherAlgebra.ModelCategory.RelativeNerveComparison
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.MarkedReplacement
import HigherAlgebra.ModelCategory.StrictDiagrams
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Localizations of categories of diagrams

Let `F : J × B ⥤ C` be a functor, regarded as a family of diagrams of shape `J` in `C` with
parameters in `B`. A functor `L : nerve C ⟶ D` gives the curried functor
`curriedNerve F L : nerve B ⟶ Fun(nerve J, D)`.

Let `B` and `C` have weak equivalences. We say that `F` is a diagram localization if, for each
localization `L` of `C`, the functor `curriedNerve F L` is the localization of `B`. This can be
tested on one localization `L`, and it can be transported along functors into `B` and out of `C`
that induce Cartesian equivalences of marked nerves.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.MarkedSSet
open HigherAlgebra.Localization
open HigherToposTheory.PresheafToposCotensors (categoricalEquivalences_ihom_map)
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe z u

namespace HigherAlgebra.ModelCategory

noncomputable section

variable {J J' B B' C C' : Type u} [Category.{z} J] [Category.{z} J'] [Category.{z} B]
  [Category.{z} B'] [Category.{z} C] [Category.{z} C']

/-- The functor from the nerve of `B` to the diagrams of shape `nerve J` in `D` that is given by a
functor `F : J × B ⥤ C` and a functor `L` from the nerve of `C` to `D`. -/
@[expose] def curriedNerve (F : J × B ⥤ C) {D : SSet.{max u z}} (L : nerve C ⟶ D) :
    nerve B ⟶ (ihom (nerve J)).obj D :=
  curry ({ app _ := ↾fun x ↦ Functor.prod' x.1 x.2 ⋙ F } ≫ L)

/-- On a pair of simplices, the uncurried functor is given by `F` and `L`. -/
theorem uncurry_curriedNerve_app (F : J × B ⥤ C) {D : SSet.{max u z}} (L : nerve C ⟶ D)
    (n : SimplexCategoryᵒᵖ) (x : (nerve J ⊗ nerve B).obj n) :
    (uncurry (curriedNerve F L)).app n x = L.app n (Functor.prod' x.1 x.2 ⋙ F) := by
  rw [curriedNerve, uncurry_curry]
  rfl

/-- For small categories, the curried functor is given by the comparison of the nerve of a product
with the product of the nerves. -/
theorem curriedNerve_eq_curry_nerveProdComparison {J B C : Type u} [SmallCategory J]
    [SmallCategory B] [SmallCategory C] (F : J × B ⥤ C) {D : SSet.{u}} (L : nerve C ⟶ D) :
    curriedNerve F L = curry (nerveProdComparison J B ≫ nerveMap F ≫ L) := by
  refine congrArg curry (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact (congrArg (fun t ↦ L.app n ((nerveMap F).app n t)) (nerveProdComparison_app J B n x)).symm

/-- The curried functor is natural in the target of `L`. -/
theorem curriedNerve_comp_ihom_map (F : J × B ⥤ C) {D D' : SSet.{max u z}} (L : nerve C ⟶ D)
    (k : D ⟶ D') : curriedNerve F L ≫ (ihom (nerve J)).map k = curriedNerve F (L ≫ k) := by
  rw [curriedNerve, ← curry_natural_right]
  rfl

/-- The curried functor is natural in the parameter category. -/
theorem nerveMap_comp_curriedNerve (K : B ⥤ B') (F : J × B' ⥤ C) {D : SSet.{max u z}}
    (L : nerve C ⟶ D) :
    nerveMap K ≫ curriedNerve F L = curriedNerve ((𝟭 J).prod K ⋙ F) L := by
  rw [curriedNerve, ← curry_natural_left]
  exact congrArg curry (SSet.hom_ext fun _ ↦ rfl)

/-- The curried functor is natural in the shape of the diagrams. -/
theorem curriedNerve_comp_pre (K : J' ⥤ J) (F : J × B ⥤ C) {D : SSet.{max u z}}
    (L : nerve C ⟶ D) :
    curriedNerve F L ≫ (pre (nerveMap K)).app D = curriedNerve (K.prod (𝟭 B) ⋙ F) L := by
  apply uncurry_injective
  rw [uncurry_pre_app, curriedNerve, uncurry_curry, curriedNerve, uncurry_curry]
  exact SSet.hom_ext fun _ ↦ rfl

/-- Homotopic functors `L` give homotopic curried functors. -/
theorem areHomotopic_curriedNerve (F : J × B ⥤ C) {D : SSet.{max u z}} [D.Quasicategory]
    {L L' : nerve C ⟶ D} (h : AreHomotopic L L') :
    AreHomotopic (curriedNerve F L) (curriedNerve F L') :=
  (areHomotopic_curry_iff _ _).2 (h.comp_left _)

variable [CategoryWithWeakEquivalences B] [CategoryWithWeakEquivalences B']
  [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences C']

/-- If each functor `F (j, -)` preserves weak equivalences, then the curried functor inverts the
weak equivalences. -/
theorem invertsMorphisms_curriedNerve (F : J × B ⥤ C)
    (hF : ∀ (j : J) ⦃x y : B⦄ (f : x ⟶ y), WeakEquivalence f →
      WeakEquivalence (F.map (X := (j, x)) (Y := (j, y)) (𝟙 j, f)))
    {D : SSet.{max u z}} [D.Quasicategory] {L : nerve C ⟶ D} (hL : InvertsMorphisms
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L) :
    InvertsMorphisms (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := B) (n := 1) e.edge)) (curriedNerve F L) := by
  have : ((ihom (nerve J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro x y e he
  rw [← isEquivalenceEdge_yonedaEquiv_symm_comp_iff, isEquivalenceEdge_iff_pointwise]
  intro j
  let a : (nerve J) _⦋1⦌ := (nerve J).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j
  let s : (nerve C) _⦋1⦌ := (Functor.prod' (show ComposableArrows J 1 from a)
    (show ComposableArrows B 1 from e.edge)) ⋙ F
  have h : lift (SSet.const j) (𝟙 (Δ[1] : SSet.{max u z})) ≫
      uncurry (SSet.yonedaEquiv.symm e.edge ≫ curriedNerve F L) = SSet.yonedaEquiv.symm s ≫ L := by
    rw [uncurry_natural_left, curriedNerve, uncurry_curry,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (SSet.yonedaEquiv.injective ?_))
    rw [Equiv.apply_symm_apply]
    refine congrArg (fun t ↦ (Functor.prod' (show ComposableArrows J 1 from a)
      (show ComposableArrows B 1 from t)) ⋙ F) ?_
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
  rw [h]
  refine (isEquivalenceEdge_yonedaEquiv_symm_comp_iff (SSet.Edge.mk' s) L).2 (hL _ ?_)
  let j' : J := (show ComposableArrows J 0 from j).obj 0
  have hs : ComposableArrows.hom (C := C) (n := 1) s =
      F.map (X := (j', ComposableArrows.left (C := B) (n := 1) e.edge))
        (Y := (j', ComposableArrows.right (C := B) (n := 1) e.edge))
        (𝟙 j', ComposableArrows.hom (C := B) (n := 1) e.edge) := by
    refine congrArg (F.map (X := (j', _)) (Y := (j', _))) (Prod.ext ?_ rfl)
    exact (show ComposableArrows J 0 from j).map_id _
  change WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) s)
  rw [hs]
  exact hF j' _ he

/-- A functor `F : J × B ⥤ C` is a diagram localization if, for each localization `L` of `C` at the
weak equivalences, the functor from the nerve of `B` to the diagrams of shape `nerve J` that is
given by `F` and `L` is the localization of `B` at the weak equivalences. -/
@[expose] def IsDiagramLocalization (F : J × B ⥤ C) : Prop :=
  ∀ (D : SSet.{max u z}) [D.Quasicategory] (L : nerve C ⟶ D), IsLocalizationAt
    (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L →
      IsLocalizationAt
        (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := B) (n := 1) e.edge))
        (curriedNerve F L)

/-- Diagram localizations can be tested on one localization. -/
theorem isDiagramLocalization_of_isLocalizationAt {F : J × B ⥤ C} {D : SSet.{max u z}}
    [D.Quasicategory] {L : nerve C ⟶ D} (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L)
    (h : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := B) (n := 1) e.edge)) (curriedNerve F L)) :
    IsDiagramLocalization F := by
  intro D' _ L' hL'
  have : ((ihom (nerve J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom (nerve J)).obj D').Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hL hL'.1
  have hk' := categoricalEquivalences_of_isLocalizationAt hL hL' hk
  have h₁ := isLocalizationAt_comp_of_categoricalEquivalences h
    (categoricalEquivalences_ihom_map (K := nerve J) hk')
  rw [curriedNerve_comp_ihom_map] at h₁
  exact isLocalizationAt_of_areHomotopic h₁ (areHomotopic_curriedNerve F hk)

/-- The shape of a diagram localization can be changed along an equivalence. -/
theorem IsDiagramLocalization.prod_id_comp {F : J × B ⥤ C} (H : IsDiagramLocalization F)
    (K : J' ⥤ J) (hK : SSet.categoricalEquivalences (nerveMap K)) :
    IsDiagramLocalization (K.prod (𝟭 B) ⋙ F) := by
  intro D _ L hL
  have (X : SSet.{max u z}) : ((ihom X).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  rw [← curriedNerve_comp_pre]
  exact isLocalizationAt_comp_of_categoricalEquivalences (H D L hL)
    ((SSet.categoricalEquivalences_iff_pre (nerveMap K)).1 hK D)

/-- A diagram localization can be composed with a functor that induces a Cartesian equivalence of
marked nerves. -/
theorem isDiagramLocalization_comp_iff [(weakEquivalences C).ContainsIdentities]
    [(weakEquivalences C').ContainsIdentities] (F : J × B ⥤ C) (G : C ⥤ C')
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (h : absoluteCartesianEquivalences (relativeNerveMap G hG)) :
    IsDiagramLocalization (F ⋙ G) ↔ IsDiagramLocalization F := by
  refine ⟨fun H ↦ ?_, fun H D _ L hL ↦
    H D (nerveMap G ≫ L) (isLocalizationAt_nerveMap_comp G hG h hL)⟩
  obtain ⟨D, _, L, hL⟩ := exists_isLocalizationAt (nerve C') fun _ _ e ↦
    WeakEquivalence (ComposableArrows.hom (C := C') (n := 1) e.edge)
  exact isDiagramLocalization_of_isLocalizationAt (isLocalizationAt_nerveMap_comp G hG h hL)
    (H D L hL)

/-- A diagram localization can be restricted along a functor that induces a Cartesian equivalence of
marked nerves, and the restriction detects diagram localizations. -/
theorem isDiagramLocalization_prod_comp_iff [(weakEquivalences B).ContainsIdentities]
    [(weakEquivalences B').ContainsIdentities] (K : B ⥤ B') (F : J × B' ⥤ C)
    (hF : ∀ (j : J) ⦃x y : B'⦄ (f : x ⟶ y), WeakEquivalence f →
      WeakEquivalence (F.map (X := (j, x)) (Y := (j, y)) (𝟙 j, f)))
    (hK : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (K.map f))
    (h : absoluteCartesianEquivalences (relativeNerveMap K hK)) :
    IsDiagramLocalization ((𝟭 J).prod K ⋙ F) ↔ IsDiagramLocalization F := by
  refine ⟨fun H D _ L hL ↦ ?_, fun H D _ L hL ↦ ?_⟩ <;>
    have : ((ihom (nerve J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  · obtain ⟨E, _, Q, hQ⟩ := exists_isLocalizationAt (nerve B') fun _ _ e ↦
      WeakEquivalence (ComposableArrows.hom (C := B') (n := 1) e.edge)
    obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hQ
      (invertsMorphisms_curriedNerve F hF hL.1)
    have hk' : AreHomotopic ((nerveMap K ≫ Q) ≫ k) (curriedNerve ((𝟭 J).prod K ⋙ F) L) := by
      rw [← nerveMap_comp_curriedNerve, Category.assoc]
      exact hk.comp_left _
    exact isLocalizationAt_of_areHomotopic (isLocalizationAt_comp_of_categoricalEquivalences hQ
      (categoricalEquivalences_of_isLocalizationAt (isLocalizationAt_nerveMap_comp K hK h hQ)
        (H D L hL) hk')) hk
  · rw [← nerveMap_comp_curriedNerve]
    exact isLocalizationAt_nerveMap_comp K hK h (H D L hL)

end

end HigherAlgebra.ModelCategory
