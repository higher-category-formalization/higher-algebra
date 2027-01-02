module

public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.RelativeUndercategorySections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Mapping spaces between restricted lifts

Let `q : C ⟶ O` be a map of simplicial sets and let `h k : X ⟶ C` be two maps with the same
composite to `O`. For `y : Y ⟶ X` we study the space of maps from `y ≫ h` to `y ≫ k` in the
simplicial set of lifts of `Y ⟶ O`. It is the space `rightMappingSpace` between the points
`sectionSpacePoint` which belong to these lifts. This space depends contravariantly on `Y` over `X`.
We describe its simplices. If `q` is a categorical fibration to an ∞-category, then restriction
along a monomorphism is a Kan fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open HomotopicalAlgebra
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {C O X Y Y' Y'' : SSet.{u}} {q : C ⟶ O} {h k : X ⟶ C} (w : h ≫ q = k ≫ q)

/-- The space of maps from `y ≫ h` to `y ≫ k` in the simplicial set of lifts of
`y ≫ h ≫ q` along `q`. -/
@[expose] def liftHom (y : Y ⟶ X) : SSet.{u} :=
  rightMappingSpace (sectionSpacePoint q (y ≫ h ≫ q) (y ≫ h) (Category.assoc _ _ _))
    (sectionSpacePoint q (y ≫ h ≫ q) (y ≫ k) (by rw [Category.assoc, w]))

/-- Restriction takes the point of a lift to the point of the restricted lift. -/
theorem sectionSpaceRestrictTo_sectionSpacePoint {g : Y ⟶ O} {g' : Y' ⟶ O} (a : Y' ⟶ Y)
    (ha : a ≫ g = g') {x : Y ⟶ C} (hx : x ≫ q = g) {x' : Y' ⟶ C} (hx' : x' ≫ q = g')
    (hxx : a ≫ x = x') :
    (sectionSpaceRestrictTo q a ha).app (op ⦋0⦌) (sectionSpacePoint q g x hx) =
      sectionSpacePoint q g' x' hx' := by
  have e : (SSet.const (sectionSpacePoint q g x hx) : Δ[0] ⟶ _) ≫ sectionSpaceRestrictTo q a ha =
      SSet.const (sectionSpacePoint q g' x' hx') := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_const_sectionSpacePoint,
      sectionSpaceHomEquiv_const_sectionSpacePoint, ← hxx,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rw [SSet.const_comp] at e
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e

/-- Restriction of `liftHom` along a map over `X`. -/
@[expose] def liftHomMap (a : Y' ⟶ Y) {y : Y ⟶ X} {y' : Y' ⟶ X} (ha : a ≫ y = y') :
    liftHom w y ⟶ liftHom w y' :=
  rightMappingSpaceMapOfEq (sectionSpaceRestrictTo q a (by rw [← ha, Category.assoc]))
    (sectionSpaceRestrictTo_sectionSpacePoint _ _ _ _ (by rw [← ha, Category.assoc]))
    (sectionSpaceRestrictTo_sectionSpacePoint _ _ _ _ (by rw [← ha, Category.assoc]))

/-- A family of maps from `y ≫ h` to `y ≫ k` with parameters in `T` is a map from the product of
`Y` with the cone on `T` whose ends are `y ≫ h` and `y ≫ k`. -/
@[expose] def IsLiftFamily (y : Y ⟶ X) (T : SSet.{u})
    (f : Y ⊗ simplicialJoin T (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  f ≫ q = fst _ _ ≫ y ≫ h ≫ q ∧ Y ◁ simplicialJoinInl T Δ[0] ≫ f = fst _ _ ≫ y ≫ h ∧
    Y ◁ simplicialJoinInr T Δ[0] ≫ f = fst _ _ ≫ y ≫ k

/-- Maps into `liftHom` are families. -/
def liftHomEquiv (y : Y ⟶ X) (T : SSet.{u}) :
    (T ⟶ liftHom w y) ≃
      {f : Y ⊗ simplicialJoin T (Δ[0] : SSet.{u}) ⟶ C //
        IsLiftFamily (q := q) (h := h) (k := k) y T f} :=
  (rightMappingSpaceHomEquiv T _ _).trans
    { toFun a := ⟨(sectionSpaceHomEquiv q _ _ a.val).val, (sectionSpaceHomEquiv q _ _ a.val).2, by
          rw [← sectionSpaceHomEquiv_comp_parameter, a.2.1,
            sectionSpaceHomEquiv_const_sectionSpacePoint], by
          rw [← sectionSpaceHomEquiv_comp_parameter, a.2.2,
            sectionSpaceHomEquiv_const_sectionSpacePoint]⟩
      invFun f := ⟨(sectionSpaceHomEquiv q _ _).symm ⟨f.1, f.2.1⟩, by
          apply sectionSpace_hom_ext
          rw [sectionSpaceHomEquiv_comp_parameter,
            Equiv.apply_symm_apply, sectionSpaceHomEquiv_const_sectionSpacePoint]
          exact f.2.2.1, by
          apply sectionSpace_hom_ext
          rw [sectionSpaceHomEquiv_comp_parameter,
            Equiv.apply_symm_apply, sectionSpaceHomEquiv_const_sectionSpacePoint]
          exact f.2.2.2⟩
      left_inv a := Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv f := Subtype.ext (by simp only [Equiv.apply_symm_apply]) }

private theorem liftHomEquiv_val (y : Y ⟶ X) {T : SSet.{u}} (g : T ⟶ liftHom w y) :
    (liftHomEquiv w y T g).val =
      (sectionSpaceHomEquiv q _ _ (rightMappingSpaceHomEquiv T _ _ g).val).val := by
  rfl

/-- The family of maps which belongs to a map to `liftHom` is natural in the parameters. -/
theorem liftHomEquiv_comp (y : Y ⟶ X) {T U : SSet.{u}} (t : U ⟶ T) (g : T ⟶ liftHom w y) :
    (liftHomEquiv w y U (t ≫ g)).val =
      Y ◁ simplicialJoinBifunctor.map (t ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (liftHomEquiv w y T g).val := by
  rw [liftHomEquiv_val, liftHomEquiv_val, ← sectionSpaceHomEquiv_comp_parameter]
  exact congrArg (fun b ↦ (sectionSpaceHomEquiv q (y ≫ h ≫ q) _ b).val)
    (rightMappingSpaceHomEquiv_naturality _ _ t g)

/-- The family of maps which belongs to a restriction is the restricted family. -/
theorem liftHomEquiv_map (a : Y' ⟶ Y) {y : Y ⟶ X} {y' : Y' ⟶ X} (ha : a ≫ y = y') {T : SSet.{u}}
    (g : T ⟶ liftHom w y) :
    (liftHomEquiv w y' T (g ≫ liftHomMap w a ha)).val = a ▷ _ ≫ (liftHomEquiv w y T g).val := by
  rw [liftHomEquiv_val, liftHomEquiv_val]
  exact (congrArg (fun b ↦ (sectionSpaceHomEquiv q (y' ≫ h ≫ q) _ b).val)
    (rightMappingSpaceMapOfEq_homEquiv _ _ _ g)).trans (sectionSpaceHomEquiv_restrictTo _ _ _ _)

/-- Maps to `liftHom` are equal if they give the same family of maps. -/
theorem liftHom_hom_ext {y : Y ⟶ X} {T : SSet.{u}} {f g : T ⟶ liftHom w y}
    (e : (liftHomEquiv w y T f).val = (liftHomEquiv w y T g).val) : f = g :=
  (liftHomEquiv w y T).injective (Subtype.ext e)

/-- Restriction along a composite is the composite of the restrictions. -/
theorem liftHomMap_comp (a : Y' ⟶ Y) (b : Y'' ⟶ Y') {y : Y ⟶ X} {y' : Y' ⟶ X} {y'' : Y'' ⟶ X}
    (ha : a ≫ y = y') (hb : b ≫ y' = y'') :
    liftHomMap w a ha ≫ liftHomMap w b hb =
      liftHomMap w (b ≫ a) (by rw [Category.assoc, ha, hb]) := by
  apply liftHom_hom_ext
  rw [liftHomEquiv_map, ← Category.comp_id (liftHomMap w (b ≫ a) _),
    ← Category.id_comp (liftHomMap w (b ≫ a) _ ≫ _), Category.comp_id, liftHomEquiv_map,
    ← Category.id_comp (liftHomMap w a ha), liftHomEquiv_map, comp_whiskerRight, Category.assoc]

/-- Restrictions along equal maps are equal. -/
theorem liftHomMap_congr {a a' : Y' ⟶ Y} (e : a = a') {y : Y ⟶ X} {y' : Y' ⟶ X}
    (ha : a ≫ y = y') : liftHomMap w a ha = liftHomMap w a' (e ▸ ha) := by
  subst e
  rfl

/-- Restriction along the identity is the identity. -/
theorem liftHomMap_id (y : Y ⟶ X) : liftHomMap w (𝟙 Y) (Category.id_comp y) = 𝟙 _ := by
  apply liftHom_hom_ext
  rw [← Category.id_comp (liftHomMap w (𝟙 Y) _), liftHomEquiv_map, id_whiskerRight,
    Category.id_comp]

/-- Isomorphisms over `X` give isomorphisms of `liftHom`. -/
theorem isIso_liftHomMap (a : Y' ⟶ Y) [IsIso a] {y : Y ⟶ X} {y' : Y' ⟶ X} (ha : a ≫ y = y') :
    IsIso (liftHomMap w a ha) :=
  ⟨liftHomMap w (inv a) (by rw [← ha, IsIso.inv_hom_id_assoc]), by
    rw [liftHomMap_comp, liftHomMap_congr w (IsIso.inv_hom_id a), liftHomMap_id], by
    rw [liftHomMap_comp, liftHomMap_congr w (IsIso.hom_inv_id a), liftHomMap_id]⟩

/-- Restriction to a simplicial set mapping to a retract is a retract of the restriction from the
larger simplicial set. -/
theorem trivialKanFibrations_liftHomMap_of_retract {y : Y ⟶ X} {y' : Y' ⟶ X} (s : Y ⟶ Y')
    (r : Y' ⟶ Y) (hsr : s ≫ r = 𝟙 Y) (hr : r ≫ y = y') (a : Y'' ⟶ Y) (a' : Y'' ⟶ Y')
    (ha : a ≫ s = a') {y'' : Y'' ⟶ X} (hy : a ≫ y = y'') (hy' : a' ≫ y' = y'')
    (h₁ : trivialKanFibrations (liftHomMap w a' hy')) :
    trivialKanFibrations (liftHomMap w a hy) := by
  have hs : s ≫ y' = y := by rw [← hr, reassoc_of% hsr]
  refine trivialKanFibrations.of_retract (f := liftHomMap w a hy) (g := liftHomMap w a' hy')
    { i := Arrow.homMk (liftHomMap w r hr) (𝟙 _) ?_
      r := Arrow.homMk (liftHomMap w s hs) (𝟙 _) ?_
      retract := ?_ } h₁
  · change liftHomMap w r hr ≫ liftHomMap w a' hy' = _ ≫ 𝟙 _
    rw [liftHomMap_comp, Category.comp_id]
    exact liftHomMap_congr w (by rw [← ha, Category.assoc, hsr, Category.comp_id]) _
  · change liftHomMap w s hs ≫ liftHomMap w a hy = _ ≫ 𝟙 _
    rw [liftHomMap_comp, Category.comp_id]
    exact liftHomMap_congr w ha _
  · apply Arrow.hom_ext
    · change liftHomMap w r hr ≫ liftHomMap w s hs = 𝟙 _
      rw [liftHomMap_comp, liftHomMap_congr w hsr, liftHomMap_id]
    · exact Category.comp_id _

private theorem fibration_rightMappingSpaceMapOfEq {S T : SSet.{u}} [T.Quasicategory]
    (f : S ⟶ T) [InnerFibration f] {x y : S _⦋0⦌} {x' y' : T _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    Fibration (rightMappingSpaceMapOfEq f hx hy) := by
  subst hx hy
  rw [rightMappingSpaceMapOfEq_rfl]
  exact fibration_rightMappingSpaceMap f x y

/-- Restriction along a monomorphism is a Kan fibration on spaces of maps of lifts. -/
theorem fibration_liftHomMap [O.Quasicategory] (hq : categoricalFibrations q) (a : Y' ⟶ Y) [Mono a]
    {y : Y ⟶ X} {y' : Y' ⟶ X} (ha : a ≫ y = y') : Fibration (liftHomMap w a ha) := by
  have hr := categoricalFibrations_sectionSpaceRestrictTo hq a
    (show a ≫ y ≫ h ≫ q = y' ≫ h ≫ q by rw [← ha, Category.assoc])
  have : InnerFibration q :=
    ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1 hq).1
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (y ≫ h ≫ q)
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (y' ≫ h ≫ q)
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hr).1
  exact fibration_rightMappingSpaceMapOfEq _ _ _

/-- If restriction along `b` and along `b ≫ a` are trivial Kan fibrations, so is restriction
along the monomorphism `a`. -/
theorem trivialKanFibrations_liftHomMap_of_comp [O.Quasicategory]
    (hq : categoricalFibrations q) (a : Y' ⟶ Y) [Mono a] (b : Y'' ⟶ Y') {y : Y ⟶ X}
    {y' : Y' ⟶ X} {y'' : Y'' ⟶ X} (ha : a ≫ y = y') (hb : b ≫ y' = y'')
    (h₁ : trivialKanFibrations (liftHomMap w b hb))
    (h₂ : trivialKanFibrations (liftHomMap w (b ≫ a) (y := y) (y' := y'')
      (by rw [Category.assoc, ha, hb]))) :
    trivialKanFibrations (liftHomMap w a ha) := by
  have := fibration_liftHomMap w hq a ha
  refine trivialKanFibrations_of_isLeftFibration_of_comp_right (fun n i _ ↦ ?_) h₁
    (by rwa [liftHomMap_comp])
  infer_instance

end

end HigherAlgebra.Quasicategory
