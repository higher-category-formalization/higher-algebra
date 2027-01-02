module

public import HigherAlgebra.Quasicategories.LiftMappingSpaces
public import HigherAlgebra.RelativeSlices.ColimitsOver
public import HigherToposTheory.Chapter1.FullSimplicialSubcategoryNerve
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategories.OppositeMappingSpaces
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
-- The comparison of `sectionSpace` with its opposite is public, but its values are not.
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.FiberwiseKanExtensionCriterion
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.LimitClosedSectionCategories

/-!
# Mapping spaces between lifts and Kan extensions

Let `q : C ⟶ O` be a categorical fibration of ∞-categories, let `h k : X ⟶ C` be two maps with
the same composite to `O`, and let `X'` be a full subcategory of `X`. We prove that restriction to
`X'` is a trivial Kan fibration on the space of maps from `h` to `k` over `O` if `h` is given by
colimits over the cones which occur in `X`, or if `k` is a relative right Kan extension.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.RelativeSlices
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
  sectionSpaceHomEquiv_comp_parameter sectionSpaceBaseChange sectionSpaceRestriction_baseChange)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {C O X X' : SSet.{u}} {q : C ⟶ O} {h k : X ⟶ C}

private theorem innerFibration_of_categoricalFibrations [O.Quasicategory]
    (hq : categoricalFibrations q) : InnerFibration q :=
  ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1 hq).1

/-- The section of the base change of `q` which is given by a lift. -/
abbrev liftSection (q : C ⟶ O) (h : X ⟶ C) {g : X ⟶ O} (hg : h ≫ q = g) : X ⟶ pullback q g :=
  pullback.lift h (𝟙 X) (by rw [hg, Category.id_comp])

private theorem const_app_zero {A K : SSet.{u}} (a : A _⦋0⦌) (t : K _⦋0⦌) :
    (SSet.const a : K ⟶ A).app (op ⦋0⦌) t = a :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ A.map f.op a) (Subsingleton.elim _ (𝟙 _))).trans
    (A.map_id_apply (op ⦋0⦌) a)

/-- The value of a map to a simplicial set of sections at a vertex can be found on a family. -/
private theorem app_eq_sectionSpacePoint {S T A K : SSet.{u}} {p : S ⟶ T} {g : X ⟶ T} (a : K ⟶ A)
    (f : A ⟶ sectionSpace p g) (t : K _⦋0⦌) {s : X ⟶ S} (hs : s ≫ p = g)
    (H : (sectionSpaceHomEquiv p g K (a ≫ f)).val = fst _ _ ≫ s) :
    f.app (op ⦋0⦌) (a.app (op ⦋0⦌) t) = sectionSpacePoint p g s hs := by
  have h : a ≫ f = SSet.const (sectionSpacePoint p g s hs) :=
    sectionSpace_hom_ext (by rw [H, sectionSpaceHomEquiv_const_sectionSpacePoint])
  exact (ConcreteCategory.congr_hom (congr_app h _) t).trans (const_app_zero _ _)

private theorem strictSectionVertexEquiv_sectionSpacePoint {S T : SSet.{u}} {p : S ⟶ T}
    {g : X ⟶ T} {s : X ⟶ S} (hs : s ≫ p = g) :
    (strictSectionVertexEquiv p g (sectionSpacePoint p g s hs)).val = s := by
  have h := strictSectionVertexEquiv_parameter p g (SSet.const (sectionSpacePoint p g s hs))
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
  rw [sectionSpaceParameterFamily_eq, sectionSpaceHomEquiv_const_sectionSpacePoint] at h
  simpa using h

/-- Mapping spaces between lifts are mapping spaces between sections of the base change. -/
private theorem trivialKanFibrations_liftHomMap_iff_sections (w : h ≫ q = k ≫ q) (i : X' ⟶ X)
    {y' : X' ⟶ X} (hy : i ≫ 𝟙 X = y') :
    trivialKanFibrations (liftHomMap w i hy) ↔
      trivialKanFibrations (rightMappingSpaceMap
        (sectionSpaceRestriction i (pullback.snd q (h ≫ q)) (𝟙 X))
        (sectionSpacePoint _ _ (liftSection q h rfl) (pullback.lift_snd _ _ _))
        (sectionSpacePoint _ _ (liftSection q k w.symm) (pullback.lift_snd _ _ _))) := by
  subst hy
  have H {c : X ⟶ C} (hc : c ≫ q = h ≫ q) : (sectionSpaceBaseChange q (h ≫ q) (𝟙 X) _ rfl).app _
      (sectionSpacePoint q (𝟙 X ≫ h ≫ q) (𝟙 X ≫ c) (by rw [Category.assoc, hc])) =
      sectionSpacePoint _ _ (liftSection q c hc) (pullback.lift_snd _ _ _) := by
    refine (congrArg _ (const_app_zero _ _).symm).trans (app_eq_sectionSpacePoint
      (K := Δ[0]) (SSet.const _) _ (stdSimplex.obj₀Equiv.symm 0) _ ?_)
    rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceBaseChange, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
        Category.comp_id, sectionSpaceHomEquiv_const_sectionSpacePoint, Category.assoc,
        pullback.lift_fst, Category.id_comp]
    · simp
  rw [← rightMappingSpaceMapOfEq_rfl]
  refine trivialKanFibrations_rightMappingSpaceMapOfEq_iff _
    (sectionSpaceBaseChange q (h ≫ q) (i ≫ 𝟙 X) _ rfl) ?_ _ _ _ _ (H rfl) (H w.symm)
  have e {g g₁ : X ⟶ O} {g₂ : X' ⟶ O} (h₁ : 𝟙 X ≫ g = g₁) (h₂ : (i ≫ 𝟙 X) ≫ g = g₂)
      (h₃ : i ≫ g₁ = g₂) : sectionSpaceRestrictTo q i h₃ ≫ sectionSpaceBaseChange q g _ _ h₂ =
        sectionSpaceBaseChange q g _ _ h₁ ≫ sectionSpaceRestriction i _ _ := by
    rw [Category.id_comp] at h₁
    subst h₁ h₃
    rw [sectionSpaceRestrictTo_rfl]
    exact sectionSpaceRestriction_baseChange i q g
  exact e rfl rfl _

variable [X.Quasicategory]

/-- If `h` is a relative left Kan extension after base change, then restriction to the full
subcategory is a trivial Kan fibration on the space of maps from `h` to `k`. -/
theorem trivialKanFibrations_liftHomMap_of_isPointwiseRelativeLeftKanExtension
    (hq : categoricalFibrations q) (w : h ≫ q = k ≫ q) (P : ObjectProperty X.HomotopyCategory)
    (hh : IsPointwiseRelativeLeftKanExtension P ((fullSubcategory X P).ι ≫ liftSection q h rfl)
      (pullback.snd q (h ≫ q)) (𝟙 X) (liftSection q h rfl))
    {y' : (fullSubcategory X P : SSet.{u}) ⟶ X} (hy : (fullSubcategory X P).ι ≫ 𝟙 X = y') :
    trivialKanFibrations (liftHomMap w (fullSubcategory X P).ι hy) := by
  have hp := categoricalFibrations.pullback_snd q (h ≫ q) hq
  have := innerFibration_of_categoricalFibrations hp
  have : (pullback q (h ≫ q)).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  refine (trivialKanFibrations_liftHomMap_iff_sections w _ hy).2
    (trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise P _ _ hp _ _ ?_)
  rwa [strictSectionVertexEquiv_sectionSpacePoint]

private instance isIso_sectionSpaceRestrictTo {S T Y Y' : SSet.{u}} (p : S ⟶ T) (i : Y' ⟶ Y)
    [IsIso i] {g : Y ⟶ T} {g' : Y' ⟶ T} (hg : i ≫ g = g') :
    IsIso (sectionSpaceRestrictTo p i hg) := by
  refine ⟨sectionSpaceRestrictTo p (inv i) (by rw [← hg, IsIso.inv_hom_id_assoc]), ?_, ?_⟩ <;>
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_restrictTo]
    nth_rw 1 [← Category.id_comp (sectionSpaceRestrictTo p _ _)]
    rw [sectionSpaceHomEquiv_restrictTo, ← comp_whiskerRight_assoc]
    simp

private theorem trivialKanFibrations_sectionSpaceRestriction_of_rightKan {S T : SSet.{u}}
    [S.Quasicategory] [T.Quasicategory] {p : S ⟶ T} (hp : categoricalFibrations p) {g : X ⟶ T}
    (P : ObjectProperty X.HomotopyCategory) {a b : X ⟶ S} (ha : a ≫ p = g) (hb : b ≫ p = g)
    (hk : IsPointwiseRelativeRightKanExtension P ((fullSubcategory X P).ι ≫ b) p g b) :
    trivialKanFibrations (rightMappingSpaceMap (sectionSpaceRestriction (fullSubcategory X P).ι p g)
      (sectionSpacePoint p g a ha) (sectionSpacePoint p g b hb)) := by
  have := innerFibration_of_categoricalFibrations hp
  have := quasicategory_sectionSpace_of_innerFibration p g
  have := quasicategory_sectionSpace_of_innerFibration p ((fullSubcategory X P).ι ≫ g)
  have : InnerFibration (sectionSpaceRestriction (fullSubcategory X P).ι p g) :=
    innerFibration_of_categoricalFibrations
      (categoricalFibrations_sectionSpaceRestrictTo (g := g) hp (fullSubcategory X P).ι rfl)
  have : X.op.Quasicategory := quasicategory_op
  have : S.op.Quasicategory := quasicategory_op
  have : T.op.Quasicategory := quasicategory_op
  have hk' := (isPointwiseRelativeRightKanExtension_iff_opposite P _ p _ _).1 hk
  rw [← hk'.prefix_eq] at hk'
  have he : (fullSubcategoryOppositeIso P).inv ≫ opFunctor.map (fullSubcategory X P).ι =
      (fullSubcategory X.op (oppositeObjectProperty P)).ι := by
    rw [Iso.inv_comp_eq, fullSubcategoryOppositeIso_hom_ι]
  apply trivialKanFibrations_rightMappingSpaceMap_of_op
  rw [← rightMappingSpaceMapOfEq_rfl]
  refine (trivialKanFibrations_rightMappingSpaceMapOfEq_iff
    (f' := sectionSpaceRestriction (fullSubcategory X.op (oppositeObjectProperty P)).ι
      (opFunctor.map p) (opFunctor.map g)) (sectionSpaceOpIso p g).hom
    ((sectionSpaceOpIso p _).hom ≫ sectionSpaceRestrictTo (opFunctor.map p)
      (fullSubcategoryOppositeIso P).inv (by rw [Functor.map_comp, reassoc_of% he])) ?_ rfl rfl
    rfl rfl (x' := sectionSpacePoint _ _ (opFunctor.map b) hk'.base_eq) ?_ rfl).2 ?_
  · rw [← Category.assoc, sectionSpaceOpIso_restriction, Category.assoc,
      sectionSpaceRestrictTo_comp, ← sectionSpaceRestrictTo_rfl]
    simp only [he]
  · let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    refine (congrArg (fun z ↦ (sectionSpaceOpIso p g).hom.app (op ⦋0⦌) (opObjEquiv.symm z))
      (const_app_zero (sectionSpacePoint p g b hb) v).symm).trans (app_eq_sectionSpacePoint
        (opFunctor.map (SSet.const (sectionSpacePoint p g b hb))) _ (opObjEquiv.symm v) _ ?_)
    refine (congrArg (fun z ↦ (sectionSpaceHomEquiv _ _ _ z).val)
      (sectionSpaceOpHom_probe p g _)).trans ?_
    rw [sectionOpTests_val, sectionSpaceHomEquiv_const_sectionSpacePoint, Functor.map_comp,
      ← Category.assoc, opProduct_fst]
  · rw [rightMappingSpaceMapOfEq_rfl]
    apply trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise _ _ _
      ((categoricalFibrations_op_iff p).2 hp)
    rwa [strictSectionVertexEquiv_sectionSpacePoint]

/-- If `k` is a relative right Kan extension after base change, then restriction to the full
subcategory is a trivial Kan fibration on the space of maps from `h` to `k`. -/
theorem trivialKanFibrations_liftHomMap_of_isPointwiseRelativeRightKanExtension
    (hq : categoricalFibrations q) (w : h ≫ q = k ≫ q) (P : ObjectProperty X.HomotopyCategory)
    (hk : IsPointwiseRelativeRightKanExtension P
      ((fullSubcategory X P).ι ≫ liftSection q k w.symm)
      (pullback.snd q (h ≫ q)) (𝟙 X) (liftSection q k w.symm))
    {y' : (fullSubcategory X P : SSet.{u}) ⟶ X} (hy : (fullSubcategory X P).ι ≫ 𝟙 X = y') :
    trivialKanFibrations (liftHomMap w (fullSubcategory X P).ι hy) := by
  have hp := categoricalFibrations.pullback_snd q (h ≫ q) hq
  have := innerFibration_of_categoricalFibrations hp
  have : (pullback q (h ≫ q)).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  exact (trivialKanFibrations_liftHomMap_iff_sections w _ hy).2
    (trivialKanFibrations_sectionSpaceRestriction_of_rightKan hp P _ _ hk)

omit [X.Quasicategory] in
/-- A full monomorphism can be replaced by the inclusion of its image. -/
theorem trivialKanFibrations_liftHomMap_of_isFullOnVertices (w : h ≫ q = k ≫ q) (i : X' ⟶ X)
    [Mono i] (hi : IsFullOnVertices i) {y' : X' ⟶ X} (hy : i ≫ 𝟙 X = y')
    (H : trivialKanFibrations (liftHomMap w (fullSubcategory X (rangeVertexProperty i)).ι
      (y := 𝟙 X) rfl)) :
    trivialKanFibrations (liftHomMap w i hy) := by
  have he := fullOnVerticesIso_hom_ι i hi
  have h₁ : (fullOnVerticesIso i hi).hom ≫ (fullSubcategory X (rangeVertexProperty i)).ι ≫ 𝟙 X =
      y' := by rw [reassoc_of% he, hy]
  have := isIso_liftHomMap w (fullOnVerticesIso i hi).hom h₁
  rw [liftHomMap_congr w he.symm hy, ← liftHomMap_comp w _ _ rfl h₁]
  exact trivialKanFibrations.comp_mem _ _ H (trivialKanFibrations.of_isIso _)

/-- If `h` is given at the objects outside of a full subcategory by colimits over the cones which
occur in `X`, then it is a relative left Kan extension after base change. -/
theorem isPointwiseRelativeLeftKanExtension_of_isColimitOverCone [O.Quasicategory]
    (hq : categoricalFibrations q) (P : ObjectProperty X.HomotopyCategory)
    (H : ∀ x : X _⦋0⦌, ¬ P (HomotopyCategory.mk x) →
      ∀ e : simplicialJoin (simplicialJoin (relativeLink (fullSubcategory X P).ι
          (SSet.yonedaEquiv.symm x)) Δ[0]) (Δ[0] : SSet.{u}) ⟶ X,
        simplicialJoinInl _ _ ≫ e =
            linkEvaluation (fullSubcategory X P).ι (SSet.yonedaEquiv.symm x) →
          IsColimitOverCone q (linkEvaluation (fullSubcategory X P).ι (SSet.yonedaEquiv.symm x) ≫ h)
            (e ≫ h ≫ q)) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory X P).ι ≫ liftSection q h rfl)
      (pullback.snd q (h ≫ q)) (𝟙 X) (liftSection q h rfl) := by
  refine ⟨rfl, pullback.lift_snd _ _ _, fun x ↦ ?_⟩
  have hp : categoricalFibrations (pullback.snd q (h ≫ q)) :=
    MorphismProperty.pullback_snd _ _ hq
  have := innerFibration_of_categoricalFibrations hp
  have hx₀ : vertexAt x 0 = HomotopyCategory.mk x := by
    have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
    change HomotopyCategory.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
    rw [h₀, op_id, CategoryTheory.Functor.map_id]
    rfl
  by_cases hx : P (vertexAt x 0)
  · exact isRelativeColimitDiagram_inducedCommaCone_of_included (x := x) (hx := hx) ..
  · rw [hx₀] at hx
    refine (isRelativeColimitDiagram_iff_relativeColimits _ _).2
      (isRelativeColimitDiagram_of_isColimitOverCone fun e he ↦ ?_)
    have he' : simplicialJoinInl _ _ ≫ e =
        linkEvaluation (fullSubcategory X P).ι (SSet.yonedaEquiv.symm x) := by
      rw [he, inducedCommaCone, Category.assoc, pullback.lift_snd, Category.comp_id]
    refine isColimitOverCone_of_isPullback (IsPullback.of_hasPullback q (h ≫ q)) ?_
    simpa only [inducedCommaCone, Category.assoc, pullback.lift_fst] using H x hx e he'

omit [X.Quasicategory] in
/-- The condition on colimits over cones can be checked for a full monomorphism instead of a full
subcategory. -/
theorem isColimitOverCone_fullSubcategory [O.Quasicategory]
    (hq : categoricalFibrations q) (i : X' ⟶ X) [Mono i] (hi : IsFullOnVertices i) (x : X _⦋0⦌)
    (H : ∀ e : simplicialJoin (simplicialJoin (relativeLink i (SSet.yonedaEquiv.symm x)) Δ[0])
          (Δ[0] : SSet.{u}) ⟶ X,
        simplicialJoinInl _ _ ≫ e = linkEvaluation i (SSet.yonedaEquiv.symm x) →
          IsColimitOverCone q (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q))
    (e : simplicialJoin (simplicialJoin (relativeLink (fullSubcategory X (rangeVertexProperty i)).ι
      (SSet.yonedaEquiv.symm x)) Δ[0]) (Δ[0] : SSet.{u}) ⟶ X)
    (he : simplicialJoinInl _ _ ≫ e =
      linkEvaluation (fullSubcategory X (rangeVertexProperty i)).ι (SSet.yonedaEquiv.symm x)) :
    IsColimitOverCone q (linkEvaluation (fullSubcategory X (rangeVertexProperty i)).ι
      (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q) := by
  let j := FiberwiseKanMap.sourceLinkIso (fullOnVerticesIso i hi) (fullOnVerticesIso_hom_ι i hi)
    (SSet.yonedaEquiv.symm x)
  have hj' := FiberwiseKanMap.sourceLinkIso_evaluation _ (fullOnVerticesIso_hom_ι i hi)
    (SSet.yonedaEquiv.symm x)
  have := innerFibration_of_categoricalFibrations hq
  refine isColimitOverCone_of_isRightAnodyne (i := j.hom) (fun _ _ _ _ ↦ inferInstance) ?_
  have h₁ := H (simplicialJoinBifunctor.map
    (simplicialJoinBifunctor.map (j.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ e) (by
      rw [reassoc_of% simplicialJoinInl_naturality, he, hj'])
  rw [← hj'] at h₁
  simpa only [Category.assoc] using h₁

/-- If `h` is given at the objects outside of `X'` by colimits over the cones which occur in `X`,
then restriction to `X'` is a trivial Kan fibration on the space of maps from `h` to `k`. -/
theorem trivialKanFibrations_liftHomMap_of_isColimitOverCone [O.Quasicategory]
    (hq : categoricalFibrations q)
    (w : h ≫ q = k ≫ q) (i : X' ⟶ X) [Mono i] (hi : IsFullOnVertices i)
    (H : ∀ x : X _⦋0⦌, x ∉ Set.range (i.app (op ⦋0⦌)) →
      ∀ e : simplicialJoin (simplicialJoin (relativeLink i (SSet.yonedaEquiv.symm x)) Δ[0])
          (Δ[0] : SSet.{u}) ⟶ X,
        simplicialJoinInl _ _ ≫ e = linkEvaluation i (SSet.yonedaEquiv.symm x) →
          IsColimitOverCone q (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ h) (e ≫ h ≫ q))
    {y' : X' ⟶ X} (hy : i ≫ 𝟙 X = y') :
    trivialKanFibrations (liftHomMap w i hy) :=
  trivialKanFibrations_liftHomMap_of_isFullOnVertices w i hi hy
    (trivialKanFibrations_liftHomMap_of_isPointwiseRelativeLeftKanExtension hq w _
      (isPointwiseRelativeLeftKanExtension_of_isColimitOverCone hq _ fun x hx ↦
        isColimitOverCone_fullSubcategory hq i hi x (H x hx)) rfl)

end

end HigherAlgebra.Quasicategory
