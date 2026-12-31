module

public import HigherAlgebra.Quasicategory.CorrespondenceSections
public import HigherAlgebra.Recollements.Basic
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Gluing
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# The correspondence of a recollement

Let `C` be a recollement of the full subcategories on the classes `P₀` and `P₁`. We show that `C`
is equivalent to the quasicategory of sections of a left exact correspondence over the interval:
`IsRecollement.exists_categoricalEquivalences_correspondenceSections`.

The gluing functor identifies `C` with the arrows of the first part whose target is the target of a
gluing arrow. These arrows are the sections of the correspondence of the functor `gluingTarget`.
This functor sends a gluing arrow to its target. It is homotopic to the reflection `L₀` of the
source, so it is left exact.

The value at `0` of the section of `x` is `L₀ x`, and the value at `1` is `L₁ x`, up to the
identifications of the fibers with the two parts. So the evaluations have fully faithful right
adjoints with the essential images `P₀` and `P₁`. The value at `1` is final if and only if `L₁ x` is
final, that is, if `x` belongs to `P₀`. The section is a Cartesian edge if and only if `L₀` inverts
the unit `x ⟶ L₁ x`. Since `L₁` inverts the unit too, this holds if and only if `x` belongs to
`P₁`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Quasicategory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_of_categoricalEquivalences)
open HigherToposTheory.SliceClassification (homEdge)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C E : SSet.{u}} [C.Quasicategory] {P P₀ P₁ : ObjectProperty C.HomotopyCategory}

/-- A reflection, followed by an equivalence, has a fully faithful right adjoint with the same
essential image. -/
private theorem exists_rightAdjoint_comp [E.Quasicategory] [P.IsClosedUnderIsomorphisms]
    {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    {w : (fullSubcategory C P : SSet.{u}) ⟶ E} (hw : SSet.categoricalEquivalences w) :
    ∃ j : E ⟶ C, IsQuasicategoryLeftAdjoint (L ≫ w) j ∧ SimplicialMap.IsFullyFaithful j ∧
      P = essentialImageProperty j := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨w', hw', hadj, hadj'⟩ := categoricalEquivalences.exists_inverse_adjunctions hw
  refine ⟨w' ≫ (fullSubcategory C P).ι, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL hadj,
    SimplicialMap.IsFullyFaithful.comp (categoricalEquivalences.fullyFaithful hw')
      (isFullyFaithful_fullSubcategory_ι P), ?_⟩
  ext x
  induction x using SSet.HomotopyCategory.rec with | mk x => ?_
  constructor
  · intro hx
    obtain ⟨i⟩ := Localization.nonempty_iso_of_isQuasicategoryLeftAdjoint hL hx
    obtain ⟨k⟩ := (hadj'.areHomotopic_counit
      (categoricalEquivalences.fullyFaithful hw)).iso_app_zero (L.app (op ⦋0⦌) x)
    exact ⟨mk (w.app _ (L.app _ x)),
      ⟨(SSet.mapHomotopyCategory (fullSubcategory C P).ι).mapIso k ≪≫ i.symm⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    induction y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact P.prop_of_iso e (Quasicategory.prop_fullSubcategory (w'.app _ y))

variable {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

namespace IsRecollementWith

/-- The target functor of the gluing arrows preserves finite limits. -/
private theorem preservesFiniteLimitDiagrams_gluingTarget (h : IsRecollementWith L₀ L₁)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit) :
    PreservesFiniteLimitDiagrams (gluingTarget P₁ L₀) := by
  have := h.isClosedUnderIsomorphisms_left
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₀
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₁
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have : (GluingArrows P₁ L₀).Quasicategory := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  have e : AreHomotopic ((gluingSource P₁ L₀ ≫ (fullSubcategory C P₁).ι) ≫ L₀)
      (gluingTarget P₁ L₀) := by
    have := (areHomotopic_gluingSource_gluingUnit (P₁ := P₁) hu).comp_right (gluingTarget P₁ L₀)
    rwa [Category.assoc, gluingUnit_target, Category.id_comp, ← Category.assoc] at this
  refine PreservesFiniteLimitDiagrams.of_areHomotopic (fun K _ c hc => ?_) e
  have h₁ := h.isLeftAdjoint_right.isLimitDiagram_comp _
    ((isLimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences_gluingSource hu)
      c).2 hc)
  have := h.isRecollementWitness.1.1 K _ h₁
  simpa only [Category.assoc] using this

/-- An object belongs to `P₀` if and only if `L₁` carries it to a final object of the second
part. -/
private theorem prop_left_iff_isFinal (h : IsRecollementWith L₀ L₁) (x : C _⦋0⦌) :
    P₀ (SSet.HomotopyCategory.mk x) ↔
      IsFinal (fullSubcategory C P₁ : SSet.{u}) (L₁.app (op ⦋0⦌) x) := by
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₁
  have hι : PreservesFiniteLimitDiagrams (fullSubcategory C P₁).ι := fun K _ _ hc =>
    h.isLeftAdjoint_right.isLimitDiagram_comp _ hc
  rw [h.prop_left_iff]
  refine ⟨fun hx => ?_, isFinal_map_of_preservesFiniteLimitDiagrams hι⟩
  refine isFinal_of_nonempty_iso
    (isFinal_map_of_preservesFiniteLimitDiagrams h.isRecollementWitness.1.2 hx) ?_
  exact (h.isLeftAdjoint_right.areHomotopic_counit
    (isFullyFaithful_fullSubcategory_ι P₁)).iso_app_zero (L₁.app (op ⦋0⦌) x)

/-- An object belongs to `P₁` if and only if `L₀` inverts the component of the unit of `L₁`. -/
private theorem prop_right_iff_isEquivalenceEdge (h : IsRecollementWith L₀ L₁)
    {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit) (x : C _⦋0⦌) :
    P₁ (SSet.HomotopyCategory.mk x) ↔ IsEquivalenceEdge (intervalEdge x ≫ v.h ≫ L₀) := by
  have := h.isClosedUnderIsomorphisms_right
  have e : intervalEdge x ≫ v.h = SSet.yonedaEquiv.symm (homEdge v x).edge :=
    (SliceClassification.homEdge_yoneda v x).symm
  have key : IsEquivalenceEdge (SSet.yonedaEquiv.symm (homEdge v x).edge) ↔
      IsIso (homMk (homEdge v x)) := by
    rw [← e]
    exact Localization.isEquivalenceEdge_iff_homEdge v x
  rw [← Category.assoc, e]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := ((Localization.isUnit_iff_forall_isLocalizationMorphism v).1 hv x).isIso_homMk_of_mem hx
    exact IsEquivalenceEdge.comp_functor (key.2 this) L₀
  · have := key.1 (h.isEquivalenceEdge_of_comp _ hx
      (Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hv x))
    exact P₁.prop_of_iso (asIso (homMk (homEdge v x))).symm
      (Quasicategory.prop_fullSubcategory (L₁.app _ x))

end IsRecollementWith

/-- Let `C` be a recollement of the full subcategories on `P₀` and `P₁`. Then `C` is equivalent to
the quasicategory of sections of a left exact correspondence `p : M ⟶ Δ[1]`. The composites with
the evaluations at `0` and `1` have fully faithful right adjoints with the essential images `P₀`
and `P₁`. An object belongs to `P₀` if and only if its section has a final value at `1`, and it
belongs to `P₁` if and only if its section is a Cartesian edge. -/
theorem IsRecollement.exists_categoricalEquivalences_correspondenceSections
    (h : IsRecollement C P₀ P₁) :
    ∃ (M : SSet.{u}) (_ : M.Quasicategory) (p : M ⟶ (Δ[1] : SSet.{u}))
      (ψ : C ⟶ correspondenceSections p),
      ((AdmitsFiniteLimits (correspondenceFiber p 0) ∧
          AdmitsFiniteLimits (correspondenceFiber p 1)) ∧
        IsCartesianFibration p ∧
        ∃ g : correspondenceFiber p 1 ⟶ correspondenceFiber p 0,
          (strictSectionIntervalCorrespondence p).IsAssociatedRight g ∧
            PreservesFiniteLimitDiagrams g) ∧
      SSet.categoricalEquivalences ψ ∧
      (∃ j : correspondenceFiber p 0 ⟶ C,
        IsQuasicategoryLeftAdjoint (ψ ≫ correspondenceEvaluation p 0) j ∧
        SimplicialMap.IsFullyFaithful j ∧ P₀ = essentialImageProperty j) ∧
      (∃ j : correspondenceFiber p 1 ⟶ C,
        IsQuasicategoryLeftAdjoint (ψ ≫ correspondenceEvaluation p 1) j ∧
        SimplicialMap.IsFullyFaithful j ∧ P₁ = essentialImageProperty j) ∧
      ∀ x : C _⦋0⦌,
        (P₀ (mk x) ↔ IsFinal _ ((ψ ≫ correspondenceEvaluation p 1).app (op ⦋0⦌) x)) ∧
        (P₁ (mk x) ↔ IsCartesianEdge p (sectionOfVertex p (ψ.app (op ⦋0⦌) x))) := by
  obtain ⟨L₀, L₁, h⟩ := h.exists_isRecollementWith
  obtain ⟨u, hu⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_left
  obtain ⟨v, hv⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
  have := h.isClosedUnderIsomorphisms_left
  have := h.isClosedUnderIsomorphisms_right
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₀
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₁
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have : (GluingArrows P₁ L₀).Quasicategory := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  let G := gluingTarget P₁ L₀
  let p := (totalOver G).hom
  have hp : IsCartesianFibration p := isCartesianFibration_totalOver G
  have := hp.1
  have : (totalOver G).left.Quasicategory := SSet.quasicategory_of_innerFibration p
  have hfib (i : Fin 2) : (correspondenceFiber p i).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have := hfib 0
  have := hfib 1
  have := isIso_arrowSections G
  have hU := categoricalEquivalences_gluingUnit (P₁ := P₁) hu
  have hiso {X Y : SSet.{u}} (e : X ≅ Y) := SSet.categoricalEquivalences.of_isIso e.hom
  have f₀ := admitsFiniteLimits_fullSubcategory_of_reflective h.admitsFiniteLimits
    h.isLeftAdjoint_left
  have f₁ := (admitsFiniteLimits_iff_of_categoricalEquivalences hU).1
    (admitsFiniteLimits_fullSubcategory_of_reflective h.admitsFiniteLimits h.isLeftAdjoint_right)
  let i₀ := sourceFiberIso G
  let i₁ := (targetFiberIso G).symm
  let ψ : C ⟶ correspondenceSections p := gluingFunctor hu v ≫ arrowSections G
  have ev₀ : ψ ≫ correspondenceEvaluation p 0 = L₀ ≫ i₀.hom := by
    rw [Category.assoc, arrowSections_evaluation_zero, ← Category.assoc, gluingFunctor_source]
  have ev₁ : ψ ≫ correspondenceEvaluation p 1 =
      L₁ ≫ gluingUnit P₁ hu ≫ (targetFiberIso G).hom := by
    rw [Category.assoc, arrowSections_evaluation_one, ← Category.assoc, gluingFunctor_snd,
      Category.assoc]
  have hW : SSet.categoricalEquivalences (gluingUnit P₁ hu ≫ (targetFiberIso G).hom) :=
    SSet.categoricalEquivalences.comp_mem _ _ hU (hiso _)
  refine ⟨(totalOver G).left, inferInstance, p, ψ,
    ⟨⟨(admitsFiniteLimits_iff_of_categoricalEquivalences (hiso i₀)).1 f₀,
      (admitsFiniteLimits_iff_of_categoricalEquivalences (hiso i₁)).2 f₁⟩,
      hp, _, isAssociatedRight_strictSectionIntervalCorrespondence_totalOver G, ?_⟩,
    SSet.categoricalEquivalences.comp_mem _ _ (h.categoricalEquivalences_gluingFunctor hu hv)
      (SSet.categoricalEquivalences.of_isIso _), ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro K _ c hc
    have h₁ := h.preservesFiniteLimitDiagrams_gluingTarget hu K _
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences (hiso i₁) c).2 hc)
    change IsLimitDiagram (c ≫ i₁.hom ≫ gluingTarget P₁ L₀ ≫ i₀.hom)
    simpa only [Category.assoc] using
      (isLimitDiagram_comp_iff_of_categoricalEquivalences (hiso i₀) _).2 h₁
  · rw [ev₀]
    exact exists_rightAdjoint_comp h.isLeftAdjoint_left (hiso i₀)
  · rw [ev₁]
    exact exists_rightAdjoint_comp h.isLeftAdjoint_right hW
  · rw [h.prop_left_iff_isFinal, ev₁]
    exact ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hW _
  · rw [h.prop_right_iff_isEquivalenceEdge hv]
    refine (iff_of_eq (congrArg IsEquivalenceEdge ?_)).trans
      (isCartesianEdge_arrowSections_iff G ((gluingFunctor hu v).app _ x)).symm
    rw [← rcurry_app, ← gluingFunctor_fst hu v]
    rfl

end HigherAlgebra.Recollements
