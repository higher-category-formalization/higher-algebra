module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Limits.LocalizedCones
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Basic
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LocalizationIntersection

/-!
# Units and finite limits of reflective subcategories

Let `C` be a quasicategory and `P` a class of objects that is closed under isomorphisms and whose
full subcategory is reflective, that is, the inclusion has a left adjoint `L`. The components of the
unit of the adjunction are localization morphisms. So `L` inverts them, and the component at `x` is
an equivalence if `x` belongs to `P`.

A reflective class is stable under finite limits. If the inclusion of the full subcategory on `P`
has a right adjoint instead, then the corresponding class of the opposite quasicategory is
reflective, so `P` is stable under finite colimits.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SliceClassification (homEdge)
open HigherAlgebra.Quasicategory (prop_fullSubcategory)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

variable [P.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C P : SSet.{u})}

/-- A reflection inverts the components of its unit. -/
theorem isEquivalenceEdge_homEdge_comp_of_isUnit
    {η : AdjunctionUnitTransformation L (fullSubcategory C P).ι} (hη : η.IsUnit) (x : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (homEdge η x).edge ≫ L) :=
  (Limits.isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy
    ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩) _).2
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
      ((isUnit_iff_forall_isLocalizationMorphism η).1 hη x)).2

/-- An object of a reflective class is equivalent to its reflection. -/
theorem nonempty_iso_of_isQuasicategoryLeftAdjoint
    (h : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) {x : C _⦋0⦌} (hx : P (mk x)) :
    Nonempty (mk x ≅ mk ((L ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) x)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h
  have := ((isUnit_iff_forall_isLocalizationMorphism η).1 hη x).isIso_homMk_of_mem hx
  exact ⟨asIso (homMk (homEdge η x))⟩

/-- A reflective class of objects is stable under finite limits. -/
theorem isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint
    (h : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) : IsStableUnderFiniteLimits P := by
  intro K _ q hq hK
  exact (mem_fullSubcategory_obj_zero P _).1
    (Recollements.range_le_fullSubcategory_of_isLimitDiagram_of_reflective h q hq
      (range_le_fullSubcategory_of_vertices P _ hK) _ ⟨_, rfl⟩)

omit [P.IsClosedUnderIsomorphisms] in
/-- If the inclusion of a full subcategory has a right adjoint, then the full subcategory of the
opposite quasicategory on the same objects is reflective. -/
theorem exists_isQuasicategoryLeftAdjoint_oppositeObjectProperty [C.op.Quasicategory]
    {R : C ⟶ (fullSubcategory C P : SSet.{u})}
    (h : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    ∃ L : C.op ⟶ (fullSubcategory C.op (oppositeObjectProperty P) : SSet.{u}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory C.op (oppositeObjectProperty P)).ι := by
  have : (fullSubcategory C P : SSet.{u}).op.Quasicategory := quasicategory_op
  let e := fullSubcategoryOppositeIso P
  refine ⟨SSet.opFunctor.map R ≫ e.hom, h.op.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (𝟙 _)) (SSet.categoricalEquivalences.of_isIso e.inv)
    ?_ ?_⟩
  · rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
    exact AreHomotopic.refl _
  · rw [Category.comp_id, ← fullSubcategoryOppositeIso_hom_ι, e.inv_hom_id_assoc]
    exact AreHomotopic.refl _

/-- If the inclusion of the full subcategory on a class of objects has a right adjoint, then the
class is stable under finite colimits, that is, it is stable under finite limits in the opposite
quasicategory. -/
theorem isStableUnderFiniteLimits_oppositeObjectProperty
    {R : C ⟶ (fullSubcategory C P : SSet.{u})}
    (h : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    IsStableUnderFiniteLimits (oppositeObjectProperty P) := by
  have : C.op.Quasicategory := quasicategory_op
  have : (oppositeObjectProperty P).IsClosedUnderIsomorphisms := by
    refine ⟨fun {X Y} i hX ↦ ?_⟩
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hX ⊢
    exact P.prop_of_iso (Quasicategories.nonempty_iso_op_iff.1 ⟨i⟩).some hX
  obtain ⟨L, hL⟩ := exists_isQuasicategoryLeftAdjoint_oppositeObjectProperty h
  exact isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint hL

end HigherAlgebra.Localization
