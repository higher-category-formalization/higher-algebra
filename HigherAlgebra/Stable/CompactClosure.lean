module

public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Quasicategories.SmallColimitClosure
import HigherAlgebra.Stable.ShiftClosure
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.ColimitClosure
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers

/-!
# A small stable subcategory of compact objects

Start with the integer shifts of a κ-compact object. In a locally small
stable quasicategory, the closure under κ-small colimits is essentially
small and stable. The compactness bound is unchanged by these colimits.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u
namespace HigherAlgebra.Stable
variable {C : SSet.{u + 1}} {κ : Cardinal.{u}}

private def compactObjects (C : SSet.{u + 1}) (κ : Cardinal.{u}) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (HomotopyCategory.objEquiv x)

private instance : (compactObjects C κ).IsStableUnderRetracts :=
  ⟨fun r hy ↦ IsKappaCompactObject.of_retract r hy⟩

private theorem compactOfClosure {I : Type (u + 1)} (s : I → C _⦋0⦌)
    (hc : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hs : ∀ i, IsKappaCompactObject.{u + 1, u, u} κ (s i)) {x : C _⦋0⦌}
    (hx : colimitClosure (fun K ↦ IsKappaSmall K κ) (discreteDiagram s) (mk x)) :
    IsKappaCompactObject.{u + 1, u, u} κ x := by
  refine hx (compactObjects C κ) ?_ ?_
  · intro a
    have he : a = (Functor.const _).obj ⟨(a.obj 0).as⟩ := ComposableArrows.ext₀ rfl
    rw [he, discreteDiagram_app_zero]
    exact hs _
  · intro K hK
    refine stableUnderColimitsOfShape_iff.2 ?_
    intro q hq hv
    exact IsColimitDiagram.isKappaCompactObject_of_vertexwise hc hK hq hv

/-- Replace the essentially small full subcategory by an equivalent small one. -/
private theorem smallPresentation {A : SSet.{u + 1}} [A.Quasicategory]
    (st : IsStable A) (small : IsEssentiallySmallQuasicategory.{u} A)
    (closed : IsKappaClosed A κ) (i : A ⟶ C) (ff : SimplicialMap.IsFullyFaithful i)
    (pres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) i)
    (compact : ∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (i.app (op ⦋0⦌) a))
    (X : C _⦋0⦌) (a : A _⦋0⦌) (ha : i.app (op ⦋0⦌) a = X) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory), IsStable D ∧ IsKappaClosed D κ ∧
      ∃ j : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C,
        SimplicialMap.IsFullyFaithful j ∧
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) j ∧
        (∀ d : D _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (j.app (op ⦋0⦌) (ULift.up d))) ∧
        ∃ t : D _⦋0⦌, Nonempty (mk (j.app (op ⦋0⦌) (ULift.up t)) ≅ mk X) := by
  obtain ⟨D, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift A).1 small
  let : D.1.Quasicategory := D.2
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff D.1).2 D.2
  have he := hf.categoricalEquivalences
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 he
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  obtain ⟨hff, hess⟩ := (SimplicialMap.isGeometricEquivalence_iff f).1 hf
  refine ⟨D.1, D.2, isStable_ulift_iff.1 ((isStable_iff_of_categoricalEquivalences he).2 st),
    CompactlyGeneratedLocalization.isKappaClosed_ulift_iff.1 (closed.of_categoricalEquivalences hg),
    f ≫ i, CompactlyGeneratedLocalization.isFullyFaithful_comp hff ff, ?_,
    fun d ↦ compact _, ?_⟩
  · intro K hK q hq
    exact pres hK (q ≫ f) ((isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq)
  · obtain ⟨t, ⟨e⟩⟩ := hess.mem_essImage (mk a)
    obtain ⟨⟨d⟩, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective t
    subst X
    exact ⟨d, ⟨(SSet.mapHomotopyCategory i).mapIso e⟩⟩

/-- The closure of the shifts of a κ-compact object has a small stable model.
Its fully faithful inclusion preserves κ-small colimits and has κ-compact
image. This is the subcategory used before passing to Ind in HA 1.4.4.2. -/
public theorem IsStable.exists_small_stable_subcategory (st : IsStable C)
    (loc : IsLocallySmallQuasicategory.{u} C)
    (col : AdmitsColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) C)
    {X : C _⦋0⦌} (hc : IsKappaCompactObject.{u + 1, u, u} κ X) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory), IsStable D ∧ IsKappaClosed D κ ∧
      ∃ j : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C,
        SimplicialMap.IsFullyFaithful j ∧
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) j ∧
        (∀ d : D _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (j.app (op ⦋0⦌) (ULift.up d))) ∧
        ∃ t : D _⦋0⦌, Nonempty (mk (j.app (op ⦋0⦌) (ULift.up t)) ≅ mk X) := by
  let : C.Quasicategory := hc.1.quasicategory
  have hk := hc.1.isRegular
  obtain ⟨s, hs, rfl⟩ := st.exists_isSuspensionFamily X 0
  let v := fun i : ULift.{u + 1} ℤ ↦ s i.down
  let j := discreteDiagram v
  let 𝒦 := fun K : SSet.{u + 1} ↦ IsKappaSmall K κ
  let A := fullSubcategory C (colimitClosure 𝒦 j)
  let : (A : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hA : IsKappaClosed (A : SSet.{u + 1}) κ := by
    refine ⟨inferInstance, hk, ?_⟩
    intro K hK p
    obtain ⟨q, e, hq⟩ := admitsColimitsIndexedBy_colimitClosure col j hK p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, e⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have ff : SimplicialMap.IsFullyFaithful A.ι := isFullyFaithful_fullSubcategory_ι _
  have small : IsEssentiallySmallQuasicategory.{u} (A : SSet.{u + 1}) := by
    let : Small.{u} ((nerve (Discrete (ULift.{u + 1} ℤ))) _⦋0⦌) :=
      LocalMorphismClasses.small_nerve_discrete _ _
    exact HigherAlgebra.Quasicategories.isEssentiallySmallQuasicategory_of_isColimitGenerated
      hA (isColimitGenerated_toColimitClosure j) (.of_isFullyFaithful ff loc)
  have h0 : colimitClosure 𝒦 j (mk (s 0)) := by
    change colimitClosure 𝒦 j (mk (v (ULift.up 0)))
    rw [← discreteDiagram_app_zero v (ULift.up 0)]
    exact colimitClosure_app _ _
  refine smallPresentation (st.isStable_colimitClosure hk hs) small hA A.ι ff
    (preservesColimitsIndexedBy_colimitClosure_ι col j) ?_ (s 0)
    ⟨s 0, (mem_fullSubcategory_obj_zero _ _).2 h0⟩ rfl
  intro a
  exact compactOfClosure v hc.1 (fun i ↦ st.isKappaCompactObject_of_isSuspensionFamily hs hc i.down)
    ((mem_fullSubcategory_obj_zero _ _).1 a.property)

end HigherAlgebra.Stable
