module

public import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# The filtered colimit closure of the compact objects in a class

For HA 1.4.4.11(2), fix a regular cardinal κ and a class `P` closed under
small colimits. We take the κ-compact objects of the ambient category that
lie in `P`, and close them under small κ-filtered colimits. This yields a
presentable full subcategory closed under all small colimits.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- A small category presenting the ambient κ-compact objects in `P`. -/
private theorem smallPresentation (hc : IsPresentableQuasicategory.{u, u + 1} C)
    (P : ObjectProperty C.HomotopyCategory) (col : IsStableUnderSmallColimits.{u, u + 1} P)
    (κ : Cardinal.{u}) :
    ∃ (B : SSet.{u + 1}) (_ : B.Quasicategory) (_ : FunctorToTypes.Small.{u} B) (g : B ⟶ C),
      SimplicialMap.IsFullyFaithful g ∧ ∀ x : C _⦋0⦌, essentialImageProperty g (mk x) ↔
        P (mk x) ∧ IsKappaCompactObject.{u + 1, u, u} κ x := by
  let Q : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (objEquiv x)
  let U := P ⊓ Q
  let : (fullSubcategory C U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨B, hs, hB, e, he⟩ := IsEssentiallySmallQuasicategory.fullSubcategory_mono
    (show U ≤ Q from inf_le_right) (hc.1.isEssentiallySmallQuasicategory_kappaCompactObjects κ)
  have h := (SimplicialMap.isGeometricEquivalence_iff e).mp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  refine ⟨B, hB, hs, e ≫ (fullSubcategory C U).ι,
    SimplicialMap.IsFullyFaithful.comp h.1 (isFullyFaithful_fullSubcategory_ι U),
    fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨b, ⟨i⟩⟩
    let y := e.app (op ⦋0⦌) (objEquiv b)
    have hy := (mem_fullSubcategory_obj_zero U _).mp y.2
    exact ⟨col.mem_of_iso (x := y.val) i hy.1, IsKappaCompactObject.of_iso (x := y.val) i hy.2⟩
  · intro hx
    let y : (fullSubcategory C U : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero U x).mpr hx⟩
    obtain ⟨b, ⟨i⟩⟩ := h.2.mem_essImage (mk y)
    exact ⟨b, ⟨(mapHomotopyCategory (fullSubcategory C U).ι).mapIso i⟩⟩

/-- The κ-filtered colimit closure is presentable and comes with presentations
by the ambient κ-compact objects of `P`. -/
public theorem compactModel (hc : IsPresentableQuasicategory.{u, u + 1} C)
    (P : ObjectProperty C.HomotopyCategory) (col : IsStableUnderSmallColimits.{u, u + 1} P)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ A : ObjectProperty C.HomotopyCategory,
      IsStableUnderSmallColimits.{u, u + 1} A ∧
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C A : SSet.{u + 1}) ∧ A ≤ P ∧
      (∀ x, P (mk x) → IsKappaCompactObject.{u + 1, u, u} κ x → A (mk x)) ∧
      ∀ x, A (mk x) → ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (_ : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ C),
        IsColimitDiagram q ∧ Nonempty (mk (colimitConeApex q) ≅ mk x) ∧
        ∀ k : K _⦋0⦌, let y := (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k
          P (mk y) ∧ IsKappaCompactObject.{u + 1, u, u} κ y := by
  obtain ⟨B, hB, hs, g, hg, he⟩ := smallPresentation hc P col κ
  let A := kappaFilteredColimitObjects.{u} g κ
  have hv (b : B _⦋0⦌) : P (mk (g.app (op ⦋0⦌) b)) ∧
      IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) b) :=
    (he _).mp ⟨mk b, ⟨Iso.refl _⟩⟩
  have filtered : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun _ d ↦ hc.2 d⟩
  have closed : IsStableUnderSmallColimits.{u} A := by
    refine isStableUnderSmallColimits_kappaFilteredColimitObjects.{u, 0, u}
      hc.2 hκ hg (fun b ↦ (hv b).2) ?_
    intro V hV c hcol hbase
    have : FunctorToTypes.Small.{u} V := small_of_isKappaSmall hκ hV
    apply (he _).mpr
    constructor
    · rw [← app_simplicialRightConeVertex]
      exact isStableUnderSmallColimits_iff.mp col c hcol (fun k ↦ ((he _).mp (hbase k)).1)
    · exact IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u}
        filtered hV c hcol (fun k ↦ ((he _).mp (hbase k)).2)
  have hgen (b : B _⦋0⦌) : A (mk (g.app (op ⦋0⦌) b)) :=
    kappaFilteredColimitObjects_apply hκ b
  refine ⟨A, closed, isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits
    hκ hc.1.1 hc.2 closed hg (fun b ↦ (hv b).2) hgen le_rfl, ?_, ?_, ?_⟩
  · intro X
    induction X using HomotopyCategory.rec with
    | mk x =>
      rintro ⟨K, _, _, d, q, w, hq, ⟨i⟩⟩
      apply col.mem_of_iso i
      rw [← app_simplicialRightConeVertex]
      apply isStableUnderSmallColimits_iff.mp col q hq
      intro k
      rw [w]
      exact (hv _).1
  · intro x hx hk
    obtain ⟨b, ⟨i⟩⟩ := (he x).mpr ⟨hx, hk⟩
    exact kappaFilteredColimitObjects_of_iso i (hgen (objEquiv b))
  · rintro x ⟨K, hK, hf, d, q, w, hq, i⟩
    refine ⟨K, hK, hf, q, hq, i, fun k ↦ ?_⟩
    rw [w]
    exact hv _

end HigherAlgebra.Stable.Generation
