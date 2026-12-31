module

public import HigherAlgebra.Stable.IndGeneration
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Quasicategories.SmallColimitClosure
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.CompactlyGeneratedLocalization
import HigherToposTheory.Chapter5.ColimitClosure
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PresentableFullSubcategories

/-!
# Compact generation from a small detecting family of compact objects

In a locally small stable quasicategory admitting small colimits, closing a
small family of `κ`-compact objects under `κ`-small colimits yields an
essentially small `κ`-closed subcategory of `κ`-compact objects. When the
family detects zero objects in the homotopy category, passing to a small model
and applying `IsStable.isKappaCompactlyGenerated_iff_exists_detecting_model`
shows that the quasicategory is `κ`-compactly generated.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}

private def compactFamilyObjects (C : SSet.{u + 1}) (κ : Cardinal.{u}) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (HomotopyCategory.objEquiv x)

private instance : (compactFamilyObjects C κ).IsStableUnderRetracts :=
  ⟨fun r hy ↦ IsKappaCompactObject.of_retract r hy⟩

omit [C.Quasicategory] in
private theorem compactOfFamilyClosure {I : Type (u + 1)} (s : I → C _⦋0⦌)
    (hc : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hs : ∀ i, IsKappaCompactObject.{u + 1, u, u} κ (s i)) {x : C _⦋0⦌}
    (hx : colimitClosure (fun K ↦ IsKappaSmall K κ) (discreteDiagram s) (mk x)) :
    IsKappaCompactObject.{u + 1, u, u} κ x := by
  refine hx (compactFamilyObjects C κ) ?_ ?_
  · intro a
    have he : a = (Functor.const _).obj ⟨(a.obj 0).as⟩ := ComposableArrows.ext₀ rfl
    rw [he, discreteDiagram_app_zero]
    exact hs _
  · intro K hK
    refine stableUnderColimitsOfShape_iff.2 ?_
    intro q hq hv
    exact IsColimitDiagram.isKappaCompactObject_of_vertexwise hc hK hq hv

/-- A locally small stable quasicategory admitting small colimits is
`κ`-compactly generated if it has a small family of `κ`-compact objects
jointly detecting zero objects in the homotopy category. -/
public theorem IsStable.isKappaCompactlyGenerated_of_compact_family
    (st : IsStable C) (loc : IsLocallySmallQuasicategory.{u} C)
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) (hk : κ.IsRegular)
    {I : Type u} (G : I → C _⦋0⦌)
    (hG : ∀ i, IsKappaCompactObject.{u + 1, u, u} κ (G i))
    (detect : ∀ y : C _⦋0⦌,
      (∀ i, Nonempty (Unique (mk (G i) ⟶ mk y))) → CategoryTheory.Limits.IsZero (mk y)) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ := by
  have hcolK : AdmitsColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) C :=
    fun _ hK ↦ col (small_of_isKappaSmall hk hK)
  have hfilt : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hk, fun {_} hsm _ p ↦ col hsm p⟩
  let v : ULift.{u + 1} I → C _⦋0⦌ := fun i ↦ G i.down
  let j₀ := discreteDiagram v
  let 𝒦 := fun K : SSet.{u + 1} ↦ IsKappaSmall K κ
  let A := fullSubcategory C (colimitClosure 𝒦 j₀)
  let : (A : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hA : IsKappaClosed (A : SSet.{u + 1}) κ := by
    refine ⟨inferInstance, hk, ?_⟩
    intro K hK p
    obtain ⟨q, e, hq⟩ := admitsColimitsIndexedBy_colimitClosure hcolK j₀ hK p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, e⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have ffA : SimplicialMap.IsFullyFaithful A.ι := isFullyFaithful_fullSubcategory_ι _
  have smallA : IsEssentiallySmallQuasicategory.{u} (A : SSet.{u + 1}) := by
    let : Small.{u} ((nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌) :=
      LocalMorphismClasses.small_nerve_discrete _ _
    exact HigherAlgebra.Quasicategories.isEssentiallySmallQuasicategory_of_isColimitGenerated
      hA (isColimitGenerated_toColimitClosure j₀) (.of_isFullyFaithful ffA loc)
  obtain ⟨D, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift _).1 smallA
  let : D.1.Quasicategory := D.2
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff D.1).2 D.2
  have he := hf.categoricalEquivalences
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 he
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  obtain ⟨hff, hess⟩ := (SimplicialMap.isGeometricEquivalence_iff f).1 hf
  refine (st.isKappaCompactlyGenerated_iff_exists_detecting_model loc col hk).2
    ⟨D.1, D.2, CompactlyGeneratedLocalization.isKappaClosed_ulift_iff.1
      (hA.of_categoricalEquivalences hg), f ≫ A.ι,
      CompactlyGeneratedLocalization.isFullyFaithful_comp hff ffA, ?_, ?_, ?_⟩
  · intro K hK q hq
    exact preservesColimitsIndexedBy_colimitClosure_ι hcolK j₀ hK (q ≫ f)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq)
  · intro d
    exact compactOfFamilyClosure v hfilt (fun i ↦ hG i.down)
      ((mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) (ULift.up d)).property)
  · intro y hy
    refine detect y fun i ↦ ?_
    have hi : colimitClosure 𝒦 j₀ (mk (G i)) := by
      change colimitClosure 𝒦 j₀ (mk (v (ULift.up i)))
      rw [← discreteDiagram_app_zero v (ULift.up i)]
      exact colimitClosure_app _ _
    let a : (A : SSet.{u + 1}) _⦋0⦌ := ⟨G i, (mem_fullSubcategory_obj_zero _ _).2 hi⟩
    obtain ⟨t, ⟨e⟩⟩ := hess.mem_essImage (mk a)
    obtain ⟨⟨d⟩, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective t
    let iso := (SSet.mapHomotopyCategory A.ι).mapIso e
    exact ⟨@Equiv.unique _ _ (hy d).some (Iso.homCongr iso.symm (Iso.refl (mk y)))⟩

end HigherAlgebra.Stable
