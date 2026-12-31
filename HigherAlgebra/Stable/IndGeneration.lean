module

public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherAlgebra.Stable.CompactGenerators
import HigherAlgebra.Stable.GeneratorDetection
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter5.RightAdjointEssentiallyLocallySmall
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness

/-!
# Recognition of compact generation by detecting zero

For HA 1.4.4.2–3, extend the inclusion by HTT 5.3.6.8, prove full
faithfulness by HTT 5.3.5.11, and obtain a right adjoint by HTT 5.5.2.10.
Testing the fiber of the counit in the stable target avoids requiring a
separate proof of stability of the source. In the other direction use a
small model of the full subcategory of κ-compact objects.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable
variable {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}

/-- If a small κ-closed subcategory consists of κ-compact objects and
detects zero objects in a stable quasicategory, the inclusion extends to
an equivalence on its Ind-completion. -/
public theorem IsStable.exists_indEquivalence_of_detectsZero
    (st : IsStable C) (loc : IsLocallySmallQuasicategory.{u} C)
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    {D : SSet.{u}} [D.Quasicategory] (closed : IsKappaClosed D κ)
    (j : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C)
    (ff : SimplicialMap.IsFullyFaithful j)
    (pres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) j)
    (hc : ∀ d : D _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (j.app (op ⦋0⦌) (ULift.up d)))
    (gen : ∀ y : C _⦋0⦌, (∀ d : D _⦋0⦌,
      Nonempty (Unique (mk (j.app (op ⦋0⦌) (ULift.up d)) ⟶ mk y))) → CategoryTheory.Limits.IsZero (mk y)) :
    ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ C, SSet.categoricalEquivalences F ∧
      AreHomotopic (indYonedaEmbedding D κ closed.isRegular ≫ F) j := by
  have hk := closed.isRegular
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (indObjects D κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨F, hF, he⟩ :=
    (isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed closed).exists_extension
      col (g := j) (fun _ q h ↦ pres h.1 q h.2)
  refine ⟨F, ?_, he⟩
  have cont := (preservesColimitsIndexedBy_smallFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects D hk) F).1 (fun _ h ↦ hF h.1)
  rw [IndCanonicalRepresentative.indYonedaEmbedding_eq_printedIndYoneda] at he
  have faithful : SimplicialMap.IsFullyFaithful F := by
    refine IndEquivalenceCriterion.isFullyFaithful_of_kappaContinuous D hk cont
      (isFullyFaithful_of_areHomotopic he.symm ff) ?_
    intro d
    obtain ⟨e⟩ := he.nonempty_vertex_iso (ULift.up d)
    exact .of_retract (Retract.ofIso e) (hc d)
  have pr : IsPresentableQuasicategory.{u, u + 1} (indObjects D κ : SSet.{u + 1}) :=
    ⟨isAccessibleQuasicategory_indObjects D hk,
      fun {_} h p ↦ admitsColimitsIndexedBy_smallShapes_indObjects closed h p⟩
  obtain ⟨G, adj⟩ :=
    (exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall.{u, u + 1} pr loc F).2
      (by intro K h q hq; exact @hF K h q hq)
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  refine st.isCategoricalEquivalence_of_detectsZero adj faithful fun y hy ↦ gen y fun d ↦ ?_
  obtain ⟨e⟩ := he.nonempty_vertex_iso (ULift.up d)
  let t := (printedIndYoneda D hk).app (op ⦋0⦌) (ULift.up d)
  exact ⟨@Equiv.unique _ _ (hy t).some (Iso.homCongr e.symm (Iso.refl (mk y)))⟩

/-- For a locally small stable quasicategory admitting small colimits,
κ-compact generation is equivalent to the existence of a small κ-closed
subcategory of κ-compact objects detecting zero in the homotopy category.
The inclusion must preserve κ-small colimits. -/
public theorem IsStable.isKappaCompactlyGenerated_iff_exists_detecting_model
    (st : IsStable C) (loc : IsLocallySmallQuasicategory.{u} C)
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) (hk : κ.IsRegular) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ ↔
      ∃ (D : SSet.{u}) (_ : D.Quasicategory), IsKappaClosed D κ ∧
        ∃ j : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C, SimplicialMap.IsFullyFaithful j ∧
          PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) j ∧
          (∀ d : D _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (j.app (op ⦋0⦌) (ULift.up d))) ∧
          ∀ y : C _⦋0⦌, (∀ d : D _⦋0⦌,
            Nonempty (Unique (mk (j.app (op ⦋0⦌) (ULift.up d)) ⟶ mk y))) →
              CategoryTheory.Limits.IsZero (mk y) := by
  constructor
  · intro h
    let A := kappaCompactObjectSubcategory.{u + 1, u, u} C κ
    have acc := isIndKappaAccessible_iff.2 h.2
    have sm := (CompactlyGeneratedLocalization.isEssentiallySmall_and_isIdempotentComplete_kappaCompact
      hk acc.2).1
    obtain ⟨closed, pres⟩ :=
      CompactlyGeneratedLocalization.isKappaClosed_and_preserves_kappaCompactObjectSubcategory hk col
    let : (A : SSet.{u + 1}).Quasicategory := closed.quasicategory
    obtain ⟨D, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift _).1 sm
    let : D.1.Quasicategory := D.2
    let : ((SSet.uliftFunctor.{u + 1, u}).obj D.1).Quasicategory :=
      (quasicategory_ulift_iff D.1).2 D.2
    have he := hf.categoricalEquivalences
    obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 he
    have hg : SSet.categoricalEquivalences g :=
      (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
    obtain ⟨ff, ess⟩ := (SimplicialMap.isGeometricEquivalence_iff f).1 hf
    refine ⟨D.1, D.2, CompactlyGeneratedLocalization.isKappaClosed_ulift_iff.1
      (closed.of_categoricalEquivalences hg), f ≫ A.ι,
      CompactlyGeneratedLocalization.isFullyFaithful_comp ff (isFullyFaithful_fullSubcategory_ι _),
      ?_, ?_, ?_⟩
    · intro K hK q hq
      exact pres hK (q ≫ f) ((isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq)
    · intro d
      exact (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) (ULift.up d)).property
    · intro y hy
      refine st.isZero_of_unique_from_kappaCompact h y fun x hx ↦ ?_
      let a : (A : SSet.{u + 1}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
      obtain ⟨t, ⟨e⟩⟩ := ess.mem_essImage (mk a)
      obtain ⟨⟨d⟩, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective t
      let i := (SSet.mapHomotopyCategory A.ι).mapIso e
      exact ⟨@Equiv.unique _ _ (hy d).some (Iso.homCongr i.symm (Iso.refl (mk y)))⟩
  · rintro ⟨D, hD, closed, j, ff, pres, hc, gen⟩
    obtain ⟨F, hF, _⟩ := st.exists_indEquivalence_of_detectsZero loc col closed j ff pres hc gen
    exact isKappaCompactlyGeneratedQuasicategory_iff_isIndKappaAccessible.2
      ⟨fun {_} h p ↦ col h p, hk, D, hD, F, hF⟩

end HigherAlgebra.Stable
