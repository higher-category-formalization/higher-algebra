module

public import HigherAlgebra.Recollements.Basic
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Transport of recollements along an equivalence

Let `F : C ⟶ D` be an equivalence of quasicategories. We show that `D` is a recollement of the full
subcategories on two classes `P₀` and `P₁` if and only if `C` is a recollement of the full
subcategories on their inverse images: `isRecollement_iff_of_categoricalEquivalences`.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
  {P₀ P₁ P : ObjectProperty D.HomotopyCategory} {Q₀ Q₁ Q : ObjectProperty C.HomotopyCategory}

section

variable [P.IsClosedUnderIsomorphisms] {L : D ⟶ (fullSubcategory D P : SSet.{u})}

/-- The localization of `C` that corresponds to the reflection `L` of `D`. -/
private abbrev transported (F : C ⟶ D) (G : D ⟶ C) (L : D ⟶ (fullSubcategory D P : SSet.{u})) :
    C ⟶ C :=
  (F ≫ L) ≫ (fullSubcategory D P).ι ≫ G

omit [P.IsClosedUnderIsomorphisms] in
private theorem isLocalizationEndofunctor_transported
    (hG : SSet.categoricalEquivalences G) (hFG : IsQuasicategoryLeftAdjoint F G)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory D P).ι) :
    IsLocalizationEndofunctor (transported F G L) := by
  have : (fullSubcategory D P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  exact ⟨_, this, _, _, isQuasicategoryLeftAdjoint_comp _ _ _ _ hFG hL,
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι P)
      (categoricalEquivalences.fullyFaithful hG),
    .refl _⟩

private theorem essentialImageProperty_transported (hGF : AreHomotopic (G ≫ F) (𝟙 D))
    (hFG : AreHomotopic (F ≫ G) (𝟙 C)) (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory D P).ι)
    (hQ : ∀ x : C _⦋0⦌, Q (mk x) ↔ P (mk (F.app (op ⦋0⦌) x))) :
    essentialImageProperty (transported F G L) = Q := by
  ext x
  induction x using SSet.HomotopyCategory.rec with | mk x => ?_
  rw [hQ]
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    induction y using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨i⟩ := hGF.iso_app_zero ((L ≫ (fullSubcategory D P).ι).app (op ⦋0⦌) (F.app (op ⦋0⦌) y))
    exact P.prop_of_iso (i.symm ≪≫ (SSet.mapHomotopyCategory F).mapIso e)
      (Quasicategory.prop_fullSubcategory (L.app _ (F.app _ y)))
  · intro hx
    obtain ⟨i⟩ := hFG.iso_app_zero x
    obtain ⟨j⟩ := Localization.nonempty_iso_of_isQuasicategoryLeftAdjoint hL hx
    exact ⟨mk x, ⟨(SSet.mapHomotopyCategory G).mapIso j.symm ≪≫ i⟩⟩

end

/-- The inverse image of a recollement under an equivalence of quasicategories is a recollement. -/
theorem IsRecollement.of_categoricalEquivalences (hF : SSet.categoricalEquivalences F)
    (h : IsRecollement D P₀ P₁) (h₀ : ∀ x : C _⦋0⦌, Q₀ (mk x) ↔ P₀ (mk (F.app (op ⦋0⦌) x)))
    (h₁ : ∀ x : C _⦋0⦌, Q₁ (mk x) ↔ P₁ (mk (F.app (op ⦋0⦌) x))) : IsRecollement C Q₀ Q₁ := by
  obtain ⟨hD, ⟨_, _⟩, L₀, L₁, ⟨hL₀, hL₁⟩, ⟨hl₀, hl₁⟩, hz, hc⟩ := h
  obtain ⟨G, hG, hadj, hadj'⟩ := categoricalEquivalences.exists_inverse_adjunctions hF
  have hGF := hadj.areHomotopic_counit (categoricalEquivalences.fullyFaithful hG)
  have hFG := hadj'.areHomotopic_counit (categoricalEquivalences.fullyFaithful hF)
  have hl {P : ObjectProperty D.HomotopyCategory} {L : D ⟶ (fullSubcategory D P : SSet.{u})}
      (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory D P).ι)
      (hl : PreservesFiniteLimitDiagrams L) :
      PreservesFiniteLimitDiagrams (transported F G L) := fun K _ c hc => by
    have := (isLimitDiagram_comp_iff_of_categoricalEquivalences hG _).2
      (hL.isLimitDiagram_comp _ (hl K _
        ((isLimitDiagram_comp_iff_of_categoricalEquivalences hF c).2 hc)))
    simpa only [Category.assoc] using this
  have hc' {P : ObjectProperty D.HomotopyCategory} {L : D ⟶ (fullSubcategory D P : SSet.{u})}
      (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : IsEquivalenceEdge (f ≫ transported F G L)) :
      IsEquivalenceEdge ((f ≫ F) ≫ L) := by
    have : (fullSubcategory D P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
    have hff := SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι P)
      (categoricalEquivalences.fullyFaithful hG)
    rw [Category.assoc]
    exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful hff _).1 (by rwa [Category.assoc])
  rw [← essentialImageProperty_transported hGF hFG hL₀ h₀,
    ← essentialImageProperty_transported hGF hFG hL₁ h₁]
  refine (isRecollement_essentialImage_iff
    ((LeftExactInfinityCategories.admitsFiniteLimits_iff_of_categoricalEquivalences hF).2 hD)
    (isLocalizationEndofunctor_transported hG hadj hL₀)
    (isLocalizationEndofunctor_transported hG hadj hL₁)).2
    ⟨⟨hl hL₀ hl₀, hl hL₁ hl₁⟩, fun x => ?_, fun f hf₀ hf₁ => ?_⟩
  · refine (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hG _).1 (hz _ ?_)
    obtain ⟨i⟩ := hGF.iso_app_zero ((L₀ ≫ (fullSubcategory D P₀).ι).app (op ⦋0⦌) (F.app (op ⦋0⦌) x))
    exact P₀.prop_of_iso i.symm (Quasicategory.prop_fullSubcategory (L₀.app _ (F.app _ x)))
  · exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful
      (categoricalEquivalences.fullyFaithful hF) f).1 (hc _ (hc' f hf₀) (hc' f hf₁))

/-- Let `F : C ⟶ D` be an equivalence of quasicategories. Then `C` is a recollement of the full
subcategories on the inverse images of two classes of objects of `D` if and only if `D` is a
recollement of the full subcategories on the two classes. -/
theorem isRecollement_iff_of_categoricalEquivalences [P₀.IsClosedUnderIsomorphisms]
    [P₁.IsClosedUnderIsomorphisms] (hF : SSet.categoricalEquivalences F)
    (h₀ : ∀ x : C _⦋0⦌, Q₀ (mk x) ↔ P₀ (mk (F.app (op ⦋0⦌) x)))
    (h₁ : ∀ x : C _⦋0⦌, Q₁ (mk x) ↔ P₁ (mk (F.app (op ⦋0⦌) x))) :
    IsRecollement C Q₀ Q₁ ↔ IsRecollement D P₀ P₁ := by
  refine ⟨fun h => ?_, fun h => h.of_categoricalEquivalences hF h₀ h₁⟩
  obtain ⟨G, hG, hadj, -⟩ := categoricalEquivalences.exists_inverse_adjunctions hF
  have e := (hadj.areHomotopic_counit (categoricalEquivalences.fullyFaithful hG)).iso_app_zero
  exact h.of_categoricalEquivalences hG
    (fun y => ((h₀ _).trans (P₀.prop_iff_of_iso (e y).some)).symm)
    (fun y => ((h₁ _).trans (P₁.prop_iff_of_iso (e y).some)).symm)

end HigherAlgebra.Recollements
