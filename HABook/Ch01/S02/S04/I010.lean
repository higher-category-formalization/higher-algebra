module

public import HASpec.Ch01.S02.S04.I010
import HABook.Ch01.S02.S04.I004
import HigherAlgebra.FilteredObjects.FirstPageDifferentials
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartHomological
import HigherAlgebra.Stable.SemisimplicialColimits
import HigherAlgebra.Stable.SemisimplicialHeartColimits

/-!
# Semisimplicial objects of the heart

The colimit exists because the t-structure is left complete. The identification of the first page
comes from the theorem on simplicial objects. It gives isomorphisms from the homotopy objects of the
layers to the normalized complex, which are compatible with the boundary maps. The library theorem
then identifies the homotopy objects of the colimit with the homology of the unnormalized complex.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.FilteredObjects HigherAlgebra.GappedObjects HigherAlgebra.Nerve
open HigherAlgebra.Pointed HigherAlgebra.SemiSimplicial HigherAlgebra.Stable
open scoped Simplicial

universe v w

/-- The condition on `ψ` determines it. -/
private theorem existsUnique_iso_and {A : Type*} [Category* A] {E M K : A} (Θ : E ≅ M) {κ : K ⟶ M}
    (hκ : IsIso κ) {p : (E ≅ K) → Prop} (hp : p (Θ ≪≫ (asIso κ).symm)) :
    ∃! ψ : E ≅ K, ψ.inv ≫ Θ.hom = κ ∧ p ψ := by
  refine ⟨_, ⟨by simp, hp⟩, fun ψ hψ ↦ Iso.ext ?_⟩
  rw [← Iso.inv_eq_inv, ← cancel_mono Θ.hom, hψ.1]
  simp

public theorem HABook.semisimplicialHeartColimit : HASpec.semisimplicialHeartColimit.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above
    heart Pi₀ _ ι A _ _ π₀ e hπ he c π connecting Boundary source target
    transition E Differential next next' Canonical Associated Data normalized first Identification
    face d
  obtain ⟨h4F, h4D, h4Y, h4⟩ := HABook.simplicialObjectSpectralSequence.{v, w} C hC
  obtain ⟨-, h6, -⟩ := h4 P Q h s hs ι A π₀ e hπ he
  obtain ⟨τle, τge, hle, hge, hπ⟩ := hπ
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  refine ⟨fun M n ↦ differential_comp_differential M n, ?_⟩
  intro K hQ X hX H'
  refine ⟨h.exists_isColimitOf hC hQ fun n ↦ (hX n).1, fun W hW ↦ ?_⟩
  have hP := h.left_of_isColimitOf hC (fun n ↦ (hX n).1) hW
  refine ⟨hP, fun n hn ↦ hπ.isZero_heartFunctor (e := e) hC h hs ι hn
    ((shift_zero hC h.1).symm ▸ hP), h6 0,
    exists_freeSimplicialObject (IsStable.admitsFiniteColimits hC) X, fun L hL ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨F, hF⟩ := h4F (smallNerveMap fullInclusion.op ≫ L)
    obtain ⟨D, hD⟩ := h4D _ F hF
    obtain ⟨G, hG⟩ := h4Y D
    exact ⟨F, G, hF, D, hD, hG⟩
  · exact exists_augmentation hL.2 W (hL.1.trans hW.1.symm)
  · intro F G hG R hR
    refine ⟨IsAssociated.exists_isCompatible_of_augmented hG.1
      (V := smallNerveMap (WithInitial.map fullInclusion).op ≫ R) (by rw [← hR.1]; rfl),
      fun d' hd' Θ hΘ n a leg ha hleg ↦ ?_⟩
    obtain ⟨rfl, hL⟩ := hL
    obtain ⟨hR, rfl⟩ := hR
    replace hG : IsFilteredBy (smallNerveMap fullInclusion.op ≫ L) F G := hG
    obtain ⟨η, hη, hη'⟩ := exists_unit_isIso_normalizedComparison hL
    have : PreservesFiniteCoproducts (heartFunctor π₀ e) := by
      have : (heartFunctor π₀ e).Additive := inferInstance
      infer_instance
    have hκ (q : ℤ) (p : ℕ) :
        IsIso ((normalizedComparison η (homotopyObjectFunctor π₀ e q)).f p) := hη' _ p
    have ha' : IsValue (J := MixedSimplexCategoryᵒᵖ) L (unitArrow n) a := ha
    obtain rfl : a = η.app (op ⦋n⦌ₛ) := ha'.unique (hη n)
    have hGg : IsGapped G := by
      obtain ⟨-, D, -, hV⟩ := hG
      exact hV.1
    obtain ⟨δ, hδ⟩ := hGg.exists_isBoundary hs
    have hf := hGg.map withoutBot
    obtain ⟨δ₁, hδ₁, hδ₂⟩ := IsBoundary.exists_map hδ withoutBot
    let Z := (hf.spectralObject hs H δ₁ hδ₁).homology (heartFunctor π₀ e)
    obtain ⟨S, u, hS⟩ := Z.exists_isAssociated liftInt
    have hS' : Associated (OrderedPairs.map withoutBot ≫ G) S u :=
      (hf.isAssociated_iff hs H hδ₁ _ (hf.exists_homotopy_int_iff hs hδ₁) liftInt).1 hS
    have hfirst (p : ℕ) : IsIso (factorThruImage (Z.transition liftInt 1 le_rfl p 0)) :=
      Z.isIso_factorThruImage_transition_one liftInt p 0
    have hd₁ (p : ℕ) := hGg.map_boundary_comp_of_page_d_comp hs H hδ₁ hδ₂ (heartFunctor π₀ e) 0 hS _
      (Θ _ F G hG) (hΘ.2.1 _ F G hG S u hS') p
    have key := existsUnique_iso_homology_of_heart hC h hπ hs H hL hX hR hW.2 hG hd' hκ hδ
      (fun p ↦ @asIso _ _ _ _ _ (hfirst p) ≪≫ Θ _ F G hG p) hd₁ n rfl hleg
    refine existsUnique_iso_and (Θ _ F G hG n) (hκ 0 n) ?_
    refine (existsUnique_congr fun Φ ↦ exists_congr fun y ↦ and_congr_left' ?_).1 key
    exact iff_of_eq (congrArg (_ = _ ≫ ·) (Category.assoc _ _ _))
