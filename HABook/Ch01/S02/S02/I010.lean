module

public import HASpec.Ch01.S02.S02.I010
import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
import HigherAlgebra.GappedObjects.FilteredObjects
import HigherAlgebra.Stable.HeartHomological

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Stable
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Remark 1.2.2.10. The restriction of gapped objects to the pairs `(⊥, n)` is a
trivial Kan fibration, so the space of extensions is contractible. The comparison between two
extensions gives an isomorphism between the spectral objects, and hence exactly one isomorphism
between the spectral sequences. -/
theorem filteredSpectralSequenceUnique : HASpec.filteredSpectralSequenceUnique.{v, w} := by
  intro C _ (hC : IsStable C) X
  let f : ULift.{max w v} ℤ →o WithBot (ULift.{max w v} ℤ) :=
    ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩
  refine ⟨fun n g hg ↦ exists_lift_pairsFromBot hC ∂Δ[n].ι g _ hg, ?_,
    fun Y Y' (hY : IsExtension X Y) (hY' : IsExtension X Y') ↦ hY.existsUnique_isComparison hC hY',
    fun Y Y' (hY : IsExtension X Y) (hY' : IsExtension X Y') θ (h : hY.IsComparison hY' θ) ↦
      h.isIso hC,
    fun Y (hY : IsExtension X Y) ↦ hY.isComparison_id,
    fun Y Y' Y'' (hY : IsExtension X Y) (hY' : IsExtension X Y') (hY'' : IsExtension X Y'') θ θ'
      (h : hY.IsComparison hY' θ) (h' : hY'.IsComparison hY'' θ') ↦ h.comp h', ?_⟩
  · exact exists_gapped_restriction f C
  intro P Q (h : IsTStructure P Q) s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above heart Pi₀ _ ι A _ _
    π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting Boundary source target transition E
    Differential next next' Canonical Associated component Y Y' (hY : IsExtension X Y)
    (hY' : IsExtension X Y') H (hH : hY.IsComparison hY' (natTransHom H)) S u S' u' hS hS'
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  obtain ⟨_, _, _, _, -, HT, hG⟩ :=
    (h.isDoubleTruncation_of_shift_zero hC hle hge hπ).exists_isHomological hC h he hs ι
  have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
  have hf' : IsGapped (OrderedPairs.map f ≫ Y') := hY'.1.map f
  obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
  obtain ⟨d', hd'⟩ := hf'.exists_isBoundary hs
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  let G := heartFunctor π₀ e
  replace hS := (hf.isAssociated_iff hs HT hd G (hf.exists_homotopy_int_iff hs hd) n
    (S := S) (u := u)).2 hS
  replace hS' := (hf'.isAssociated_iff hs HT hd' G (hf'.exists_homotopy_int_iff hs hd') n
    (S := S') (u := u')).2 hS'
  have := hH.isIso hC
  let θ := natTransWhiskerLeft (OrderedPairs.map f) rfl rfl (natTransHom H)
  have hθ (x) : natTransComponent θ x = natTransComponent (natTransHom H) _ :=
    natTransComponent_whiskerLeft _ _ x
  have : IsIso θ := (isIso_iff_isIso_natTransComponent θ).2 fun x ↦
    hθ x ▸ (isIso_iff_isIso_natTransComponent _).1 this _
  have hc (a) : component H a = natTransComponent θ (nerveEquiv.symm a) :=
    ((hθ _).trans (natTransComponent_natTransHom H _)).symm
  simp only [hc]
  exact hf.existsUnique_iso hs HT hd G n hf' hd' θ hS hS'

end HABook
