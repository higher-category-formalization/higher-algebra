module

public import HASpec.Ch01.S02.S02.I007
import HigherAlgebra.GappedObjects.IntegerIndices
import HigherAlgebra.GappedObjects.SpectralObject
import HigherAlgebra.Stable.HeartHomological

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Proposition 1.2.2.7. The homology of the spectral object of `X` is a spectral
object in `A`. The maps `d r` are the differentials of its homological spectral sequence. -/
theorem spectralSequence : HASpec.spectralSequence.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs hD T below above heart Pi₀ _ ι A _ _
    π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting X hX Boundary θ hθ
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  have hπ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  replace hX : IsGapped X := (isGapped_iff_forall_int X).2 hX
  have hd {i j k : ULift.{max w v} ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
      IsBoundary s X hij hjk (θ ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl) := by
    obtain ⟨i', j', k', _, _, ha, hb, h⟩ := hθ ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl
    cases ha
    cases hb
    exact (isBoundary_iff_exists_homotopy_int s hij hjk).2 h
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  let Y := (hX.spectralObject hs H θ hd).homology (heartFunctor π₀ e)
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  intro source target transition E Differential next next' Canonical d hd'
  have key (r h p q p' q' hp hq) : Y.IsImageDifferential n h hp hq (d r h p q p' q' hp hq) :=
    (hX.isImageDifferential_iff hs H hd _ n h hp hq).2 (hd' r h p q p' q' hp hq)
  refine ⟨fun r h p q p' q' p'' q'' hp hq hp' hq' ↦ (key ..).comp_eq_zero (key ..),
    fun r h p₀ q₀ p q p₁ q₁ hp hq hp' hq' w ↦ ?_, ?_⟩
  · have comm {a b : A} (f : a ⟶ b) : f ≫ (Iso.refl b).hom = (Iso.refl a).hom ≫ f := by simp
    exact Y.existsUnique_isImageHomologyIso n r h p q hp hq hp' hq' (S := .mk _ _ w) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (key ..) (key ..) (comm _) (comm _)
  · obtain ⟨S, u, h₁, h₂⟩ := Y.exists_isAssociated n
    refine ⟨S, u, fun r h p q p' q' hp hq ↦ ?_, h₂⟩
    have := (Y.existsUnique_isImageDifferential n h hp hq).unique (h₁ r h p q p' q' hp hq) (key ..)
    exact (Iso.inv_comp_eq _).1 this

end HABook
