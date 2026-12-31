module

public import HASpec.Ch01.S02.S02.I008
import HigherAlgebra.GappedObjects.IntegerIndices
import HigherAlgebra.GappedObjects.SpectralObject
import HigherAlgebra.Stable.HeartHomological

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Remark 1.2.2.8. The shifted boundary maps between the objects `X (n - 1, n)`
have zero composites, and the first page is obtained from this complex by the functors `π q`. -/
theorem firstPageComplex : HASpec.firstPageComplex.{v, w} := by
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
  let G := heartFunctor π₀ e
  let Z := hX.spectralObject hs H θ hd
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  intro source target transition E Differential ZeroMap K dK
  have hK {n₁ n₂ : ℤ} (hn : n₂ = n₁ - 1) : Z.gradedDifferential n hn = dK hn :=
    congrArg (fun f ↦ (CategoryTheory.shiftFunctor C.HomotopyCategory (-n₁)).map f ≫ _)
      (hX.spectralObject_connecting hs H hd _ _ _)
  refine ⟨fun n₁ n₂ n₃ hn hn' ↦ ?_, fun q x y z f g σ hσ hf hg ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hC.1
    exact ⟨z, 0, 0, hz, (congrArg₂ (· ≫ ·) (hK hn) (hK hn')).symm.trans
      ((Z.gradedDifferential_comp n hn hn').trans Limits.zero_comp.symm)⟩
  · have hσ : RepresentsCofiberSequence σ f g := ⟨hσ, hf, hg⟩
    obtain ⟨k, hk, -⟩ := hσ.existsUnique_isBoundaryMap (hs.isSuspensionSquare x).toIsZeroSquare
    let := Functor.ShiftSequence.tautological G ℤ
    exact (G.homologySequence_exact₂ _ ((H _ _ _ f g k).1 ⟨σ, hσ, hk⟩)
      (-q)).exact_toComposableArrows
  · obtain ⟨κ, h₁, h₂⟩ := Z.exists_firstPageIso n G q
    refine ⟨κ, h₁, fun p p' hp d hd' ↦ ?_⟩
    rw [← hK hp]
    exact h₂ p p' hp _ d <|
      (hX.isImageDifferential_iff hs H hd G n le_rfl hp (q' := q) (by omega)).2 hd'

end HABook
