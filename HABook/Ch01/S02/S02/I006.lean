module

public import HASpec.Ch01.S02.S02.I006
import HigherAlgebra.GappedObjects.IntegerIndices
import HigherAlgebra.GappedObjects.SpectralObject
import HigherAlgebra.Stable.HeartHomological
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Triangulated.ShiftOfEquivalence

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Construction 1.2.2.6. The shifts exist and are the powers of the suspension
functor, the boundary maps are unique, the long sequences are exact, and there is exactly one
differential between two objects on a page. All this comes from the spectral object of `X`. -/
theorem spectralSequencePages : HASpec.spectralSequencePages.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs hD T
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  have := hC.isEquivalence_mapHomotopyCategory_suspension hs
  refine ⟨Triangulated.exists_hasShift_shiftFunctor_one_iso (mapHomotopyCategory (suspension s)),
    ?_⟩
  intro below above heart Pi₀ _ ι A _ _ π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting X
    hX Boundary
  have hπ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  replace hX : IsGapped X := (isGapped_iff_forall_int X).2 hX
  have hB {i j k : ULift.{max w v} ℤ} (hij : i ≤ j) (hjk : j ≤ k) (θ) :
      Boundary ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ θ ↔ IsBoundary s X hij hjk θ := by
    refine Iff.trans ⟨?_, fun h ↦ ⟨_, _, _, hij, hjk, rfl, rfl, h⟩⟩
      (isBoundary_iff_exists_homotopy_int s hij hjk).symm
    rintro ⟨i', j', k', _, _, ha, hb, h⟩
    cases ha
    cases hb
    exact h
  refine ⟨fun t ht n ↦ ?_, ?_, fun θ hθ ↦ ?_⟩
  · exact hC.nonempty_shiftFunctor_iso hs (isLoopSection_iff.2
      ⟨ht.1, fun x ↦ ⟨(ht.2 x).1, (ht.2 x).2.1, (ht.2 x).2.2⟩⟩) ι n
  · rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨j', k⟩, hjk⟩ (rfl : j = j')
    exact (existsUnique_congr fun θ ↦ hB hij hjk θ).2 (hX.existsUnique_isBoundary hs hij hjk)
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  have hd {i j k : ULift.{max w v} ℤ} (hij : i ≤ j) (hjk : j ≤ k) :=
    (hB hij hjk _).1 (hθ ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)
  let Y := (hX.spectralObject hs H θ hd).homology (heartFunctor π₀ e)
  let u : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  refine ⟨fun i j k hij hjk n ↦ ?_, ?_⟩
  · have key := hX.homology_spectralObject_connecting hs H hd (u.monotone hij) (u.monotone hjk) rfl
      (heartFunctor π₀ e) (-n) (-(n - 1)) (by omega)
    rw [Abelian.SpectralObject.connecting_rfl] at key
    refine (congrArg (fun f ↦ (ComposableArrows.mk₄ _ _ f _).Exact) key).mp ?_
    let f := homOfLE (u.monotone hij)
    let g := homOfLE (u.monotone hjk)
    exact ComposableArrows.exact_of_δ₀ (Y.exact₂ f g _ rfl _).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀ (Y.exact₃ f g _ rfl _ _ (by omega)).exact_toComposableArrows
        (Y.exact₁ f g _ rfl _ _ (by omega)).exact_toComposableArrows)
  · intro source target transition E Differential r hr p q p' q' hp hq
    have key := Y.existsUnique_isImageDifferential u hr hp hq
    exact (existsUnique_congr fun d ↦ hX.isImageDifferential_iff hs H hd _ u hr hp hq).1 key

end HABook
