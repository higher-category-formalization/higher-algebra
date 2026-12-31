module

public import HASpec.Ch01.S02.S02.I009
import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
import HigherAlgebra.GappedObjects.FilteredObjects
import HigherAlgebra.Stable.HeartHomological

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Definition 1.2.2.9. A filtered object `X` extends to a gapped object `Y` on the
integers with a least element. The restriction of `Y` to the integers is a gapped object. The
spectral sequence is the one of the homology of its spectral object. -/
theorem filteredObjectSpectralSequence : HASpec.filteredObjectSpectralSequence.{v, w} := by
  intro C _ (hC : IsStable C)
  let f : ULift.{max w v} ℤ →o WithBot (ULift.{max w v} ℤ) :=
    ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩
  refine ⟨exists_isExtension hC, fun X Y (hY : IsExtension X Y) ↦ ?_⟩
  have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
  refine ⟨hf, fun n ↦ ?_, fun m n h ↦ ⟨?_, hY.squareTopEdge_cornerSquare h, ?_⟩, ?_⟩
  · exact congrArg (fun F : nerve _ ⟶ C ↦ F.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩)) hY.2
  · exact (isGapped_iff_isCofiberSequence Y).1 hY.1 _ _ _ bot_le (f.monotone h)
  · exact cornerSquare_app Y bot_le (f.monotone h) 1 1
  intro P Q (h : IsTStructure P Q) s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above heart Pi₀ _ ι A _ _
    π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting Boundary source target transition E
    Differential next next' Canonical Associated
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  obtain ⟨_, _, _, _, -, H, hG⟩ :=
    (h.isDoubleTruncation_of_shift_zero hC hle hge hπ).exists_isHomological hC h he hs ι
  obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  let Z := (hf.spectralObject hs H d hd).homology (heartFunctor π₀ e)
  obtain ⟨S, u, hS⟩ := Z.exists_isAssociated n
  exact ⟨⟨S, u, (hf.isAssociated_iff hs H hd _ (hf.exists_homotopy_int_iff hs hd) n).1 hS⟩,
    Z.isIso_factorThruImage_transition_one n⟩

end HABook
