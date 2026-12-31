module

public import HASpec.Ch01.S02.S04.I011
import HigherAlgebra.Stable.HeartHomological
import HigherAlgebra.Stable.SemisimplicialColimits

/-!
# Semisimplicial objects with exact rows

The colimit exists because the t-structure is left complete. The homotopy objects are those given
by the library theorem on semisimplicial objects whose unnormalized complexes are exact in positive
degrees.
-/

open CategoryTheory HigherToposTheory
open HigherAlgebra HigherAlgebra.Pointed HigherAlgebra.SemiSimplicial HigherAlgebra.Stable

universe v w

public theorem HABook.leftCompleteExactColimit : HASpec.leftCompleteExactColimit.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs hD T below above heart Pi₀ _ ι A _ _
    π₀ e hπ he c π face d
  obtain ⟨τle, τge, hle, hge, hπ⟩ := hπ
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  refine ⟨fun M n ↦ differential_comp_differential M n, ?_⟩
  intro K hQ X hX hK
  refine ⟨h.exists_isColimitOf hC hQ hX, fun W hW ↦ ⟨h.left_of_isColimitOf hC hX hW,
    fun a ha q _ ↦ ?_⟩⟩
  exact isIso_cokernel_desc_of_exactAt.{v, w} hC h hπ hs H hX hK hW ha q
