module

public import HASpec.Ch01.S02.S04.I018
import HigherAlgebra.Pointed.TruncatedColimit
import HigherAlgebra.Stable.FiniteLimits

public section

open HigherAlgebra.Pointed HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Corollary 1.2.4.18. Stability is used only for the existence of the colimit. The
other clauses hold in every quasicategory. -/
theorem truncatedColimitShift : HASpec.truncatedColimitShift.{u} := by
  intro C _ hC n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hF _
  refine ⟨exists_isColimitDiagram_truncated (IsStable.admitsFiniteColimits hC) F, fun s hs ↦ ?_,
    ?_, ?_⟩
  · obtain ⟨H, hH, h⟩ :=
      (isSuspensionSection_iff.2 hs).exists_isSuspensionGrid (F.app _ _) n
    exact ⟨H, ⟨hH.isZero, hH.isPushoutSquare⟩, h⟩
  · obtain ⟨ψ, hψ, h⟩ := existsUnique_isFaceMap.{u} n
    exact ⟨ψ, ⟨hψ.app_face, hψ.app_conePoint⟩, fun ψ' h' ↦ h ψ' ⟨h'.1, h'.2⟩⟩
  · rintro ψ ⟨h₁, h₂⟩ c rfl hc H ⟨h₃, h₄⟩ g
    exact exists_homotopy_truncatedColimit ⟨h₃, h₄⟩ ⟨h₁, h₂⟩ hc hF rfl g

end HABook
