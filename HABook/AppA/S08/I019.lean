module

public import HASpec.AppA.S08.I019
import HigherAlgebra.Quasicategory.ColocalizingEdgeOpposite
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Coreflection
import HigherAlgebra.Recollements.ExtensionByZero

public section

open CategoryTheory HigherToposTheory
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open HigherAlgebra HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Remark A.8.19, compared with the theorems on the coreflection onto the first
class of a recollement and on the left adjoint of the second reflection. A stable quasicategory is
pointed, and the theorems hold for every recollement of a pointed quasicategory. -/
theorem stableRecollementAdjoints : HASpec.stableRecollementAdjoints.{u} := by
  intro C _ P₀ P₁ hC h L₀ L₁ h₀ h₁ i₀ i₁
  have h : IsRecollementWith L₀ L₁ := ⟨h, h₀, h₁⟩
  obtain ⟨v, hv⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h₁
  obtain ⟨R, -, hR, -⟩ := h.exists_rightAdjoint hC.1 hv
  obtain ⟨z, -, hz⟩ := h.exists_isZero hC.1
  refine ⟨⟨R, hR⟩, h.exists_leftAdjoint_and_isFullyFaithful ⟨z, hz.1⟩, fun v hv ↦ ?_,
    fun u hu ↦ ?_⟩
  · obtain ⟨R, ε, hR, hε⟩ := h.exists_rightAdjoint hC.1 hv
    refine ⟨R, ε, hR, fun x ↦ ⟨fun y ↦ ?_, ?_⟩⟩
    · exact (hε x).1.isIso_homotopyHomPostcompose (homEdge_yoneda ε x).symm
        (Quasicategory.prop_fullSubcategory y)
    · obtain ⟨σ, hσ, ht, hr⟩ := (hε x).2
      exact ⟨σ, hσ, ht.trans (homEdge_yoneda ε x), hr.trans (homEdge_yoneda v x)⟩
  · obtain ⟨J, δ, hJ, -, hδ⟩ := h.exists_leftAdjoint_isFiberSequence hC.1 hu
    refine ⟨J, δ, hJ, fun x ↦ ⟨fun y ↦ ?_, ?_⟩⟩
    · exact (hδ x).1.isIso_homotopyHomPostcompose (homEdge_yoneda δ x).symm
        ⟨SSet.HomotopyCategory.mk y, ⟨Iso.refl _⟩⟩
    · obtain ⟨σ, hσ, ht, hr⟩ := (hδ x).2
      exact ⟨σ, hσ, ht.trans (homEdge_yoneda δ x), hr.trans (homEdge_yoneda u x)⟩

end HABook
