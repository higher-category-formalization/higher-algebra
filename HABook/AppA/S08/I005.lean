module

public import HASpec.AppA.S08.I005
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategory.ColocalizingEdgeOpposite
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Coreflection

public section

open CategoryTheory CartesianMonoidalCategory HigherToposTheory
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open HigherAlgebra HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Remark A.8.5, compared with the theorems on the coreflection onto the first
class of a recollement. The components of the units and of the counit are the edges `homEdge`. -/
theorem recollementSubcategories : HASpec.recollementSubcategories.{u} := by
  intro C _ P₀ P₁ h L₀ L₁ h₀ h₁ ι₀ ι₁
  have h : IsRecollementWith L₀ L₁ := ⟨h, h₀, h₁⟩
  have := h.isClosedUnderIsomorphisms_left
  have := h.isClosedUnderIsomorphisms_right
  refine ⟨h.prop_left_iff, fun u hu x ↦ ?_, fun hC v hv ↦ ⟨fun x ↦ ⟨?_, fun σ hσ e ↦ ?_⟩, ?_⟩⟩
  · change IsEquivalenceEdge ((lift _ _ ≫ u.h) ≫ L₀) ∧
      (_ → IsEquivalenceEdge ((lift _ _ ≫ u.h) ≫ L₁) ∧ IsEquivalenceEdge (lift _ _ ≫ u.h))
    rw [← homEdge_yoneda]
    exact ⟨Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu x, fun hx ↦
      ⟨Localization.isEquivalenceEdge_comp_of_isFinal L₁ _ hx
        (h.isFinal_of_prop _ (Quasicategory.prop_fullSubcategory (L₀.app _ x))),
      h.isEquivalenceEdge_homEdge_of_isFinal hu hx⟩⟩
  · change IsEquivalenceEdge ((lift _ _ ≫ v.h) ≫ L₁)
    rw [← homEdge_yoneda]
    exact Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hv x
  · have ha := h.prop_left_of_isFiberSequence hv hσ (e.trans (homEdge_yoneda v x).symm)
    exact ⟨(h.prop_left_iff _).1 ha, ha⟩
  · obtain ⟨R, ε, hR, hε⟩ := h.exists_rightAdjoint hC hv
    refine ⟨R, ε, hR, fun x ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · exact (hε x).1.isIso_homotopyHomPostcompose (homEdge_yoneda ε x).symm hy
    · obtain ⟨σ, hσ, ht, hr⟩ := (hε x).2
      exact ⟨σ, hσ, ht.trans (homEdge_yoneda ε x), hr.trans (homEdge_yoneda v x)⟩

end HABook
