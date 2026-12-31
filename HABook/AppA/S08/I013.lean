module

public import HASpec.AppA.S08.I013
import HigherAlgebra.Recollements.ExtensionByZero

public section

open HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.13, compared with the theorem on the left adjoint of the second
reflection of a recollement. -/
theorem recollementExtensionByZero : HASpec.recollementExtensionByZero.{u} := by
  intro C _ P₀ P₁ h hz L₁ h₁
  have h : IsRecollement C P₀ P₁ := h
  obtain ⟨L₀, _, h'⟩ := h.exists_isRecollementWith
  exact IsRecollementWith.exists_leftAdjoint_and_isFullyFaithful
    ⟨h, h'.isLeftAdjoint_left, h₁⟩ hz

end HABook
