module

public import HASpec.AppA.S08.I017
import HigherAlgebra.Recollements.StabilityCriterion

public section

open HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.17, compared with the criterion for a recollement with
chosen reflections. -/
theorem stableRecollement : HASpec.stableRecollement.{u} := by
  intro C _ P₀ P₁ h L₀ hL₀
  obtain ⟨_, L₁, h'⟩ := IsRecollement.exists_isRecollementWith h
  exact IsRecollementWith.isStable_iff ⟨h, hL₀, h'.isLeftAdjoint_right⟩

end HABook
