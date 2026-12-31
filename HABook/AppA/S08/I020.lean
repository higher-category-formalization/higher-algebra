module

public import HASpec.AppA.S08.I020
import HigherAlgebra.Recollements.Stable

public section

open CategoryTheory HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.20, compared with the criterion for recollements of stable
quasicategories. -/
theorem stableRecollementCriterion : HASpec.stableRecollementCriterion.{u} := by
  intro C _ P₀ hC hP _ _
  refine ⟨(exists_isRecollement_iff hC hP).symm, fun P₁ h ↦ ?_⟩
  funext Y
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  exact propext (IsRecollement.prop_right_iff hC h y)

end HABook
