module

public import HASpec.Ch02.S02.S05.I007
import HigherAlgebra.Operad.PreoperadMonoidalModel

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.2.5.7. The marked product over lexicographic smash makes
the ∞-operadic model category of ∞-preoperads a monoidal model category. -/
theorem preoperadMonoidalModelCategory : HASpec.preoperadMonoidalModelCategory.{u} := by
  intro F h action M hC hW
  exact exists_preoperad_monoidalModelCategory F h action M hC hW

end HABook
