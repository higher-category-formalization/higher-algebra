module

public import HASpec.Ch01.S01.S03.I006
import HigherAlgebra.Stable.IndObjects

public section

universe u v

namespace HABook

/-- Higher Algebra, Proposition 1.1.3.6. The Ind-objects of a small stable quasicategory form a
stable quasicategory, for every regular cardinal. -/
theorem indStable : HASpec.indStable.{u, v} := by
  intro C _ κ hκ hC
  exact ⟨inferInstance, HigherAlgebra.Stable.IsStable.indObjects hC hκ⟩

end HABook
