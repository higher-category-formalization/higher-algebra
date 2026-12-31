module

public import HASpec.Ch02.S02.S05.I006
import HigherAlgebra.Operad.TensorProductExistence

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.2.5.6. Every pair of ∞-operads admits a tensor product. -/
theorem existsOperadTensorProduct : HASpec.existsOperadTensorProduct.{u} := by
  intro F h action
  dsimp only
  intro P Q _ _ p q _ _
  exact exists_operadTensorProduct F (isInert_map_of_smash F h action) p q

end HABook
