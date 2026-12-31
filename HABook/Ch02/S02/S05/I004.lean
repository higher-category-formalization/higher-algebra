module

public import HASpec.Ch02.S02.S05.I004
import HigherAlgebra.Operad.PreoperadSmash
import HigherAlgebra.Operad.TensorCoreCriterion

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Remark 2.2.5.4. The space of bifunctors is the largest Kan subcomplex of the
∞-category of bifunctors, a bifunctor exhibits a tensor product if and only if precomposition is a
homotopy equivalence on equivalence cores for every target ∞-operad, and tensor products are unique
up to equivalence of ∞-operads. -/
theorem operadTensorProductCoreCriterion : HASpec.operadTensorProductCoreCriterion.{u} :=
  fun F h action P Q R _ _ _ p q r _ _ hr ↦
    HigherAlgebra.Operad.operadTensorProductCoreCriterion F (isInert_map_of_smash F h action)
      P Q R p q r hr

end HABook
