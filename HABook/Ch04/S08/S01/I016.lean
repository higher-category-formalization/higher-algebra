module

public import HASpec.Ch04.S08.S01.I016
import HigherAlgebra.Presentable.RightAdjointsFromOpposite

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 4.8.1.16. -/
theorem presentableRightAdjointsFromOpposite :
    HASpec.presentableRightAdjointsFromOpposite.{u} :=
  fun _ _ _ _ hC hD ↦ HigherAlgebra.Presentable.isPresentableQuasicategory_funRight_op hC hD

end HABook
