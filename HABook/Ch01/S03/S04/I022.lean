module

public import HASpec.Ch01.S03.S04.I022
import HigherAlgebra.ModelCategory.UnderlyingPresentable

public section

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.4.22: the underlying `∞`-category of a combinatorial model
category is presentable. -/
theorem combinatorialModelUnderlyingPresentable :
    HASpec.combinatorialModelUnderlyingPresentable.{w, v, u} :=
  fun _ _ _ hA _ _ _ hL ↦ HigherAlgebra.isPresentableQuasicategory_of_isLocalizationAt hA hL

end HABook
