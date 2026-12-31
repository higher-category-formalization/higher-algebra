module

public import HASpec.Ch02.S03.S02.I001
import HigherAlgebra.Operad.Generalized.Basic
import HigherAlgebra.Quasicategory.NerveFiber

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.3.2.1. -/
theorem generalizedInfinityOperad : HASpec.generalizedInfinityOperad.{u} :=
  ⟨HigherAlgebra.Operad.isGeneralizedOperad_id, fun _ _ _ h ↦
    ⟨HigherAlgebra.Operad.IsGeneralizedOperad.isCategoricalFibration h,
      HigherAlgebra.Quasicategory.quasicategory_nerveFiber _⟩⟩

end HABook
