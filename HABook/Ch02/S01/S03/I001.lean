module

public import HASpec.Ch02.S01.S03.I001
import HigherAlgebra.Operad.RelativeAlgebras

public section

open CategoryTheory

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.3.1. -/
theorem relativeAlgebras : HASpec.relativeAlgebras.{u} := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hα hp ↦
    ⟨HigherAlgebra.Operad.IsOperadFibration.quasicategory_relativeAlgebraSubcomplex hp,
      HigherAlgebra.Operad.IsOperadFibration.exists_isCategoricalFibration_isPullback hp hα⟩,
    fun _ _ _ _ _ hα ↦ ?_⟩
  exact ⟨(Category.comp_id _).symm.trans hα.1,
    HigherAlgebra.Operad.relativeAlgebraSubcomplex_id _ _⟩

end HABook
