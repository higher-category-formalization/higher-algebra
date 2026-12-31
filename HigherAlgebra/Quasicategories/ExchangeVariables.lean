module

public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherAlgebra.Quasicategories.PrecompositionFamilies

/-!
# Exchange of the variables of a functor

A map `A ⟶ Fun(B, D)` is the same as a map `B ⟶ Fun(A, D)` (`swapFamily`). The map `functorSwapHom`
from `Fun(A, Fun(B, D))` to `Fun(B, Fun(A, D))` also exchanges the variables of a functor. We show
that the two constructions agree at the vertices.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
  HigherToposTheory
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom swapTensor
  uncurry_uncurry_comp_functorSwapHom)
open HigherToposTheory.SliceClassification (swapFamily)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A B D : SSet.{u}}

/-- The map `functorSwapHom` sends a functor to the functor with exchanged variables. -/
theorem functorSwapHom_app (F : A ⟶ (ihom B).obj D) :
    (functorSwapHom A B D).app (op ⦋0⦌) (functionSpaceVertexEquiv A _ F) =
      functionSpaceVertexEquiv B _ (swapFamily F) := by
  rw [← yonedaEquiv_curry_fst, ← yonedaEquiv_curry_fst]
  refine (yonedaEquiv_comp _ _).symm.trans (congrArg _ (uncurry_injective (uncurry_injective ?_)))
  rw [uncurry_uncurry_comp_functorSwapHom, uncurry_curry, uncurry_natural_left, uncurry_curry,
    uncurry_natural_left, swapFamily, uncurry_curry]
  rfl

end HigherAlgebra.Quasicategories
