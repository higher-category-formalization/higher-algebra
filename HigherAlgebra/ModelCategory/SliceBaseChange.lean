module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Quillen adjunctions between slices of a model category

Let `f : S ⟶ T` be a morphism of a model category. Composition with `f` and base change along `f`
form a Quillen adjunction between the slices over `S` and `T`
(`isQuillenAdjunction_mapPullbackAdj`). Suppose that the base change of `f` along every fibration to
`T` is a weak equivalence. Then this adjunction is a Quillen equivalence
(`isEquivalence_leftDerived_mapPullbackAdj`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits
open HigherToposTheory (IsQuillenAdjunction)

universe v u

namespace HigherAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C] {S T : C} (f : S ⟶ T)

attribute [local instance] ModelCategory.over

/-- Composition with `f` is a left Quillen functor between the slices. Its right adjoint is base
change along `f`. -/
theorem isQuillenAdjunction_mapPullbackAdj : IsQuillenAdjunction (Over.mapPullbackAdj f) where
  map_cofibration _ _ i hi := by
    rw [← cofibration_iff, cofibrations_over_iff] at hi ⊢
    exact hi
  map_trivialCofibration _ _ i hi := by
    rw [mem_trivialCofibrations_iff, cofibrations_over_iff, weakEquivalences_over_iff] at hi ⊢
    exact hi

/-- If the base change of `f` along every fibration is a weak equivalence, then the adjunction of
composition with `f` and base change along `f` is a Quillen equivalence of the slices. -/
theorem isEquivalence_leftDerived_mapPullbackAdj
    (h : ∀ (Y : C) (p : Y ⟶ T), Fibration p → WeakEquivalence (pullback.fst p f)) :
    (isQuillenAdjunction_mapPullbackAdj f).leftDerived.IsEquivalence := by
  refine (IsQuillenAdjunction.left_isEquivalence_iff_criterion _).2 fun X Y _ _ g ↦ ?_
  have hY : Fibration Y.hom :=
    (fibrations_over_iff _ (Over.homMk Y.hom (Category.comp_id _) : Y ⟶ Over.mk (𝟙 _))).1
      ((isFibrant_iff_of_isTerminal _ Over.mkIdTerminal).1 inferInstance)
  have := h Y.left Y.hom hY
  have e : (((Over.mapPullbackAdj f).homEquiv X Y).symm g).left =
      g.left ≫ pullback.fst Y.hom f := by
    simp [Over.mapPullbackAdj]
  rw [weakEquivalences_over_iff, weakEquivalences_over_iff, e]
  exact (weakEquivalence_postcomp_iff _ _).symm

end HigherAlgebra
