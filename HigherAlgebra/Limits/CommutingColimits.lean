module

public import HigherAlgebra.Limits.ColimitFunctors
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Limit cones and colimits of functors

Suppose that the colimits of shape `I` in `C` commute with finite limits. If all the functors in a
diagram of shape `I` send a finite cone to a limit cone, then their colimit has the same property.
-/

public section

open CategoryTheory Opposite MonoidalClosed SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- Let `c` be a finite cone in `A`, and let `q` be a cone on a diagram of functors `A ⟶ C` that is
a colimit cone at every object of `c`. If the functors of the diagram send `c` to limit cones, then
so does the functor at the cone point. -/
theorem ColimitsCommuteWithFiniteLimits.isLimitDiagram_comp {I A C K : SSet.{u}} [K.Finite]
    (h : ColimitsCommuteWithFiniteLimits I C) (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A)
    (q : simplicialJoin I (Δ[0] : SSet.{u}) ⟶ (ihom A).obj C)
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C))
    (hc : ∀ i : I _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) i))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) := by
  have key (v : ((ihom A).obj C) _⦋0⦌) : (functionSpaceVertexEquiv _ C).symm
      (((pre c).app C).app (op ⦋0⦌) v) = c ≫ (functionSpaceVertexEquiv A C).symm v := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv A C).surjective v
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h' := h K (q ≫ (pre c).app C) (fun k ↦ ?_) fun i ↦ ?_
  · have hv : colimitConeApex q = (simplicialJoinInr I (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
      have (v w : (Δ[0] : SSet.{u}) _⦋0⦌) : v = w := stdSimplex.obj₀Equiv.injective (by lia)
      exact congrArg ((simplicialJoinInr I (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌)) (this _ _)
    rw [hv]
    exact (congrArg IsLimitDiagram (key _)).mp h'
  · rw [Category.assoc, SliceClassification.pre_evaluation]
    exact hq k
  · exact (congrArg IsLimitDiagram (key _)).mpr (hc i)

end HigherAlgebra.Limits
