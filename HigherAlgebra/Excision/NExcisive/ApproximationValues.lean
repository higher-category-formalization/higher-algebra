module

public import HigherAlgebra.Excision.NExcisive.ApproximationTower
import HigherAlgebra.Excision.NExcisive.FunctorCubes
import HigherToposTheory.Chapter5.FactorizationHelpers

/-!
# The values of an excisive approximation

The functors in an approximation tower are built from the first one by limits of Cartesian cubes and
by a sequential colimit. So a property of objects that is stable under these constructions passes
from the values of the first functor to the values of the colimit of the tower
(`IsApproximationTower.value_mem`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C D : SSet.{u}} {J : nerve (Set S) ⟶ (ihom C).obj C} [D.Quasicategory]

/-- Let `R` be a property of objects that is stable under equivalences, and such that the value of a
Cartesian cube at the empty set has it if the other values do. If the values of the source of an
approximation step have the property, then so do the values of its target. -/
theorem IsApproximationStep.value_mem [Finite S] (hD : AdmitsFiniteLimits D) {R : D _⦋0⦌ → Prop}
    (hR : ∀ {f x y}, IsArrow f x y → IsEquivalenceEdge f → R x → R y)
    (hR' : ∀ Z : nerve (Set S) ⟶ D, IsCartesianCube Z →
      (∀ T : Set S, T.Nonempty → R (Z.app (op ⦋0⦌) (nerveVertex T))) →
        R (Z.app (op ⦋0⦌) (nerveVertex ∅)))
    {F : C ⟶ D} {θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D} (h : IsApproximationStep J F θ)
    {v w : ((ihom C).obj D) _⦋0⦌} (hθ : IsArrow θ v w)
    (hF : ∀ c, R (F.app (op ⦋0⦌) c)) (c : C _⦋0⦌) :
    R ((evalAtVertex c D).app (op ⦋0⦌) w) := by
  obtain ⟨Z, η, ⟨hZ, hη, hη'⟩, rfl⟩ := h
  have hZ' := hR' _ (hZ.comp_evalAtVertex hD c) fun T hT ↦ by
    have h := (hη.map (evalAtVertex (nerveVertex T) _)).map (evalAtVertex c D)
    rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at h
    refine hR h ?_ (hF _)
    rw [comp_evalAtVertex]
    exact (isEquivalenceEdge_iff_pointwise _).1 (hη' T hT) c
  have hw : w = Z.app (op ⦋0⦌) (nerveVertex ∅) := by
    have h := hη.map (evalAtVertex (nerveVertex ∅) _)
    rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at h
    exact hθ.2.symm.trans h.2
  rw [hw]
  exact hZ'

/-- Let `R` be a property of objects that is stable under equivalences and sequential colimits, and
such that the value of a Cartesian cube at the empty set has it if the other values do. If the
values of the first functor of an approximation tower have the property, then so do the values of
the colimit. -/
theorem IsApproximationTower.value_mem [Finite S] (hD : AdmitsFiniteLimits D) {R : D _⦋0⦌ → Prop}
    (hR : ∀ {f x y}, IsArrow f x y → IsEquivalenceEdge f → R x → R y)
    (hR' : ∀ Z : nerve (Set S) ⟶ D, IsCartesianCube Z →
      (∀ T : Set S, T.Nonempty → R (Z.app (op ⦋0⦌) (nerveVertex T))) →
        R (Z.app (op ⦋0⦌) (nerveVertex ∅)))
    (hR'' : ∀ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ D, IsColimitDiagram q →
      (∀ i, R ((simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ q).app (op ⦋0⦌) i)) →
        R (colimitConeApex q))
    {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D} (h : IsApproximationTower J X)
    (h₀ : ∀ c, R ((evalAtVertex c D).app (op ⦋0⦌) (X.app (op ⦋0⦌) (nerveVertex (stage 0)))))
    (c : C _⦋0⦌) :
    R ((evalAtVertex c D).app (op ⦋0⦌) (X.app (op ⦋0⦌) (nerveVertex ⊤))) := by
  have hn (n : ℕ) : ∀ c, R ((evalAtVertex c D).app (op ⦋0⦌)
      (X.app (op ⦋0⦌) (nerveVertex (stage n)))) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      refine (h.step n).value_mem hD hR hR' ((isArrow_nerveLEEdge (stage_le_succ n)).map X)
        fun c ↦ ?_
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      exact ih c
  rw [← nerveWithTopIso_app_coneVertex]
  refine hR'' _ (h.isColimitDiagram c) fun i ↦ ?_
  obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective i
  have h' := hn n c
  rw [← nerveWithTopIso_app_diagram] at h'
  exact h'

end HigherAlgebra.Excision
