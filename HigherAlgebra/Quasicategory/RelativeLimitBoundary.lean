module

public import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherAlgebra.Quasicategory.RelativeLimitExtension
-- The criterion with joined boundaries, `of_boundary_lifts`, is private in this file.
import all HigherAlgebra.Quasicategory.FunctorRelativeLimits

/-!
# Limits relative to a map and joins with the boundary of a simplex

Let `p : X ⟶ S` be a map of simplicial sets. We show that a cone `c : K◁ ⟶ X` is a limit diagram
relative to `p` if and only if every lifting problem of `∂Δ[n + 1] ⋆ K ⟶ Δ[n + 1] ⋆ K` against `p`
has a solution, as soon as it restricts to `c` at the last vertex of `∂Δ[n + 1]`.

## Main result

* `isRelativeLimitDiagram_iff_boundary_join`: this description of relative limits.
-/

public section

open CategoryTheory SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S K : SSet.{u}}

/-- A cone `c : K◁ ⟶ X` is a limit diagram relative to `p` if and only if every lifting problem of
`∂Δ[n + 1] ⋆ K ⟶ Δ[n + 1] ⋆ K` against `p` has a solution when its restriction to the join of the
last vertex with `K` is `c`. -/
theorem isRelativeLimitDiagram_iff_boundary_join (p : X ⟶ S) (c : simplicialLeftCone K ⟶ X) :
    IsRelativeLimitDiagram p c ↔ ∀ (n : ℕ) (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ X)
      (b : simplicialJoin Δ[n + 1] K ⟶ S),
      a ≫ p = (simplicialJoinFixedRight K).map ∂Δ[n + 1].ι ≫ b →
      (simplicialJoinFixedRight K).map
        (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1]) ≫ a = c →
      ∃ l : simplicialJoin Δ[n + 1] K ⟶ X,
        (simplicialJoinFixedRight K).map ∂Δ[n + 1].ι ≫ l = a ∧ l ≫ p = b := by
  constructor
  · rintro h n a b hab rfl
    refine exists_extension_join_of_relativeLimit_at_lastVertex ∂Δ[n + 1].ι p b a hab ?_
      (boundaryLastVertex n) ?_ h
    · intro x
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      trivial
    · intro m σ hσ
      obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
      rw [Equiv.apply_symm_apply] at hσ
      have hs : Function.Surjective x := by
        by_contra hs
        exact hσ ⟨⟨x, hs⟩, rfl⟩
      obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
      apply stdSimplex.ext
      intro i
      refine le_antisymm ?_ (Fin.le_last _)
      exact hj.symm.le.trans (stdSimplex.monotone_apply x (Fin.le_last j))
  · exact of_boundary_lifts p c

end HigherAlgebra.Quasicategory
