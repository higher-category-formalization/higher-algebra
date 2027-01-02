module

public import HigherAlgebra.Operad.InertEdge

/-!
# Lifts of inert maps as maps from the interval

Let `p : X ⟶ N(Fin∗)` be a map with coCartesian lifts of inert maps. We write these lifts as maps
from the interval `Δ[1]` to `X`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- An inert map from the finite pointed set below an object `x` has a coCartesian lift which starts
at `x`. -/
theorem HasInertLifts.exists_edge {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : HasInertLifts p) {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : FinitePointed.IsInert f)
    {x : X _⦋0⦌} (hx : p.app _ x = ComposableArrows.mk₀ M) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e ≫ p = nerveEdge f ∧ IsCocartesianEdge p e := by
  obtain ⟨y, e, he, he'⟩ := hp M N f hf x hx
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, (symm_edge_comp_eq_nerveEdge_iff e f).2 he, he'⟩
  have h := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (1 : Fin 2)
  rw [Equiv.apply_symm_apply, e.src_eq] at h
  exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.injective (by decide))).trans h

end HigherAlgebra.Operad
