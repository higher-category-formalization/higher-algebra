module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Vertices of maps between standard simplices

The simplex of `Δ[n]` that classifies a map `Δ[m] ⟶ Δ[n]` lists the values of this map at the
vertices.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-- The value of a map of simplices at a vertex. -/
theorem yonedaEquiv_apply {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (k : Fin (m + 1)) :
    SSet.yonedaEquiv f k = stdSimplex.obj₀Equiv (f.app _ (stdSimplex.obj₀Equiv.symm k)) := by
  have := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv f)
    (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)
  rw [Equiv.symm_apply_apply] at this
  exact congrArg (fun z ↦ stdSimplex.obj₀Equiv z) this.symm

end HigherAlgebra.SimplicialSet
