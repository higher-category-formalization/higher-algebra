module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative

/-!
# Vertices of edges and triangles

An edge of a simplicial set `X` is classified by a map `Δ[1] ⟶ X`, and a triangle by a map
`Δ[2] ⟶ X`. We compute the values of these maps at the vertices.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- The map that classifies an edge sends the vertex `0` to the source. -/
theorem edge_app_zero (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
      X.δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) :=
    SSet.stdSimplex.yonedaEquiv_δ_comp _ _
  rwa [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply, e.src_eq] at h

/-- The map that classifies an edge sends the vertex `1` to the target. -/
theorem edge_app_one (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
      X.δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) :=
    SSet.stdSimplex.yonedaEquiv_δ_comp _ _
  rwa [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply, e.tgt_eq] at h

/-- Every map `Δ[1] ⟶ X` classifies an edge between its values at the vertices. -/
theorem exists_edge_eq (m : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ e : SSet.Edge (m.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      (m.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)), SSet.yonedaEquiv.symm e.edge = m := by
  refine ⟨.mk (SSet.yonedaEquiv m) ?_ ?_, Equiv.symm_apply_apply _ _⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]

variable {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z}

private theorem triangle_app (T : SSet.Edge.CompStruct e f g) (j i : Fin 3) (k : Fin 2)
    (hj : i.succAbove (k.succAbove 0) = j) : (SSet.yonedaEquiv.symm T.simplex).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm j) = X.δ k (X.δ i T.simplex) := by
  have h := SSet.yonedaEquiv_comp (SSet.stdSimplex.δ k ≫ SSet.stdSimplex.δ i)
    (SSet.yonedaEquiv.symm T.simplex)
  rw [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply] at h
  rw [h, ← hj]
  refine congrArg _ (SSet.stdSimplex.obj₀Equiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The map that classifies a triangle sends the vertex `0` to the source of the first edge. -/
theorem triangle_app_zero (T : SSet.Edge.CompStruct e f g) :
    (SSet.yonedaEquiv.symm T.simplex).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x :=
  (triangle_app T 0 2 1 rfl).trans (by rw [T.d₂, e.src_eq])

/-- The map that classifies a triangle sends the vertex `1` to the target of the first edge. -/
theorem triangle_app_one (T : SSet.Edge.CompStruct e f g) :
    (SSet.yonedaEquiv.symm T.simplex).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y :=
  (triangle_app T 1 2 0 rfl).trans (by rw [T.d₂, e.tgt_eq])

/-- The map that classifies a triangle sends the vertex `2` to the target of the last edge. -/
theorem triangle_app_two (T : SSet.Edge.CompStruct e f g) :
    (SSet.yonedaEquiv.symm T.simplex).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 2) = z :=
  (triangle_app T 2 1 0 rfl).trans (by rw [T.d₁, g.tgt_eq])

end HigherAlgebra.Quasicategories
