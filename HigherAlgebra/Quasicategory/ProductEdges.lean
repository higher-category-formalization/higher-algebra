module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter1.DegenerateEdgeMaps

/-!
# CoCartesian edges and products

An edge `a : v ⟶ w` of `B` and an edge `b : x ⟶ y` of `K` give the edge `(a, b)` of `B × K`, which
is `a.tensor b` in Mathlib. Similarly, a pair of triangles gives a triangle. In particular `(a, b)`
is a composite of `(a, x)` and `(w, b)`, and also a composite of `(v, b)` and `(a, y)`.

Let `H : B × K ⟶ X` be a map and `p : X ⟶ S` an inner fibration. The two factorizations of `(a, b)`
give cancellation rules for `p`-coCartesian edges: if `H` sends the first factor to a coCartesian
edge, then it sends the second factor to a coCartesian edge if and only if it does so for `(a, b)`
(`isCocartesianEdge_const_lift_iff` and `isCocartesianEdge_lift_const_iff`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge yonedaEquiv_symm_id_edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B K X S : SSet.{u}}

/-- The image of a pair of edges, as a map from `Δ[1]`. -/
theorem symm_tensor_map (H : B ⊗ K ⟶ X) {v w : B _⦋0⦌} (a : Edge v w) {x y : K _⦋0⦌}
    (b : Edge x y) : SSet.yonedaEquiv.symm (Edge.map (X := B ⊗ K) (a.tensor b) H).edge =
      lift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) ≫ H := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine congrArg (H.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

variable {p : X ⟶ S} [S.Quasicategory] [InnerFibration p] (H : B ⊗ K ⟶ X) {v w : B _⦋0⦌}
  (a : Edge v w) {x y : K _⦋0⦌} (b : Edge x y)

/-- If `H` sends `(a, x)` to a coCartesian edge, then it sends `(w, b)` to a coCartesian edge if and
only if it does so for `(a, b)`. -/
theorem isCocartesianEdge_const_lift_iff
    (h : IsCocartesianEdge p (lift (SSet.yonedaEquiv.symm a.edge) (SSet.const x) ≫ H)) :
    IsCocartesianEdge p (lift (SSet.const w) (SSet.yonedaEquiv.symm b.edge) ≫ H) ↔
      IsCocartesianEdge p
        (lift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) ≫ H) := by
  rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map] at h ⊢
  rw [← symm_tensor_map]
  exact isCocartesianEdge_iff_of_compStruct (Edge.CompStruct.map (X := B ⊗ K)
    ((Edge.CompStruct.compId a).tensor (Edge.CompStruct.idComp b)) H) h

/-- If `H` sends `(v, b)` to a coCartesian edge, then it sends `(a, y)` to a coCartesian edge if and
only if it does so for `(a, b)`. -/
theorem isCocartesianEdge_lift_const_iff
    (h : IsCocartesianEdge p (lift (SSet.const v) (SSet.yonedaEquiv.symm b.edge) ≫ H)) :
    IsCocartesianEdge p (lift (SSet.yonedaEquiv.symm a.edge) (SSet.const y) ≫ H) ↔
      IsCocartesianEdge p
        (lift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) ≫ H) := by
  rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map] at h ⊢
  rw [← symm_tensor_map]
  exact isCocartesianEdge_iff_of_compStruct (Edge.CompStruct.map (X := B ⊗ K)
    ((Edge.CompStruct.idComp a).tensor (Edge.CompStruct.compId b)) H) h

end HigherAlgebra.Quasicategory
