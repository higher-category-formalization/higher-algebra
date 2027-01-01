module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter1.DegenerateEdgeMaps

/-!
# Edges of a product

A pair of edges `a : v ⟶ w` of `B` and `b : x ⟶ y` of `K` is an edge `(a, b)` of `B × K`, and a pair
of triangles is a triangle. In particular `(a, b)` is a composite of `(a, x)` and `(w, b)`, and also
a composite of `(v, b)` and `(a, y)`.

Let `H : B × K ⟶ X` be a map and `p : X ⟶ S` an inner fibration. The two factorizations of `(a, b)`
give cancellation rules for `p`-coCartesian edges: if `H` sends the first factor to a coCartesian
edge, then it sends the second factor to a coCartesian edge if and only if it does so for `(a, b)`
(`isCocartesianEdge_const_lift_iff` and `isCocartesianEdge_lift_const_iff`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge yonedaEquiv_symm_id_edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B K X S : SSet.{u}}

/-- A pair of edges, as an edge of the product. -/
def edgePair {v w : B _⦋0⦌} (a : Edge v w) {x y : K _⦋0⦌} (b : Edge x y) :
    Edge (X := B ⊗ K) (v, x) (w, y) :=
  Edge.mk (X := B ⊗ K) (a.edge, b.edge) (Prod.ext a.src_eq b.src_eq) (Prod.ext a.tgt_eq b.tgt_eq)

/-- A pair of triangles, as a triangle of the product. -/
def compStructPair {v₀ v₁ v₂ : B _⦋0⦌} {a : Edge v₀ v₁} {a' : Edge v₁ v₂} {a'' : Edge v₀ v₂}
    (σ : Edge.CompStruct a a' a'') {x₀ x₁ x₂ : K _⦋0⦌} {b : Edge x₀ x₁} {b' : Edge x₁ x₂}
    {b'' : Edge x₀ x₂} (τ : Edge.CompStruct b b' b'') :
    Edge.CompStruct (edgePair a b) (edgePair a' b') (edgePair a'' b'') :=
  Edge.CompStruct.mk (X := B ⊗ K) (e₀₁ := edgePair a b) (e₁₂ := edgePair a' b')
    (e₀₂ := edgePair a'' b'') (σ.simplex, τ.simplex)
    (Prod.ext σ.d₂ τ.d₂) (Prod.ext σ.d₀ τ.d₀) (Prod.ext σ.d₁ τ.d₁)

/-- The image of a pair of edges, as a map from `Δ[1]`. -/
theorem symm_edgePair_map (H : B ⊗ K ⟶ X) {v w : B _⦋0⦌} (a : Edge v w) {x y : K _⦋0⦌}
    (b : Edge x y) : SSet.yonedaEquiv.symm ((edgePair a b).map H).edge =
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
  rw [← yonedaEquiv_symm_id_edge, ← symm_edgePair_map] at h ⊢
  rw [← symm_edgePair_map]
  exact isCocartesianEdge_iff_of_compStruct ((compStructPair (.compId a) (.idComp b)).map H) h

/-- If `H` sends `(v, b)` to a coCartesian edge, then it sends `(a, y)` to a coCartesian edge if and
only if it does so for `(a, b)`. -/
theorem isCocartesianEdge_lift_const_iff
    (h : IsCocartesianEdge p (lift (SSet.const v) (SSet.yonedaEquiv.symm b.edge) ≫ H)) :
    IsCocartesianEdge p (lift (SSet.yonedaEquiv.symm a.edge) (SSet.const y) ≫ H) ↔
      IsCocartesianEdge p
        (lift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) ≫ H) := by
  rw [← yonedaEquiv_symm_id_edge, ← symm_edgePair_map] at h ⊢
  rw [← symm_edgePair_map]
  exact isCocartesianEdge_iff_of_compStruct ((compStructPair (.idComp a) (.compId b)).map H) h

end HigherAlgebra.Quasicategory
