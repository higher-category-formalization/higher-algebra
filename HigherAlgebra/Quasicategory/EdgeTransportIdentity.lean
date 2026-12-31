module

public import HigherAlgebra.Quasicategory.EdgeTransport
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Transport along a constant edge

The identity of a fiber of an inner fibration is a transport along the constant edge.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The identity of the fiber over `s` is a transport along the constant edge at `s`. -/
theorem isEdgeTransport_id {Y S : SSet.{u}} [S.Quasicategory] (p : Y ⟶ S) [InnerFibration p]
    (s : S _⦋0⦌) : IsEdgeTransport p (Edge.id s) (𝟙 (strictFiber p s))
      (fst _ _ ≫ pullback.fst _ _) where
  ι₀_comp := by rw [ι₀_fst_assoc]
  ι₁_comp := by rw [ι₁_fst_assoc, Category.id_comp]
  comp_eq := by
    rw [Category.assoc, pullback.condition, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  isCocartesianEdge c := by
    rw [lift_fst_assoc, SSet.const_comp]
    exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p _)

/-- Over the nerve of a category, the identity functor is a transport along the edge given by an
identity morphism. -/
theorem isEdgeTransport_edgeMk_id {X : SSet.{u}} {C : Type u} [Category.{u} C] (p : X ⟶ nerve C)
    [InnerFibration p] (c : C) :
    IsEdgeTransport p (nerve.edgeMk (𝟙 c)) (𝟙 _) (fst _ _ ≫ pullback.fst _ _) :=
  nerve.edgeMk_id c ▸ isEdgeTransport_id p _

end HigherAlgebra.Quasicategory
