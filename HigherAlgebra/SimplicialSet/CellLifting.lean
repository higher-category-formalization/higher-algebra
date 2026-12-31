module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Lifting one cell at a time

A simplicial set `K` is built from the empty simplicial set by attaching one cell for each
nondegenerate simplex. A map therefore lifts against `∅ ⟶ K` if it lifts against the boundary
inclusions in the dimensions of these cells. All cells of `∂Δ[n]` have dimension less than `n`.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-- A map that lifts against the boundary inclusions of the cells of `K` lifts against the inclusion
of the empty simplicial set into `K`. -/
theorem hasLiftingProperty_bot_ι_of_cells {K X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ c : (relativeCellComplex K).Cells, HasLiftingProperty (boundary c.j).ι p) :
    HasLiftingProperty (⊥ : K.Subcomplex).ι p := by
  let P := (MorphismProperty.ofHoms fun _ : Unit ↦ p).llp
  have hK := (relativeCellComplex K).transfiniteCompositionOfShape' (I := P) (by
    rintro c _ _ _ ⟨⟨⟩⟩
    exact h c)
  exact P.transfiniteCompositionsOfShape_le ℕ _ ⟨hK.ofLE
    (MorphismProperty.pushouts_le_iff.mpr (MorphismProperty.coproducts_le_iff.mpr le_rfl))⟩ p
      (MorphismProperty.ofHoms.mk ())

/-- Every cell of the boundary of an `n`-simplex has dimension less than `n`. -/
theorem dim_cell_boundary_lt {n : ℕ} (c : (relativeCellComplex (boundary.{u} n)).Cells) :
    c.j < n :=
  (boundary.{u} n : SSet.{u}).dim_lt_of_nonDegenerate ⟨c.k.simplex, c.k.nonDegenerate⟩ n

end HigherAlgebra.SimplicialSet
