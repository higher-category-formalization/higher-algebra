module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension

/-!
# The constant cylinder on an edge

An edge of a simplicial set `S` gives the cylinder `Z ⊗ Δ[1] ⟶ S` that is constant in `Z`. We
compute its two ends.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {S : SSet.{u}} {s t : S _⦋0⦌}

/-- The constant cylinder on an edge starts at the source of the edge. -/
@[reassoc]
theorem ι₀_snd_edge (f : Edge s t) (Z : SSet.{u}) :
    ι₀ ≫ snd Z (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const s :=
  (ι₀_snd_assoc _ _).trans (const_zero_comp_edge f Z)

/-- The constant cylinder on an edge ends at the target of the edge. -/
@[reassoc]
theorem ι₁_snd_edge (f : Edge s t) (Z : SSet.{u}) :
    ι₁ ≫ snd Z (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const t :=
  (ι₁_snd_assoc _ _).trans (const_one_comp_edge f Z)

end HigherAlgebra.Quasicategory
