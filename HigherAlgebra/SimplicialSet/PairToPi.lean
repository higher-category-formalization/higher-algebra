module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Binary products as products over a two-element type

This file defines the map `pairToPi` from the binary product `A ⊗ A` to the product of two copies of
`A` over a two-element type, and describes its composite with the exchange of the two factors.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe v

namespace HigherAlgebra

/-- The map from the binary product to the product indexed by a two-element type. -/
@[expose] noncomputable def pairToPi (A : SSet.{v}) : A ⊗ A ⟶ ∏ᶜ fun _ : ULift.{v} (Fin 2) ↦ A :=
  Limits.Pi.lift fun i ↦ Fin.cases (motive := fun _ ↦ (A ⊗ A ⟶ A)) (fst A A) (fun _ ↦ snd A A)
    i.down

/-- The exchange of the two factors sends the pairs `(y, x)` to the pairs `(x, y)`. -/
theorem pairToPi_swap {A : SSet.{v}} (y : A _⦋0⦌) :
    lift (SSet.const y) (𝟙 A) ≫ pairToPi A = lift (𝟙 A) (SSet.const y) ≫ pairToPi A ≫
      Pi.lift fun i ↦ Pi.π (fun _ ↦ A) ⟨(Fin.rev (n := 2) i.down : Fin 2)⟩ := by
  refine Pi.hom_ext _ _ fun ⟨i⟩ ↦ ?_
  fin_cases i <;> simp only [pairToPi, Category.assoc, Limits.Pi.lift_comp_π]
  · exact (CartesianMonoidalCategory.lift_fst _ _).trans
      (CartesianMonoidalCategory.lift_snd _ _).symm
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans
      (CartesianMonoidalCategory.lift_fst _ _).symm

end HigherAlgebra
