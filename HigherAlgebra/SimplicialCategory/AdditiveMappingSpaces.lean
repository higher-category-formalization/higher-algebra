module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Preadditive.Basic
import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Mapping spaces of simplicial objects in a preadditive category

The mapping spaces of simplicial objects in a preadditive category are Kan complexes, because they
are the underlying simplicial sets of simplicial groups.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A] (X Y : SimplicialObject A)

/-- The mapping space of two simplicial objects in a preadditive category is a Kan complex. -/
instance kanComplex_simplicialObject_hom : (X ⟶[SSet.{v}] Y).KanComplex := by
  let add (n : SimplexCategoryᵒᵖ) : AddGroup ((X ⟶[SSet.{v}] Y).obj n) :=
    let _ : Add ((X ⟶[SSet.{v}] Y).obj n) := ⟨fun f g =>
      { app := fun c a => f.app c a + g.app c a
        naturality := fun φ a => by
          rw [Preadditive.comp_add, Preadditive.add_comp, f.naturality, g.naturality] }⟩
    let _ : Zero ((X ⟶[SSet.{v}] Y).obj n) := ⟨
      { app := fun c a => 0
        naturality := fun φ a => by rw [zero_comp, comp_zero] }⟩
    let _ : Neg ((X ⟶[SSet.{v}] Y).obj n) := ⟨fun f =>
      { app := fun c a => -f.app c a
        naturality := fun φ a => by
          rw [Preadditive.comp_neg, Preadditive.neg_comp, f.naturality] }⟩
    .ofLeftAxioms (fun _ _ _ => Functor.HomObj.ext (funext₂ fun _ _ => add_assoc _ _ _))
      (fun _ => Functor.HomObj.ext (funext₂ fun _ _ => zero_add _))
      (fun _ => Functor.HomObj.ext (funext₂ fun _ _ => neg_add_cancel _))
  exact SSet.kanComplex_of_map_add (X := (X ⟶[SSet.{v}] Y)) fun f a b => rfl

end HigherAlgebra
