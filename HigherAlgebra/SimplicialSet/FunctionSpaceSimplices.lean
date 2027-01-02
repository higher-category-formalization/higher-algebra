module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Simplices of function spaces

A simplex `φ` of a function space `(ihom B).obj Z` gives a map `φ.app m f` for each operator `f`.
This file computes these maps for the precomposition with a map `g : A ⟶ B` (`pre_app_app`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet

universe v

namespace HigherAlgebra

variable {n m : SimplexCategoryᵒᵖ}

/-- Equal maps of simplicial sets have equal values. -/
theorem app_congr {A B : SSet.{v}} {f g : A ⟶ B} (h : f = g) (x : A.obj m) :
    f.app m x = g.app m x := by rw [h]

/-- The values of the precomposition with `g`. -/
theorem pre_app_app {A B Z : SSet.{v}} (g : A ⟶ B) (φ : ((ihom B).obj Z).obj n)
    (f : n ⟶ m) (x : A.obj m) :
    (((pre g).app Z).app n φ).app m f x = φ.app m f (g.app m x) := by
  have h := app_congr (id_tensor_pre_app_comp_ev g Z) (m := m) (x, ((ihom B).obj Z).map f φ)
  have h₂ := NatTrans.naturality_apply ((pre g).app Z) f φ
  have h₃ : (((pre g).app Z).app n φ).app m (f ≫ 𝟙 m) x = φ.app m (f ≫ 𝟙 m) (g.app m x) :=
    (congrArg (fun ψ : ((ihom A).obj Z).obj m ↦ ψ.app m (𝟙 m) x) h₂).symm.trans h
  rwa [Category.comp_id] at h₃

end HigherAlgebra
