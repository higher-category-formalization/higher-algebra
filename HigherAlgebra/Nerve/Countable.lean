module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Countable
import Mathlib.Basic.Countable.Basic

/-!
# Nerves of countable categories

A category with countably many objects and countably many morphisms between any two of them has a
nerve with countably many simplices in each dimension.
-/

public section

open CategoryTheory

universe v u

namespace HigherAlgebra.Nerve

/-- The nerve of a countable category has countably many simplices in each dimension. -/
theorem countable_nerve_obj (C : Type u) [Category.{v} C] [CountableCategory C]
    (n : SimplexCategoryᵒᵖ) : Countable ((nerve C).obj n) := by
  classical
  let I := Fin (n.unop.len + 1)
  let φ (F : I ⥤ C) : I → I → Option (Σ x y : C, x ⟶ y) := fun i j ↦
    if h : i ≤ j then some ⟨F.obj i, F.obj j, F.map (homOfLE h)⟩ else none
  have hφ : Function.Injective φ := by
    intro F G h
    have h' (i j : I) (hij : i ≤ j) : (⟨F.obj i, F.obj j, F.map (homOfLE hij)⟩ : Σ x y : C, x ⟶ y) =
        ⟨G.obj i, G.obj j, G.map (homOfLE hij)⟩ := by
      have := congrFun (congrFun h i) j
      simpa only [φ, dite_eq_left hij, Option.some.injEq] using this
    refine Functor.hext (fun i ↦ congrArg Sigma.fst (h' i i le_rfl)) fun i j f ↦ ?_
    have := h' i j (leOfHom f)
    have e : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
    rw [e]
    generalize F.map _ = a at this ⊢
    generalize G.map _ = b at this ⊢
    generalize F.obj i = x at a this ⊢
    generalize F.obj j = y at a this ⊢
    cases this
    rfl
  exact hφ.countable

end HigherAlgebra.Nerve
