module

public import HigherAlgebra.FinitePointed.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Inert–active factorizations of finite pointed maps
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- Every finite pointed map factors as an inert map followed by an active map.
The middle object indexes the ordinary inputs that survive, so inputs with the
same ordinary image still give distinct elements. -/
theorem exists_inert_active (X Z : FinitePointed.{u}) (f : X ⟶ Z) :
    ∃ (Y : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z),
      (∀ j : ULift.{u} (Fin Y.arity),
        ∃! x : Option (ULift.{u} (Fin X.arity)), i.toFun x = some j) ∧
      a.toFun ⁻¹' {none} = {none} ∧ i ≫ a = f := by
  let S := {x : ULift.{u} (Fin X.arity) // f.toFun (some x) ≠ none}
  let Y : FinitePointed.{u} := .obj (Fintype.card S)
  let e : S ≃ ULift.{u} (Fin Y.arity) := (Fintype.equivFin S).trans Equiv.ulift.symm
  let encode (x : ULift.{u} (Fin X.arity)) :=
    if h : f.toFun (some x) ≠ none then some (e ⟨x, h⟩) else none
  let i : X ⟶ Y := ⟨(·.bind encode), rfl⟩
  let a : Y ⟶ Z := ⟨fun y ↦ f.toFun (y.map fun j ↦ (e.symm j).val), f.map_point⟩
  refine ⟨Y, i, a, ?_, ?_, ?_⟩
  · intro j
    refine ⟨some (e.symm j).val, ?_, ?_⟩
    · change encode _ = some j
      simp [encode, (e.symm j).property]
    · rintro (_ | x) hx
      · cases hx
      change encode x = some j at hx
      unfold encode at hx
      split at hx
      · exact congrArg (fun s : S ↦ some s.val) (e.eq_symm_apply.mpr (Option.some.inj hx))
      · cases hx
  · ext y
    cases y with
    | none => exact iff_of_true f.map_point rfl
    | some j => exact iff_of_false (e.symm j).property (Option.some_ne_none j)
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some x =>
      change f.toFun ((encode x).map fun j ↦ (e.symm j).val) = f.toFun (some x)
      by_cases h : f.toFun (some x) ≠ none
      · simp [encode, h]
      · rw [show encode x = none by simp [encode, h]]
        exact f.map_point.trans (not_ne_iff.mp h).symm

end HigherAlgebra.FinitePointed
