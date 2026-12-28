module

public import HigherAlgebra.FinitePointed.Defs

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- An inert map induces an injection in the opposite direction on ordinary elements.
The singleton fibers characterize this injection among all functions. -/
theorem inertInjection (X Y : FinitePointed.{u}) (f : X ⟶ Y)
    (h : ∀ i : ULift.{u} (Fin Y.arity),
      ∃! x : Option (ULift.{u} (Fin X.arity)), f.toFun x = some i) :
    ∃ α : ULift.{u} (Fin Y.arity) → ULift.{u} (Fin X.arity), Function.Injective α ∧
      ∀ β : ULift.{u} (Fin Y.arity) → ULift.{u} (Fin X.arity),
        (∀ i, f.toFun ⁻¹' {some i} = {some (β i)}) ↔ β = α := by
  have lift (i : ULift.{u} (Fin Y.arity)) :
      ∃ x : ULift.{u} (Fin X.arity), f.toFun (some x) = some i := by
    obtain ⟨_ | x, hx⟩ := (h i).exists
    · exact False.elim (Option.some_ne_none i (hx.symm.trans f.map_point))
    · exact ⟨x, hx⟩
  choose α hα using lift
  have fiber (i) : f.toFun ⁻¹' {some i} = {some (α i)} := by
    ext x
    change f.toFun x = some i ↔ x = some (α i)
    exact ⟨fun hx => (h i).unique hx (hα i), fun hx => hx.symm ▸ hα i⟩
  refine ⟨α, ?_, fun β => ⟨?_, ?_⟩⟩
  · intro i j hij
    apply Option.some.inj
    rw [← hα i, hij, hα j]
  · intro hβ
    funext i
    exact Option.some.inj (Set.singleton_eq_singleton_iff.mp ((hβ i).symm.trans (fiber i)))
  · rintro rfl
    exact fiber

end HigherAlgebra.FinitePointed
