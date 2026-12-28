module

public import HigherAlgebra.FinitePointed.Defs

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- The distinguished projection onto the coordinate `i` is inert. -/
theorem inertRho (n : ℕ) (i : ULift.{u} (Fin n)) (ρ : obj.{u} n ⟶ obj 1)
    (hρ : ∀ j, ρ.toFun (some j) = if j = i then some ⟨0⟩ else none) :
    ∀ k : ULift.{u} (Fin 1), ∃! x : Option (ULift.{u} (Fin n)), ρ.toFun x = some k := by
  intro k
  refine ⟨some i, ?_, ?_⟩
  · simpa only [hρ, ↓reduceIte] using congrArg some (Subsingleton.elim (⟨0⟩ : ULift.{u} (Fin 1)) k)
  · rintro (_ | j) hx
    · exact False.elim (Option.some_ne_none k (hx.symm.trans ρ.map_point))
    · by_cases h : j = i
      · exact congrArg some h
      · simp [hρ, h] at hx

/-- Every isomorphism of finite pointed sets is inert. -/
theorem inertOfIso (X Y : FinitePointed.{u}) (e : X ≅ Y) :
    ∀ i : ULift.{u} (Fin Y.arity),
      ∃! x : Option (ULift.{u} (Fin X.arity)), e.hom.toFun x = some i := by
  have left : Function.LeftInverse e.inv.toFun e.hom.toFun :=
    fun x => congrArg (fun f : X ⟶ X => f.toFun x) e.hom_inv_id
  have right : Function.RightInverse e.inv.toFun e.hom.toFun :=
    fun y => congrArg (fun f : Y ⟶ Y => f.toFun y) e.inv_hom_id
  exact fun i => Function.Bijective.existsUnique ⟨left.injective, right.surjective⟩ (some i)

/-- Inert maps of finite pointed sets are closed under composition. -/
theorem inertComp (X Y Z : FinitePointed.{u}) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ i : ULift.{u} (Fin Y.arity),
      ∃! x : Option (ULift.{u} (Fin X.arity)), f.toFun x = some i)
    (hg : ∀ i : ULift.{u} (Fin Z.arity),
      ∃! y : Option (ULift.{u} (Fin Y.arity)), g.toFun y = some i) :
    ∀ i : ULift.{u} (Fin Z.arity),
      ∃! x : Option (ULift.{u} (Fin X.arity)), (f ≫ g).toFun x = some i := by
  intro i
  obtain ⟨_ | j, hj, unique⟩ := hg i
  · exact False.elim (Option.some_ne_none i (hj.symm.trans g.map_point))
  obtain ⟨x, hx, unique'⟩ := hf j
  exact ⟨x, (congrArg g.toFun hx).trans hj, fun y hy => unique' y (unique (f.toFun y) hy)⟩

end HigherAlgebra.FinitePointed
