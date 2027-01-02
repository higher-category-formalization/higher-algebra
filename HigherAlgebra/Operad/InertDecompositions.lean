module

public import HigherAlgebra.Operad.SmashPattern
-- Reuse the private bijection between the points of a set and the points of the blocks.
import all HigherAlgebra.Operad.Generalized.InertProducts

/-!
# Recognition of decompositions of finite pointed sets

A family of inert maps out of a finite pointed set is a decomposition if each point of the source
is sent to an ordinary point by exactly one of the maps. In particular the projections to the points
form a decomposition.
-/

public section

open CategoryTheory
open HigherAlgebra.FinitePointed (IsInert ρ)

universe u

namespace HigherAlgebra.Operad.SmashPattern

variable {J : Type u} {M : FinitePointed.{u}} {N : J → FinitePointed.{u}} {f : ∀ j, M ⟶ N j}

/-- A family of inert maps is a decomposition if each point of the source is sent to an ordinary
point by exactly one of the maps. -/
theorem decomposition_of_existsUnique (hi : ∀ j, IsInert (f j))
    (h : ∀ m, ∃! j, (f j).toFun (some m) ≠ none) : Decomposition f :=
  ⟨hi, FinitePointed.IsInertPartition.exists_equiv ⟨hi, h⟩⟩

/-- The projections to the points of a finite pointed set form a decomposition. -/
theorem decomposition_ρ (M : FinitePointed.{u}) : Decomposition (ρ M) := by
  refine decomposition_of_existsUnique (FinitePointed.isInert_ρ M) fun m ↦ ⟨m, ?_, fun j hj ↦ ?_⟩
  · change (if some m = some m then _ else none) ≠ none
    simp
  · by_contra hm
    exact hj (ite_eq_right fun h ↦ hm (Option.some.inj h).symm)

end HigherAlgebra.Operad.SmashPattern
