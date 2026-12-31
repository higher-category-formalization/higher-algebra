module

public import HASpec.Ch02.S02.S05.I001
import HigherAlgebra.FinitePointed.Smash

public section

open HigherAlgebra.FinitePointed

universe u

namespace HABook

/-- Higher Algebra, Notation 2.2.5.1. The smash product multiplies arities and numbers
ordinary pairs in lexicographic order at both ends of each map. -/
theorem lexicographicSmashFunctor : HASpec.lexicographicSmashFunctor.{u} :=
  ⟨smashFunctor, fun _ _ ↦ rfl, fun f g i j ↦ smashFunctor_map_pair f g i j⟩

end HABook
