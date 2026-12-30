module

public import HASpec.Ch02.S02.S05.I002
import HigherAlgebra.FinitePointed.SmashLaws

public section

open CategoryTheory HigherAlgebra.FinitePointed

universe u

namespace HABook

/-- Higher Algebra, Remark 2.2.5.2. The strict functor laws give the monoid laws on
each chain by precomposition. Reindexing chains preserves the unit and product. -/
theorem strictSmashSimplicialMonoid : HASpec.strictSmashSimplicialMonoid.{u} := by
  intro F h ha
  obtain rfl := smashFunctor_eq F h ha
  obtain ⟨hassoc, hl, hr⟩ := smashFunctor_strict.{u}
  refine ⟨hassoc, hl, hr, ?_, ?_, ?_⟩
  · intro n x y z
    exact congrArg (fun G ↦ (x.prod' y).prod' z ⋙ G) hassoc
  · intro n x
    exact ⟨congrArg (fun G ↦ x ⋙ G) hl, congrArg (fun G ↦ x ⋙ G) hr⟩
  · intro m n θ
    exact ⟨rfl, fun _ _ ↦ rfl⟩

end HABook
