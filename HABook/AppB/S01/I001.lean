module

public import HASpec.AppB.S01.I001
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne

public section

universe u

namespace HABook

/-- Higher Algebra, Definition B.1.1. The seven families are the generators of the pattern-anodyne
maps, and these maps are the least weakly saturated class that contains the generators. -/
theorem categoricalPatternAnodyne : HASpec.categoricalPatternAnodyne.{u} := by
  unfold HASpec.categoricalPatternAnodyne
  intro _ S MS T A K p hp
  have hp : HigherAlgebra.IsCategoricalPattern S MS T K p := hp
  exact ⟨HigherAlgebra.patternAnodyneGenerators MS T p,
    fun _ _ i ↦ (HigherAlgebra.patternAnodyneGenerators_iff i).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [HigherAlgebra.stdSimplexInitialEdge_eq]; rfl) .rfl,
    HigherAlgebra.isLeast_patternAnodyne hp.const_mem⟩

end HABook
