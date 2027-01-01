module

public import HASpec.AppB.S01.I006
import HABook.AppB.S00.I026
import HigherAlgebra.MarkedSimplicialSet.PatternLifting

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition B.1.6. The library theorem describes the objects with the extension
property by conditions (1) to (4), by condition (6), and by the extension of coCartesian sections
from `K α` to its cone. By Proposition B.0.26 the last condition is condition (5). -/
theorem categoricalPatternLifting : HASpec.categoricalPatternLifting.{u} := by
  unfold HASpec.categoricalPatternLifting
  intro _ _ _ _ _ _ S MS T A K p hp _ _ _ _ _ _ _ _ _ G hG _ X
  have hp : HigherAlgebra.IsCategoricalPattern S MS T K p := hp
  obtain rfl : G = HigherAlgebra.patternAnodyneGenerators MS T p := by
    ext _ _ i
    exact (hG i).trans (((HigherAlgebra.patternAnodyneGenerators_iff i).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [HigherAlgebra.stdSimplexInitialEdge_eq]; rfl)
          .rfl).symm)
  have key (h : HigherAlgebra.HasCocartesianMarking MS T X.obj) :=
    (fiberedObjectsByLimits S MS T A K p hp X.obj X.property h).2
  refine (HigherAlgebra.isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).trans ?_
  exact ⟨fun ⟨h, hl, he⟩ ↦ ⟨h, (key h hl).1.2 he, hl⟩,
    fun ⟨h, hc, hl⟩ ↦ ⟨h, hl, (key h hl).1.1 hc⟩⟩

end HABook
