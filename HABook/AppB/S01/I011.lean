module

public import HASpec.AppB.S01.I011
import HigherAlgebra.CategoricalPattern.OuterHornMarking

public section

open HigherAlgebra HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u w

namespace HABook

/-- Higher Algebra, Lemma B.1.11. Over a distinguished triangle, marking edge 12
after edges 01 and 02 is pattern-anodyne. -/
theorem patternAnodyneMarkedOuterHorn : HASpec.PatternAnodyneMarkedOuterHorn.{u, w} := by
  unfold HASpec.PatternAnodyneMarkedOuterHorn
  intro _ S MS T A K p hp _ _ _ _ _ _ _ _ _ G hG b ht hb X Y i hi
  have hp : IsCategoricalPattern S MS T K p := hp
  obtain rfl : G = patternAnodyneGenerators MS T p := by
    ext _ _ j
    exact (hG j).trans (((patternAnodyneGenerators_iff j).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl).symm)
  obtain ⟨_, he⟩ := (MarkedOver.exists_arrow_mk_eq_cell_iff i
    (markSubcomplexToSharp Λ[2, 0]) b).2 hi
  change patternAnodyne MS T p i
  rw [← (patternAnodyne MS T p).arrow_mk_mem_toSet_iff, he]
  exact MarkedOver.patternAnodyne_markSubcomplexToSharp_horn_two_zero hp b ht hb

end HABook
