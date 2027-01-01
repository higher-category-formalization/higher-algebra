module

public import HASpec.AppB.S02.I002
import HABook.AppB.S01.I014
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet HigherAlgebra
open LeanFormalizations.Quasicategories (hasSimplicialHomotopyInverse_of_rlp_monomorphisms)
open scoped Simplicial

universe u w

namespace HABook

/-- Higher Algebra, Example B.2.2. By B.1.14, restriction along a pattern-anodyne
map is a trivial Kan fibration for every fibered target. -/
public theorem patternAnodyneIsEquivalence :
    HASpec.patternAnodyneIsEquivalence.{u, w} := by
  unfold HASpec.patternAnodyneIsEquivalence
  intro S M T A K p hp _ _ _ _ _ _ _ _ _ G hG X Y f ha Z hZ
  -- Identify the seven families with the library generators to obtain a cofibration.
  have hgen : G = patternAnodyneGenerators M T p := by
    ext _ _ i
    exact (hG i).trans ((patternAnodyneGenerators_iff i).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl).symm
  have hpattern : IsCategoricalPattern S M T K p := hp
  have hpa : patternAnodyne M T p f := by
    unfold patternAnodyne
    rwa [← hgen]
  have hmono := patternAnodyne_le_cofibrations hpattern.const_mem f hpa
  have hf : MarkedSSet.cofibrations f.hom.left := (MarkedSSet.cofibrations_iff _).2 hmono
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  apply (categoricalPatternMappingFibration S M T A K p hp X Y f hf Z hZ).2.2.2
  change weakSaturation.{u} _ f
  refine weakSaturation_le (G := G) (W := weakSaturation.{u} _) ?_ f ha
  exact fun _ _ i hi ↦ le_weakSaturation _ _ ((hG i).1 hi)

end HABook
