module

public import HASpec.AppB.S02.I003
import HABook.AppB.S01.I014
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
import HigherToposTheory.Chapter3.MarkedMappingPushouts
import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathObject
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit

open CategoryTheory HomotopicalAlgebra HigherAlgebra HigherToposTheory
open HigherToposTheory.MarkedSSet HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u w

namespace HABook

/-- The inclusion of the pattern slice is a left adjoint, so the marked-slice
mapping-space pullback applies to the given pushout. -/
private theorem patternMappingPullback {S : SSet.{u}} {M : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    (hM : ∀ s : S _⦋0⦌, SSet.const s ∈ M)
    {X Y X' Y' : MarkedOver M} {f : X ⟶ Y} {i : X ⟶ X'} {j : Y ⟶ Y'} {f' : X' ⟶ Y'}
    (h : IsPushout f i j f') (Z : MarkedOver M) :
    IsPullback (sharpMapOverPrecomp f'.hom Z.obj) (sharpMapOverPrecomp j.hom Z.obj)
      (sharpMapOverPrecomp i.hom Z.obj) (sharpMapOverPrecomp f.hom Z.obj) := by
  have := (MarkedOver.restrictMarkingAdjunction hM).isLeftAdjoint
  exact (isPullback_sharpMapOverPrecomp_of_isPushout (h.map (markedEdgesIn M).ι) Z.obj).flip

/-- Higher Algebra B.2.3. Pattern equivalences are stable under pushout along
cofibrations. On sharp mapping spaces the new restriction is the base change
of a homotopy equivalence of Kan complexes along a Kan fibration. -/
public theorem patternEquivalencePushout : HASpec.PatternEquivalencePushout.{u, w} := by
  unfold HASpec.PatternEquivalencePushout
  intro S M T A K p hp equiv X Y X' Y' f i j f' sq hi hj hf Z hZ
  have hp' : IsCategoricalPattern S M T K p := hp
  have pb := patternMappingPullback hp'.const_mem sq Z
  obtain ⟨hiFib, hX', hX, _⟩ := categoricalPatternMappingFibration S M T A K p hp X X' i
    ((MarkedSSet.cofibrations_iff _).2 hi) Z hZ
  obtain ⟨_, hY', hY, _⟩ := categoricalPatternMappingFibration S M T A K p hp Y Y' j
    ((MarkedSSet.cofibrations_iff _).2 hj) Z hZ
  let := kanQuillenModelCategory.{u}
  have : WeakEquivalence (sharpMapOverPrecomp f.hom Z.obj) :=
    (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).2 (hf Z hZ)
  exact (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (weakEquivalence_of_isPullback_of_fibrant pb)

end HABook
