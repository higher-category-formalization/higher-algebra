module

public import HASpec.Ch01.S01.S02.I008
import HigherAlgebra.Pointed.NerveSuspension
import HigherAlgebra.Pointed.SuspensionLoopAdjunction

public section

open CategoryTheory HigherAlgebra.Pointed HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.2.8. The adjunction holds for every choice of sections. The nerve of
a category of vector spaces shows that the two functors need not be inverse to one another. -/
theorem suspensionLoopAdjunction : HASpec.suspensionLoopAdjunction.{u} := by
  refine ⟨fun C _ _ s t hs ht => isQuasicategoryLeftAdjoint_suspension_loopFunctor
    (isSuspensionSection_iff.2 ⟨hs.1, fun x => ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩)
    (isLoopSection_iff.2 ⟨ht.1, fun x => ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩), ?_⟩
  obtain ⟨C, hC, s, t, h, hs, ht, hst⟩ := exists_not_categoricalEquivalences_suspension.{u}
  have hs := isSuspensionSection_iff.1 hs
  have ht := isLoopSection_iff.1 ht
  refine ⟨C, hC, s, t, h, ⟨hs.1, fun x => ⟨⟨(hs.2 x).1, (hs.2 x).2.1⟩, (hs.2 x).2.2⟩⟩,
    ⟨ht.1, fun x => ⟨⟨(ht.2 x).1, (ht.2 x).2.1⟩, (ht.2 x).2.2⟩⟩, fun k => hst ?_⟩
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 k.1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 k.2⟩

end HABook
