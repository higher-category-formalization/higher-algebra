module

public import HASpec.Ch02.S01.S03.I006
import HigherAlgebra.Operad.TrivialOperadAlgebras

public section

universe u

namespace HABook

open CategoryTheory HigherAlgebra.Operad
open HigherAlgebra.FinitePointed (inert)

/-- Higher Algebra, Remark 2.1.3.6. -/
theorem trivialOperadMaps : HASpec.trivialOperadMaps.{u} := by
  refine ⟨inferInstanceAs inert.{u}.IsMultiplicative, mono_trivialOperad, fun O _ r h ↦
    ⟨fun p p' hp hp' ↦ (cancel_mono trivialOperad).1 (hp.1.trans hp'.1.symm), ?_, ?_,
      IsInfinityOperad.exists_trivialKanFibrations_trivialAlgebras h⟩⟩
  · rintro p ⟨rfl, -⟩
    exact ⟨HasInertLifts.isCocartesianFibration h.1, h⟩
  · have sq := IsPullback.of_hasPullback r trivialOperad
    have hT := quasicategory_of_isPullback_trivialOperad sq
    exact ⟨⟨hT, HasInertLifts.isCocartesianFibration_of_isPullback h.1 sq,
      @IsInfinityOperad.of_isPullback_trivialOperad _ _ _ _ _ _ hT h sq⟩,
        HasInertLifts.exists_algebraSubcomplex_iso_of_isPullback h.1 sq⟩

end HABook
