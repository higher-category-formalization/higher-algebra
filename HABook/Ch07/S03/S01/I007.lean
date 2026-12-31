module

public import HASpec.Ch07.S03.S01.I007
import HigherAlgebra.Presentable.StableEnvelopeExistence

public section

open CategoryTheory HigherAlgebra.Presentable HigherAlgebra.Quasicategory

universe u

namespace HABook

/-- Higher Algebra, Proposition 7.3.1.7. Every presentable fibration `p` of ∞-categories has a
stable envelope `u`. For every presentable fibration `q` over the same base with stable fibers,
composition with `u` is a trivial Kan fibration between the cores of the ∞-categories of functors
over the base that preserve Cartesian edges and have left adjoints on the fibers. Every stable
envelope of `p` factors strictly through `u` by a categorical equivalence. -/
theorem stableEnvelopeExistence : HASpec.stableEnvelopeExistence.{u} := by
  intro C D _ _ p hp
  obtain ⟨C', hC', u, hu, h, h'⟩ := exists_isStableEnvelopeOfFibration hp
  refine ⟨C', hC', u, hu, fun E _ q hq hqs ↦ ?_, h'⟩
  have key := h E q hq hqs
  unfold rightAdjointsOver mapsOverInclusion at key
  rw [mapsOverSubcomplex_isFiberwiseRightAdjoint_eq,
    mapsOverSubcomplex_isFiberwiseRightAdjoint_eq] at key
  exact key

end HABook
