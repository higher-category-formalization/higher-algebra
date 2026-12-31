module

public import HASpec.Ch04.S07.S04.I013
import HigherAlgebra.Quasicategories.AdjointableSquares

public section

open HigherAlgebra.Quasicategories

universe u

namespace HABook

/-- Higher Algebra, Definition 4.7.4.13. A square of ∞-categories is left or right adjointable if
the adjoints of `G` and `G'` exist and the corresponding composite of unit, given equivalence and
counit is an equivalence. This can be checked on homotopy categories and does not depend on the
chosen adjoints and units. -/
theorem adjointableSquares : HASpec.adjointableSquares.{u} := by
  intro C D C' D' _ _ _ _ G U V G' α h hα
  have hh := isIso_homMk_homEdge α h hα
  have e := homotopyNatIsoOfHomotopy_eq α h hα hh
  refine ⟨leftAdjointable_iff.trans ?_,
    fun _ _ _ _ hη hη' ↦ leftAdjointable_iff_isIso_leftMate hη hη',
    rightAdjointable_iff.trans ?_,
    fun _ _ _ _ hη hη' ↦ rightAdjointable_iff_isIso_rightMate hη hη'⟩
  · rw [homotopySquareIso, ← e]
    exact and_congr_right' (and_congr_right' ⟨fun k ↦ ⟨hh, k⟩, fun ⟨_, k⟩ ↦ k⟩)
  · rw [homotopySquareIso, ← e]
    exact and_congr_right' (and_congr_right' ⟨fun k ↦ ⟨hh, k⟩, fun ⟨_, k⟩ ↦ k⟩)

end HABook
