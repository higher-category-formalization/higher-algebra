module

public import HASpec.Ch01.S04.S02.I012
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.SquareReplacement

open CategoryTheory HigherToposTheory HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero)

universe u

/-- Higher Algebra, Notation 1.4.2.12 (p. 143). Project the comparison of cones
over the image cospan. In the suspension case the replacement square has
the same zero corners, so the target represents the loop object. -/
public theorem HABook.pullbackComparison : HASpec.pullbackComparison.{u} := by
  intro C D _ _ lim F τ q p c π
  refine ⟨squareCone_projection (τ ≫ F), ?_, ?_⟩
  · obtain ⟨s, hs, hlim⟩ := lim _ p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨s, hs⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).mpr ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hlim
  · intro l hl
    refine ⟨exists_limitComparison_edge c hl, limitComparison_eq hl, ?_, ?_, ?_⟩
    · intro l' hl'
      refine ⟨exists_limitComparison_edge l hl', ?_⟩
      intro e i e'
      exact ⟨(isIso_limitComparison_iff hl' i).mpr hl, limitComparison_change hl' e i e'⟩
    · intro e
      refine (isIso_limitComparison_iff hl e).trans ?_
      rw [isInfinityLimit_iff_isLimitDiagram]
      unfold c
      rw [Equiv.apply_symm_apply]
      exact Iff.rfl
    · intro _ _ hz σ
      obtain ⟨pull, _, h00, h10, h01, h11⟩ := squareOfCone_spec (τ ≫ F) l
      refine ⟨pull.mp hl, ⟨?_, ?_⟩, h00, h11⟩
      · exact (congrArg (IsZero D) h10).mpr hz.1
      · exact (congrArg (IsZero D) h01).mpr hz.2
