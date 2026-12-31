module

public import HASpec.Ch02.S01.S02.I022
import HigherAlgebra.Operad.OperadFibrationCriterion

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.2.22. The criterion and the characterization of inert edges
use only condition (1) on the source ∞-operad. -/
theorem operadFibrationCriterion : HASpec.operadFibrationCriterion.{u} := by
  intro X Y _ _ p q hp _ F hF h
  exact ⟨isOperadFibration_iff_inertLifts (p := p) (q := q) (F := F) hp.1 hF,
    fun hf ↦ IsOperadFibration.isInertEdge_iff (p := p) (q := q) (F := F) hf⟩

end HABook
