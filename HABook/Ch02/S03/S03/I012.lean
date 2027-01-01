module

public import HASpec.Ch02.S03.S03.I012
import HigherAlgebra.Operad.InertEdge

open CategoryTheory HigherAlgebra SSet

universe u

/-- Higher Algebra, Remark 2.3.3.12 (September 2017, p. 261).
The source operad supplies the coCartesian lift, and the operad map preserves its inertness. -/
public theorem HABook.generalizedOperadFibrationHasInertLifts :
    HASpec.generalizedOperadFibrationHasInertLifts.{u} := by
  intro C O _ _ q p hC _ f hf _
  obtain ⟨rfl, hmap⟩ := hf
  intro c M N β hc hβ
  obtain ⟨y, e, he, hco⟩ := hC.1 M N β hβ c hc
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_,
    (Operad.symm_edge_comp_eq_nerveEdge_iff e β).2 he, hco, hmap _ ?_⟩
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · exact Operad.isInertEdge_iff.2 ⟨M, N, β, hβ, he, hco⟩
