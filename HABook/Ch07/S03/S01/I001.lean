module

public import HASpec.Ch07.S03.S01.I001
import HigherAlgebra.Presentable.StableEnvelope

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 7.3.1.1 and Remark 7.3.1.2. For a presentable ∞-category `C`, the
projection `p : C ⟶ Δ[0]` is a presentable fibration, and a functor `u : C' ⟶ C` from a
quasicategory `C'` is a stable envelope of `C` if and only if it is a stable envelope of `p`. -/
theorem stableEnvelope : HASpec.stableEnvelope.{u} := by
  intro C _ hC
  exact ⟨(HigherToposTheory.PresentableFibrations.isPresentableFibration_toPoint_iff C).2 hC,
    fun C' _ u ↦
      HigherAlgebra.Presentable.isStableEnvelope_iff_isStableEnvelopeOfFibration_toPoint u⟩

end HABook
