module

public import HigherAlgebra.Presentable.StableEnvelope
public import HigherAlgebra.Spectra.Fiberwise
import HigherAlgebra.Presentable.SpectrumEnvelope
import HigherAlgebra.Spectra.Stability

/-!
# Stable envelopes of presentable fibrations exist

Let `p : X ⟶ S` be a presentable fibration of ∞-categories. We show that the evaluation of the
spectrum objects in the fibers of `p` at a pointed zero-sphere is a stable envelope of `p`. On the
fiber over a vertex `s`, this is the functor `Ω^∞` from the spectrum objects of the fiber of `p`
to the fiber of `p`.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Quasicategory
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {X S : SSet.{u + 1}} {p : X ⟶ S}

/-- On the fibers over a vertex, the evaluation of the spectrum objects in the fibers of `p` at a
zero-sphere is a stable envelope. -/
theorem isStableEnvelope_fiberEval (hp : IsPresentableFibration.{u, u + 1} p)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) (s : S _⦋0⦌) :
    IsStableEnvelope (strictFiber p s) (fiberwiseSpectra.fiberEval p z.1 s) := by
  obtain ⟨e, -, he⟩ := fiberwiseSpectra.exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  have := fiberwiseSpectra.quasicategory_strictFiber hp s
  exact (isStableEnvelope_iff_of_arrowIso e (Iso.refl _)
    ((Category.comp_id _).trans (he z.1).symm)).2
      (isStableEnvelope_omegaInfinity (hp.fiberPresentable s) z)

/-- **Stable envelopes of presentable fibrations exist.** The evaluation of the spectrum objects in
the fibers of a presentable fibration `p` at a zero-sphere is a stable envelope of `p`. -/
theorem isStableEnvelopeOfFibration_eval [X.Quasicategory] [S.Quasicategory]
    (hp : IsPresentableFibration.{u, u + 1} p)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    IsStableEnvelopeOfFibration p (fiberwiseSpectra.eval p z.1) := by
  have key {q : fiberwiseSpectra p ⟶ S} (w : fiberwiseSpectra.eval p z.1 ≫ p = q)
      (hq : IsPresentableFibration.{u, u + 1} q)
      (hc : ∀ e, IsCartesianEdge q e → IsCartesianEdge p (e ≫ fiberwiseSpectra.eval p z.1))
      (hf : ∀ s, IsStableEnvelope (strictFiber p s) (baseChangeMap w (SSet.const s))) :
      IsStableEnvelopeOfFibration p (fiberwiseSpectra.eval p z.1) := by
    subst w
    exact ⟨fiberwiseSubdiagrams.isCategoricalFibration_eval hp.isCartesian
      (fiberwiseSpectra.isClosedUnderCartesianSources hp) z.1, hq, hc, hf⟩
  exact key (fiberwiseSubdiagrams.eval_comp z.1) (fiberwiseSpectra.isPresentableFibration_proj hp)
    (fun _ he ↦ fiberwiseSpectra.isCartesianEdge_comp_eval hp z.1 he)
    fun s ↦ isStableEnvelope_fiberEval hp z s

end HigherAlgebra.Presentable
