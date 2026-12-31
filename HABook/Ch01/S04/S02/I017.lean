module

public import HASpec.Ch01.S04.S02.I017
import HigherAlgebra.Spectra.Stability
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits

open SSet HigherToposTheory
open HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsFinal)

universe u

/-- Higher Algebra, Corollary 1.4.2.17 (p. 146). If `C` admits finite limits,
its quasicategory of spectrum objects is pointed, admits pullbacks, and has an
invertible intrinsic loop functor, hence is stable. -/
public theorem HABook.stableSpectrumObjects : HASpec.stableSpectrumObjects.{u} := by
  intro C _ lim
  have ht : ∃ t, IsFinal C t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr lim)
  have hp : AdmitsPullbacks C := fun p ↦ lim _ p
  exact isStableQuasicategory_spectrumObjects ht hp
