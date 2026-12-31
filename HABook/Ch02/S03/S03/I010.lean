module

public import HASpec.Ch02.S03.S03.I010
import HigherAlgebra.Operad.Approximation

open HigherAlgebra.Operad

universe u

/-- Higher Algebra, Lemma 2.3.3.10 (September 2017, pp. 260–261).
The same factorization and the same local projection lifts witness weak approximation. -/
public theorem HABook.approximationImpliesWeakApproximation :
    HASpec.approximationImpliesWeakApproximation.{u} := by
  rintro O hO p hp C hC f ⟨D, hD, i, g, w, hi, hg, h⟩
  exact ⟨D, hD, i, g, w, hi, hg, h.1,
    HasActiveCartesianLifts.hasContractibleInertFactorizations p g hp.1 h.2⟩
