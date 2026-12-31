module

public import HASpec.Ch01.S04.S02.I021
import HigherAlgebra.Spectra.StabilityEvaluation

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.4.2.21 (p. 146). For a quasicategory `D`
admitting finite limits, stability is equivalent to the evaluation functor
`Ω∞ : Sp(D) ⟶ D` being an equivalence. -/
theorem stabilityBySpectrumEvaluation : HASpec.stabilityBySpectrumEvaluation.{u} :=
  HigherAlgebra.Spectra.stabilityBySpectrumEvaluation.{u}

end HABook
