module

public import HASpec.Ch01.S04.S02.I022
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsFinal)

universe u

/-- Higher Algebra, Proposition 1.4.2.22 (p. 147). For a pointed quasicategory `C`
admitting finite colimits and a quasicategory `D` admitting finite limits,
postcomposition with `Ω^∞ : Sp(D) → D` (evaluation at a pointed 0-sphere `S⁰`)
induces a categorical equivalence `Exc_*(C, Sp(D)) → Exc_*(C, D)`. -/
public theorem HABook.excisiveSpectrumObjects :
    HASpec.excisiveSpectrumObjects.{u} := by
  intro C D _ _ hC hCol hLim s0 hs0
  obtain ⟨σ, hi, ha, hb, hpo, hr⟩ := hs0
  have hc : AdmitsPushouts C := fun p => hCol _ p
  have ht : ∃ t, IsFinal D t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).mpr hLim)
  have hp : AdmitsPullbacks D := fun p => hLim _ p
  exact exists_categoricalEquivalence_reducedExcisive_spectrumObjects hC hc ht hp
    (isZeroSphere_of_isPushoutSquare σ hi ha hb hpo hr)
