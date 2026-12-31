module

public import HASpec.Ch01.S04.S02.I018
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Spectra.Defs
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsFinal)
universe u

/-- Higher Algebra, Remark 1.4.2.18 (p. 146). The pointing of a reduced
excisive functor is determined up to contractible choice by its value at
the initial object. The forgetful map is therefore a trivial Kan fibration
and in particular an equivalence. -/
public theorem HABook.spectrumObjectsForgetPoint : HASpec.spectrumObjectsForgetPoint.{u} := by
  intro C _ lim
  have ht : ∃ t, IsFinal C t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr lim)
  have hp : AdmitsPullbacks C := fun p ↦ lim _ p
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨f, hf, h⟩ := exists_trivialKanFibration_reducedExcisiveFunctors
    isPointed_pointedFiniteSpaces ht hp
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact ⟨f, hf, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalence_of_rlp_monomorphisms h)⟩
