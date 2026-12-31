module

public import HASpec.Ch01.S04.S04.I005
import HABook.Ch01.S04.S02.I017
import HABook.Ch01.S04.S02.I022
import HABook.Ch01.S04.S04.I004
import HigherAlgebra.Excision.AdjointRestriction
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits

open CategoryTheory HigherToposTheory SSet
open HigherAlgebra.Excision HigherAlgebra.Spectra HigherAlgebra.Stable
open HigherToposTheory.AdjointFunctorCategories

universe u

/-- Higher Algebra, Corollary 1.4.4.5 (p. 157). Precomposition with
suspension induces an equivalence on left adjoints into a presentable
stable quasicategory. -/
public theorem HABook.leftAdjointSpectrumObjects :
    HASpec.leftAdjointSpectrumObjects.{u} := by
  intro C D _ _ hC hD hStableD s hs Ωinf suspInf adj L₁ L₂
  have hPresentableSp := HABook.presentableSpectrumObjects.{u}.2 C hC
  let : (spectrumObjects C : SSet.{u + 1}).Quasicategory := hPresentableSp.1
  have hStable := isStable_iff_isStableQuasicategory.2 hStableD
  have hLim :=
    (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mp
      hC.admitsFiniteLimits
  have hStableSp := isStable_iff_isStableQuasicategory.2
    (HABook.stableSpectrumObjects.{u} C hLim)
  have hExc := HABook.excisiveSpectrumObjects.{u} D C hStable.1 hStable.admitsFiniteColimits
    hLim s hs
  obtain ⟨σ, hi, ha, hb, hp, he⟩ := hs
  let z : {x // IsZeroSphere x} := ⟨s, isZeroSphere_of_isPushoutSquare σ hi ha hb hp he⟩
  refine ⟨composeLeftAdjoint adj D, composeLeftAdjoint_ι adj D, ?_⟩
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  -- Restrict the excision equivalence to right adjoints, then use adjoint duality.
  apply categoricalEquivalences_composeLeftAdjoint hStable adj hExc
  intro G hExcisive hReduced hRight
  have hExact := (reduced_excisive_iff_isExact hStable hStableSp).1 ⟨hReduced, hExcisive⟩
  exact ((hPresentableSp.2.2 z).2 D hD hStableD G hExact).2 hRight
