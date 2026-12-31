module

public import HASpec.Ch01.S04.S04.I007
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LeftExactLocalization
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.Localizations

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Stable

universe u

/-- Higher Algebra, Lemma 1.4.4.7. The inclusion of a full subcategory is fully faithful,
so its left adjoint satisfies the stability criterion for localization functors. -/
theorem HABook.localizationStableIffLeftExact : HASpec.localizationStableIffLeftExact.{u} := by
  intro C _ stable P L adj
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hC := isStable_iff_isStableQuasicategory.2 stable
  exact (isLeftExact_iff_isStable_of_isLocalizationFunctor hC
    (isLocalizationFunctor_of_leftAdjoint_fullSubcategory P adj)).trans
      isStable_iff_isStableQuasicategory
