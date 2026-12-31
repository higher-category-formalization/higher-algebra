module

public import HASpec.Ch01.S04.S02.I016
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits

open CategoryTheory SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal)

universe u

/-- Higher Algebra, Proposition 1.4.2.16 (p. 145). If `C` is pointed and admits
finite colimits and `D` admits finite limits, then the full subcategory of
reduced excisive functors from `C` to `D` is stable. -/
public theorem HABook.stableReducedExcisiveFunctors :
    HASpec.stableReducedExcisiveFunctors.{u} := by
  intro C D _ _ hC hCol hLim
  have : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C D
  have hc : AdmitsPushouts C := fun p => hCol _ p
  have ht : ∃ t, IsFinal D t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).mpr hLim)
  have hp : AdmitsPullbacks D := fun p => hLim _ p
  exact isStable_iff_isStableQuasicategory.mp (isStable_reducedExcisiveFunctors hC hc ht hp)
