module

public import HASpec.Ch01.S04.S02.I027
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LoopEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.2.27 (p. 149). Let `C` be a pointed
quasicategory. Then `C` is stable if and only if `C` admits finite colimits and
every suspension functor is a categorical equivalence, if and only if `C` admits
finite limits and every loop functor is a categorical equivalence. -/
public theorem HABook.stableCriterionSuspensionLoop :
    HASpec.stableCriterionSuspensionLoop.{u} := by
  intro C _ hC Squares square ZeroCorners SuspensionSection LoopSection
  have hSusp (s : C ⟶ Squares) : SuspensionSection s ↔ IsSuspensionSection s := by
    rw [isSuspensionSection_iff]
    exact and_congr_right fun _ => forall_congr' fun _ => and_assoc
  have hLoop (t : C ⟶ Squares) : LoopSection t ↔ IsLoopSection t := by
    rw [isLoopSection_iff]
    exact and_congr_right fun _ => forall_congr' fun _ => and_assoc
  have hTfae := isStable_tfae_suspension_loop hC
  tfae_have 1 ↔ 2 :=
    isStable_iff_isStableQuasicategory.symm.trans <| (hTfae.out 1 2).trans <|
      and_congr_right fun _ => forall_congr' fun s => imp_congr (hSusp s).symm
        (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (suspension s)).symm
  tfae_have 1 ↔ 3 :=
    isStable_iff_isStableQuasicategory.symm.trans <| (hTfae.out 1 3).trans <|
      and_congr (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C)
        (forall_congr' fun t => imp_congr (hLoop t).symm
          (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (loopFunctor t)).symm)
  tfae_finish
