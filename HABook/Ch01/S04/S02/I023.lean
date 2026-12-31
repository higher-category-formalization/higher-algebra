module

public import HASpec.Ch01.S04.S02.I023
import HigherAlgebra.Excision.Exactness

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.Stable

universe u

private theorem leftExactFullSubcategory_eq_reducedExcisiveFunctors
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (hC : IsStable C) :
    (fullSubcategory ((ihom C).obj D) fun x =>
      IsLeftExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))) =
      reducedExcisiveFunctors C D := by
  ext n σ
  change _ ↔ σ ∈ (excisiveFunctors C D).obj n ∧ σ ∈ (reducedFunctors C D).obj n
  simp only [reducedFunctors, excisiveFunctors, mem_fullSubcategory_obj, ← forall_and]
  exact forall_congr' fun _ =>
    ((reduced_excisive_iff_preservesFiniteLimits hC).trans
      (preservesFiniteLimits_iff_isLeftExact hC)).symm.trans and_comm
