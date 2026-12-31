module

public import HASpec.Ch01.S03.S03.I012
import HigherAlgebra.DGCategory.Nerve.ConnectiveDegreeZeroInclusion
import HigherAlgebra.DGCategory.Nerve.RestrictionToProjectives

/-! # Proof of Higher Algebra, Proposition 1.3.3.12 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory HigherToposTheory
open scoped Simplicial

universe v u

/-- Higher Algebra, Proposition 1.3.3.12. Let `C` be a stable ∞-category with a left complete
t-structure. Restriction to the projective objects is an equivalence from the right t-exact functors
from the derived ∞-category of `A` to `C` to the functors from the nerve of the projective objects
to the connective part of `C` that preserve finite coproducts. -/
theorem HABook.rightTExactProjectiveRestriction :
    HASpec.rightTExactProjectiveRestriction.{v, u} := by
  intro A _ _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure Exact Z point arrow diagram IsTower
    completion Canonical LeftComplete N e cx geZero inZero DegreeZero
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have hd (j) : DegreeZero j ↔ M.IsDegreeZeroInclusion j :=
    (NerveModel.isDegreeZeroInclusion_iff (M := M)).symm
  refine ⟨(existsUnique_congr hd).2 M.existsUnique_isDegreeZeroInclusion, ?_⟩
  intro C _ P Q hC h hQ geZero' RightTExact PreservesCoproducts RightTExactFun CoproductFun j hj
  exact ((hd j).1 hj).exists_categoricalEquivalences_rightTExactFunctors hC h hQ
