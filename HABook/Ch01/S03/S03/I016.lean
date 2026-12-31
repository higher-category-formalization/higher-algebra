module

public import HASpec.Ch01.S03.S03.I016
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.DerivedShift

/-! # Proof of Higher Algebra, Proposition 1.3.3.16 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

/-- Higher Algebra, Proposition 1.3.3.16. The t-structure on the derived ∞-category of an abelian
category with enough projective objects is right bounded and left complete. -/
theorem HABook.derivedLeftComplete : HASpec.derivedLeftComplete.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex CofiberSequence
    Suspension shift Z point arrow diagram IsTower completion Canonical LeftComplete N e cx geZero
    leZero
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  exact ⟨NerveModel.exists_shift_connective (M := M), M.isLeftComplete_coconnective⟩
