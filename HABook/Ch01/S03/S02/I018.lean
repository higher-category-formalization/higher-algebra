module

public import HASpec.Ch01.S03.S02.I018
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.Projective.RightExactExtension

/-! # Proof of Higher Algebra, Corollary 1.3.2.18 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

/-- Higher Algebra, Corollary 1.3.2.18. The derived ∞-category of an abelian category with enough
projective objects is stable. -/
theorem HABook.derivedStable : HASpec.derivedStable.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus corner FiberSequence CofiberSequence
    Stable N e
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  exact quasicategory_and_isStable_of_boundedBelow
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff (Q := ChMinus) x).symm),
      fun m n α s => (e.2 m n α s).trans (pullback_fullChainComplexDGCategory (Q := ChMinus)
        α.toOrderHom (e.1 n s).1).symm⟩
