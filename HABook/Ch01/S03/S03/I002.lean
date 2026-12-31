module

public import HASpec.Ch01.S03.S03.I002
import HigherAlgebra.DGCategory.Nerve.DerivedUniversalProperty
import HigherAlgebra.DGCategory.Nerve.HomologyFunctors

/-! # Proof of Higher Algebra, Theorem 1.3.3.2 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

/-- Higher Algebra, Theorem 1.3.3.2. The right t-exact functors from the derived ∞-category of `A`
to a stable ∞-category with a left complete t-structure, which send projective objects to the heart,
are equivalent to the right exact functors from `A` to the heart. -/
theorem HABook.derivedUniversalProperty : HASpec.derivedUniversalProperty.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure Exact TExact Z point arrow diagram IsTower
    completion Canonical LeftComplete heart ho N e cx geZero leZero IsMapOf IsH0
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have key (H : N.HomotopyCategory ⥤ A) : IsH0 H ↔ _ :=
    forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun t ↦
      NerveModel.exists_isChainMapOfFamily_iff (M := M) (x := x) (y := y) t 0
  refine ⟨(existsUnique_congr key).2 (M.existsUnique_homologyFunctor 0),
    fun H hH C _ P Q hC hT hQ τ hτ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := NerveModel.exists_isDeterminedByTruncation_of_isLeftComplete (M := M)
    ((key H).1 hH) hC hT hQ hτ
  refine ⟨h₁, h₂, fun T h ↦ ?_⟩
  exact NerveModel.IsDeterminedByTruncation.categoricalEquivalences_of_isLeftComplete (M := M)
    ((key H).1 hH) hC hT hQ hτ h
