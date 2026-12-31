module

public import HASpec.Ch01.S03.S03.I004
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.DerivedUniversalProperty
import HigherAlgebra.DGCategory.Nerve.HomologyFunctors
import HigherAlgebra.DGCategory.Nerve.LeftDerivedFunctor
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TruncationFunctors

/-! # Proof of Higher Algebra, Example 1.3.3.4 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.Quasicategories HigherAlgebra.Stable

universe v u

/-- Higher Algebra, Example 1.3.3.4. A right exact functor between abelian categories with enough
projective objects extends to a right t-exact functor between the derived ∞-categories, in a unique
way. On homology it gives the left derived functors. -/
theorem HABook.leftDerivedFunctor : HASpec.leftDerivedFunctor.{v, u} := by
  intro A B _ _ _ _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus cx geZero leZero IsMapOf
    IsHomology vertex FiberSequence Exact TExact diagram heart ho M₀ e N₀ e'
  let M : (fullChainComplexDGCategory (ChMinus A)).NerveModel :=
    ⟨M₀, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let N : (fullChainComplexDGCategory (ChMinus B)).NerveModel :=
    ⟨N₀, fun n => (e'.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e'.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e'.1 n s).1).symm⟩
  have hM (n : ℤ) (H : M₀.HomotopyCategory ⥤ A) : IsHomology e n H ↔ _ :=
    forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun t ↦
      NerveModel.exists_isChainMapOfFamily_iff (M := M) (x := x) (y := y) t n
  have hN (n : ℤ) (H : N₀.HomotopyCategory ⥤ B) : IsHomology e' n H ↔ _ :=
    forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun t ↦
      NerveModel.exists_isChainMapOfFamily_iff (M := N) (x := x) (y := y) t n
  refine ⟨⟨fun n ↦ (existsUnique_congr (hM n)).2 (M.existsUnique_homologyFunctor n),
    fun n ↦ (existsUnique_congr (hN n)).2 (N.existsUnique_homologyFunctor n)⟩,
      fun H H' hH hH' f _ ↦ ?_⟩
  replace hH := (hM 0 H).1 hH
  replace hH' (n : ℤ) := (hN n _).1 (hH' n)
  have : HasFiniteBiproducts (isProjective B).FullSubcategory := .of_hasFiniteCoproducts
  obtain ⟨_, hC⟩ := quasicategory_and_isStable_of_boundedBelow N
  have tC := N.isTStructure_of_projective
  obtain ⟨τ, hτ⟩ := (tC.isTruncationPair_right hC).isReflectiveSubcategory hC
  obtain ⟨⟨T, hT⟩, -⟩ := NerveModel.exists_isDeterminedByTruncation_of_isLeftComplete (M := M)
    hH hC tC N.isLeftComplete_coconnective hτ
  obtain ⟨-, _⟩ := (categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1
    (hT.categoricalEquivalences_of_isLeftComplete hH hC tC N.isLeftComplete_coconnective hτ)
  obtain ⟨h₁, h₂⟩ := hT.existsUnique_iso hH (hH' 0) hτ f
  refine ⟨h₁, h₂, fun F ⟨a⟩ _ n ↦ ?_⟩
  obtain ⟨G, hG⟩ := exists_functorHomotopyObj_eq ((ho (HigherToposTheory.fullSubcategory _
    (NerveModel.derivedFunctors (M := M) H N.connective N.coconnective)).ι).obj F)
  have b (n : ℤ) := nonempty_restrictAlong_obj_iso
    (k := ho (heart (geZero e) (leZero e)).ι) (θ := H' n) hG.symm
  obtain ⟨c⟩ := NerveModel.nonempty_iso_leftDerived (M := M) (N := N) hH hH'
    (hG ▸ mapHomotopyCategory_fullSubcategory_ι_obj_mem _) f ⟨(b 0).some.symm ≪≫ a⟩ n
  exact ⟨(b n).some ≪≫ c⟩
