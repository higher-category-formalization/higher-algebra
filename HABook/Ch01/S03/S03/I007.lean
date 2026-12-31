module

public import HASpec.Ch01.S03.S03.I007
import HigherAlgebra.DGCategory.Nerve.DerivedRecognition
import HigherAlgebra.DGCategory.Nerve.HomologyFunctors
import HigherAlgebra.DGCategory.Nerve.TExactExtension

/-! # Proof of Higher Algebra, Proposition 1.3.3.7 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory HigherToposTheory
open HigherAlgebra.Stable MonoidalCategory
open scoped Simplicial

universe v u

/-- Higher Algebra, Proposition 1.3.3.7. Let `C` be a stable ∞-category with a left complete
t-structure whose heart is equivalent to `A`. The equivalence extends to a t-exact functor on the
derived ∞-category of `A`, uniquely up to a unique isomorphism. The functor is fully faithful if and
only if the extensions of positive degree of projective objects vanish in `C`, and then its
essential image consists of the objects that lie in `C≥-n` for some `n`. -/
theorem HABook.derivedCategoryRecognition : HASpec.derivedCategoryRecognition.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure Exact Z point arrow diagram IsTower
    completion Canonical LeftComplete heart ho ExtVanishes N e cx geZero leZero IsMapOf IsH0 H hH
    C _ P Q hC hT hQ i TExact functors restrict Extends inC
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have hH' (x y : M.toSSet _⦋0⦌) (t : SSet.Edge x y) :=
    (NerveModel.exists_isChainMapOfFamily_iff (M := M) t 0).1 (hH x y t)
  obtain ⟨h₁, h₂⟩ := NerveModel.existsUnique_restrictToHeart_iso hH' hC hT hQ i.functor
  refine ⟨NerveModel.categoricalEquivalences_tExactFunctors (M := M) (H := H) hH' hC hT hQ, h₁, h₂,
    fun F ⟨α⟩ ↦ ?_⟩
  obtain ⟨F₀, hF, hF', ⟨β⟩⟩ := NerveModel.exists_isTExact_restrictToHeart_iso (M := M) F
  have hd : diagram ((ho functors.ι).obj F) = F₀ :=
    (congrArg diagram hF.symm).trans ((SSet.functionSpaceVertexEquiv _ _).symm_apply_apply F₀)
  rw [hd]
  exact ⟨NerveModel.isFullyFaithful_tfae hH' ⟨β.symm ≪≫ α⟩ hC hT hQ hF',
    NerveModel.essImage_iff_exists_shift hH' ⟨β.symm ≪≫ α⟩ hC hT hQ hF'⟩
