module

public import HASpec.Ch01.S03.S03.I006
import HigherAlgebra.DGCategory.Nerve.DerivedHeartFunctor
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Stable.SeparatedTStructure

/-! # Proof of Higher Algebra, Remark 1.3.3.6 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory HigherToposTheory
open HigherAlgebra.Stable MonoidalCategory
open HomologicalComplex (homologyMap)
open scoped Simplicial

universe v u

/-- Higher Algebra, Remark 1.3.3.6. Let `F` be a right t-exact functor from the derived ∞-category
of `A` to a stable ∞-category with a left complete t-structure, which sends projective objects to
the heart. Then `F` is left t-exact if and only if it sends the heart to the heart, and if and only
if the functor from `A` to the heart given by `F` is exact. -/
theorem HABook.leftTExactCriterion : HASpec.leftTExactCriterion.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure Exact TExact Z point arrow diagram IsTower
    completion Canonical LeftComplete heart ho N e cx geZero leZero IsMapOf IsH0 H hH C _ P Q hC hT
    ⟨θ, ⟨η, hη⟩, hθ⟩ τ hτ F hF hP
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  -- The chain map of an edge, in the form of the statement.
  have key (x : Fam ChMinus 1) {X Y : ChMinus.FullSubcategory} (g : X ⟶ Y)
      (h : x = ofComposableArrows (D := fullChainComplexDGCategory ChMinus)
        fullChainMapEquivZeroCycles (ComposableArrows.mk₁ g)) (f : incl.obj (x.1 0).obj ⟶ _)
      (hf : ∀ k : ℤ, f.f k ≫ ((incl.obj (x.1 1).obj).XIsoOfEq (add_zero k).symm).hom =
        (x.2 .univ (by simp [IsSub, Fin.forall_fin_two] : IsSub .univ 0 1 0) k).hom) :
      ComposableArrows.mk₁ (homologyMap f 0) =
        ComposableArrows.mk₁ (homologyMap (incl.map g.hom) 0) := by
    rw [ofComposableArrows_fullChainMapEquivZeroCycles] at h
    subst h
    have iso (K : ChainComplex (isProjective A).FullSubcategory ℤ) {i j : ℤ} (h : i = j) :
        ((incl.obj K).XIsoOfEq h).hom = (K.XIsoOfEq h).hom.hom := by
      subst h
      rfl
    obtain rfl : f = incl.map g.hom := HomologicalComplex.hom_ext _ _ fun k => by
      have h : (if _ : (Finset.univ : Finset (Fin 2)).card = 2 then
          g.hom.f k ≫ (Y.obj.XIsoOfEq (add_zero k).symm).hom else 0) = _ :=
        dite_eq_left (Finset.card_fin 2)
      exact (cancel_mono _).1 ((hf k).trans ((congrArg (·.hom) h).trans
        (congrArg (_ ≫ ·) (iso Y.obj _)).symm))
    rfl
  refine NerveModel.leftTExact_criterion (M := M) (H := H) (fun x y t ↦ ?_) hC hT (fun x hx ↦ ?_)
    hτ hF.1 hF.2 hP
  · obtain ⟨f, hf, hf'⟩ := hH x y t
    exact hf'.trans (key _ _
      (NerveModel.equiv_edge_eq_ofComposableArrows_fullChainMap (M := M) t) f hf)
  · exact HigherAlgebra.Stable.IsTStructure.isZero_of_forall_shift hC hT hθ η (v := point)
      (fun k ↦ ⟨(k.obj 0).down, ComposableArrows.ext₀ rfl⟩) hη hx
