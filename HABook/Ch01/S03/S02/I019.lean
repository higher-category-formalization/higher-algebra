module

public import HASpec.Ch01.S03.S02.I019
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.DerivedHeart
import HigherAlgebra.Projective.RightExactExtension

/-! # Proof of Higher Algebra, Proposition 1.3.2.19 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory HigherToposTheory
open HomologicalComplex (homologyMap)
open scoped Simplicial

universe v u

/-- Higher Algebra, Proposition 1.3.2.19. The derived ∞-category of an abelian category with enough
projective objects has a t-structure, given by the vanishing of homology in negative and in positive
degrees. Homology in degree zero is an equivalence from its heart to the nerve of the abelian
category. -/
theorem HABook.derivedTStructure : HASpec.derivedTStructure.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure N e cx geZero leZero heart IsMapOf HZero
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  obtain ⟨hN, hN'⟩ := quasicategory_and_isStable_of_boundedBelow M
  have hT := M.isTStructure_of_projective
  -- The chain map of an edge, in the form of the statement.
  have key (x : Fam ChMinus 1) {X Y : ChMinus.FullSubcategory} (g : X ⟶ Y)
      (h : x = ofComposableArrows (D := fullChainComplexDGCategory ChMinus)
        fullChainMapEquivZeroCycles (ComposableArrows.mk₁ g)) :
      ∃ f : incl.obj (x.1 0).obj ⟶ incl.obj (x.1 1).obj,
        (∀ k : ℤ, f.f k ≫ ((incl.obj (x.1 1).obj).XIsoOfEq (add_zero k).symm).hom =
          (x.2 .univ (by simp [IsSub, Fin.forall_fin_two] : IsSub .univ 0 1 0) k).hom) ∧
        ComposableArrows.mk₁ (homologyMap f 0) =
          ComposableArrows.mk₁ (homologyMap (incl.map g.hom) 0) := by
    rw [ofComposableArrows_fullChainMapEquivZeroCycles] at h
    subst h
    refine ⟨incl.map g.hom, fun k => ?_, rfl⟩
    have iso (K : ChainComplex (isProjective A).FullSubcategory ℤ) {i j : ℤ} (h : i = j) :
        ((incl.obj K).XIsoOfEq h).hom = (K.XIsoOfEq h).hom.hom := by
      subst h
      rfl
    have h : (if _ : (Finset.univ : Finset (Fin 2)).card = 2 then
        g.hom.f k ≫ (Y.obj.XIsoOfEq (add_zero k).symm).hom else 0) = _ :=
      dite_eq_left (Finset.card_fin 2)
    exact (congrArg (_ ≫ ·) (iso Y.obj _)).trans (congrArg (·.hom) h.symm)
  have hΦ (Φ : (heart : SSet) ⟶ nerve A) : HZero Φ ↔ ∀ t : (M.heart : SSet) _⦋1⦌,
      Φ.app (.op ⦋1⦌) t = ComposableArrows.mk₁
        (homologyMap (NerveModel.complexMap (M := M) (SSet.Edge.mk' t.1)) 0) := by
    refine forall_congr' fun t => ?_
    obtain ⟨f, hf, hf'⟩ := key _ _
      (NerveModel.equiv_edge_eq_ofComposableArrows_fullChainMap (M := M) (SSet.Edge.mk' t.1))
    refine ⟨?_, fun h => ⟨f, hf, h.trans hf'.symm⟩⟩
    rintro ⟨f', h, h'⟩
    obtain rfl : f = f' := HomologicalComplex.hom_ext _ _ fun k =>
      (cancel_mono _).1 ((hf k).trans (h k).symm)
    exact h'.trans hf'
  refine ⟨hN, hN', hT, ?_, fun Φ h => ?_⟩
  · exact (existsUnique_congr hΦ).2 M.existsUnique_hom_nerve_heart
  · have h' := NerveModel.categoricalEquivalences_heart ((hΦ Φ).1 h)
    obtain ⟨Ψ, hΨ, h₁, h₂⟩ := NerveModel.exists_inverse_heart h'
    exact ⟨h', Ψ, fun X n hn => (isProjective A).ι.map_isZero (hΨ X n hn), h₁, h₂⟩
