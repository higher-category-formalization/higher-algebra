module

public import HASpec.Ch01.S03.S02.I009
import HigherAlgebra.DGCategory.Nerve.DerivedCategory

/-! # Proof of Higher Algebra, Remark 1.3.2.9 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe w v u

/-- Higher Algebra, Remark 1.3.2.9. The homotopy category of the derived ∞-category is a full
subcategory of the homotopy category of chain complexes, and it is the right bounded part of the
derived category. -/
theorem HABook.derivedHomotopyCategory : HASpec.derivedHomotopyCategory.{w, v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op strict NerveData ChMinus homotopyClasses incl regrade
    N e
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  obtain ⟨F, hF, hF', hinj, -, hobj, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  refine ⟨M.edgeEquivFullChainMap, fun x y E => ?_, ⟨F, hF, hF', hinj, hobj, hmap⟩, ?_⟩
  · exact (NerveModel.equiv_edge_eq_ofComposableArrows_fullChainMap (M := M) E).trans
      (ofComposableArrows_fullChainMapEquivZeroCycles _)
  · intro _
    obtain ⟨G, hG, hG', h, h', hmap'⟩ := M.exists_fullyFaithful_functor_derivedCategory
    exact ⟨G, hG, hG', fun X => ⟨h X, h' X⟩, hmap'⟩
