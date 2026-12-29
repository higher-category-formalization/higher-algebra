module

public import HASpec.Ch01.S03.S02.I002
import HigherAlgebra.DGCategory.Nerve.ChainComplexes

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.3.2.2. The ∞-category of chain complexes. Its objects are the chain
complexes, its morphisms are the chain maps, and homotopies are chain homotopies. -/
theorem complexesInfinityCategory : HASpec.complexesInfinityCategory.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op strict
  let D := chainComplexDGCategory A
  have hE : ∀ {n : ℕ} (x : Fam n), D.IsCoherent x ↔ Eqn x :=
    isCoherent_chainComplexDGCategory_iff
  have hop : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n), D.pullback α x = op α x :=
    pullback_chainComplexDGCategory
  refine ⟨⟨D.nerve, fun n => (D.nerveModel.equiv n).trans (Equiv.subtypeEquivRight hE),
    fun m n α s => (D.nerveModel.equiv_map m n α s).trans (hop _ _)⟩, fun N e nat => ?_⟩
  let M : D.NerveModel := ⟨N, fun n => (e n).trans (Equiv.subtypeEquivRight fun x => (hE x).symm),
    fun m n α s => (nat m n α s).trans (hop _ _).symm⟩
  obtain ⟨h1, h2, h3⟩ := M.quasicategory_and_edges_of_chainComplexes
  refine ⟨h1, h2, fun x y => ?_⟩
  obtain ⟨φ, h4, h5⟩ := h3 x y
  exact ⟨φ, fun E => (h4 E).trans (ofComposableArrows_chainMapEquivZeroCycles _),
    fun E E' => (h5 E E').trans (nonempty_homotopy_iff_exists_family _ _)⟩

end HABook
