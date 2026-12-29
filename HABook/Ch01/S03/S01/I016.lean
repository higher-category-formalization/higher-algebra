module

public import HASpec.Ch01.S03.S01.I016
import HigherAlgebra.DGCategory.Nerve.Comparison
import HigherAlgebra.DGCategory.Nerve.Quasicategory

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.DGNerve
open HigherAlgebra.Homology
open scoped Simplicial

universe w v u

namespace HABook

/-- Higher Algebra, Construction 1.3.1.16. The comparison map from the homotopy coherent nerve to
the differential graded nerve. -/
theorem dgNerveComparison : HASpec.dgNerveComparison.{w, v, u} := by
  unfold HASpec.dgNerveComparison
  intro k _ C Map comp one h1 h2 h3 IsSub Fam Eqn op N e hop IsTrunc DK U top front back T i hi _ _
    θ chain k0 k1 k2 J τ IsComparison
  let D : DGCategory.{w, v} k C := ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2,
    h3 _ _ _ _ _ _ _ _ _ _⟩
  let M : D.NerveModel := ⟨N, e, hop⟩
  have hi' X Y : IsTruncation (D.Map X Y) (T X Y) (i X Y) :=
    ⟨(hi X Y).1, (hi X Y).2.1, (hi X Y).2.2.1, (hi X Y).2.2.2⟩
  let S : D.SimplicialModel := .ofGamma hi' θ k0 k1 k2
  have key Θ : IsComparison Θ ↔ Θ = S.comparison M := by
    refine Iff.trans ?_ (S.eq_comparison_iff M).symm
    have hτ {n m : ℕ} (F : (SimplicialNerve C) _⦋n⦌) {a b : Fin (n + 1)} (c : Fin m → Fin (n + 1))
        (h : ∀ j, a < c j ∧ c j < b) (hab : a < b) (σ : Equiv.Perm (Fin m)) :
        chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (.op ⦋m⦌) (τ c h hab σ)) =
          S.chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (.op ⦋m⦌)
            (flagSimplex (fun l => c (σ l)) hab.le fun l => h (σ l))) := by
      rw [← eq_flagSimplex (t := τ c h hab σ) hab.le (fun l => h (σ l)) fun r x => Iff.rfl]
      exact (SimplicialModel.chain_ofGamma hi' θ k0 k1 k2 _).symm
    refine forall₂_congr fun n F => exists_congr fun f => and_congr_right fun _ =>
      forall₅_congr fun I a b m h => ?_
    refine ⟨fun H e he => (H e he.between he.strictAnti he.eq).trans ?_,
      fun H c hc hs hI => (H c ⟨hs, hc, hI⟩).trans ?_⟩
    · exact Finset.sum_congr rfl fun σ _ => congrArg _ (hτ F e he.between h.2.2.1 σ)
    · exact Finset.sum_congr rfl fun σ _ => congrArg _ (hτ F c hc h.2.2.1 σ).symm
  refine ⟨S.quasicategory_simplicialNerve, M.quasicategory,
    ⟨_, (key _).2 rfl, fun Θ h => (key Θ).1 h⟩, fun Θ h n hn => ?_⟩
  rw [(key Θ).1 h]
  exact S.comparison_bijective M hn

end HABook
