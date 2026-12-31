module

public import HASpec.Ch01.S03.S02.I022
import HigherAlgebra.DGCategory.ChainComplexesSimplicial
import HigherAlgebra.DGCategory.Nerve.ConnectiveComplexes
import HigherAlgebra.DoldKan.EnrichedFunctorEquivalence
import HigherAlgebra.SimplicialCategory.SimplicialObjectTensor

/-! # Proof of Higher Algebra, Proposition 1.3.2.22 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DoldKan HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.DGNerve HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.2.22. The connective part of the derived ∞-category is
equivalent to the homotopy coherent nerve of the simplicial projective objects. -/
theorem connectiveDerivedSimplicial : HASpec.connectiveDerivedSimplicial.{v, u} := by
  refine ⟨?_, ?_⟩
  · intro B _ _ _ K _ P IsTensor
    refine ⟨?_, fun X ι hX P' => ?_⟩
    · obtain ⟨X, ι, h⟩ := exists_isSimplicialTensor (K := K) P
      exact ⟨X, ι, h.isColimit, h.naturality⟩
    have h : IsSimplicialTensor ι := ⟨hX.1, hX.2⟩
    exact ⟨(Functor.functorHomEquiv P P' K).trans (h.homObjEquiv P'),
      fun φ n x => h.ι_homObjEquiv P' _ n x⟩
  intro A _ _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl ChGeZero res DK proj front back
    U top IsTrunc T i hi IsSimplicial IsDK
  have hi' M N : IsTruncation ((fullChainComplexDGCategory
      (nonnegative (isProjective A).FullSubcategory)).Map M N) (T M N) (i M N) :=
    ⟨fun n x => ((hi M N).1 n x).trans (MappingComplex.moduleComplex_d_apply (by simp) _).symm,
      (hi M N).2.1, (hi M N).2.2.1, fun y => ((hi M N).2.2.2 y).trans
        (Eq.congr_left (MappingComplex.moduleComplex_d_apply (by simp) y)).symm⟩
  have hS (S : SimplicialCategory ChGeZero.FullSubcategory) θ :
      IsSimplicial S θ ↔ @IsChainSimplicial (isProjective A).FullSubcategory _ _
        (nonnegative (isProjective A).FullSubcategory) T S i θ :=
    let _ : SimplicialCategory
      (nonnegative (isProjective A).FullSubcategory).FullSubcategory := S
    ⟨fun h => ⟨fun M N f z => funext (h.1 M N f z), h.2⟩,
      fun h => ⟨fun M N f z => congrFun (h.vertex M N f z), h.comp⟩⟩
  have key (S : SimplicialCategory ChGeZero.FullSubcategory) θ (h : IsSimplicial S θ) :
      let _ : SimplicialCategory
        (nonnegative (isProjective A).FullSubcategory).FullSubcategory := S
      ∀ φ, IsDK S θ φ ↔
        φ = fun M N => (enrichedFunctor (((hS S θ).1 h).model hi')).map M N := by
    intro _ φ
    exact doldKanFormula_iff hi' ((hS S θ).1 h) φ
  refine ⟨?_, ?_⟩
  · obtain ⟨S, θ, h⟩ := exists_simplicialCategory_chainComplexes hi'
    exact ⟨S, θ, _, (hS S θ).2 h, (key S θ ((hS S θ).2 h) _).2 rfl⟩
  intro S θ φ h hφ
  let _ : SimplicialCategory (nonnegative (isProjective A).FullSubcategory).FullSubcategory := S
  have h' := (hS S θ).1 h
  obtain rfl := (key S θ h φ).1 hφ
  let S' := h'.model hi'
  refine ⟨(enrichedFunctor S').map_id, (enrichedFunctor S').map_comp, ?_⟩
  intro F chain J τ N e geZero IsComparison
  let M : (fullChainComplexDGCategory
      (boundedBelow (isProjective A).FullSubcategory)).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := S'.exists_comparison_connective M
  have hcmp Θ : IsComparison Θ ↔ Θ = Φ := by
    refine Iff.trans ?_ (hΦ Θ).symm
    have hτ {n m : ℕ} (G : (SimplicialNerve ChGeZero.FullSubcategory) _⦋n⦌) {a b : Fin (n + 1)}
        (c : Fin m → Fin (n + 1)) (hc : ∀ j, a < c j ∧ c j < b) (hab : a < b)
        (σ : Equiv.Perm (Fin m)) :
        chain ((EnrichedFunctor.map G (vertex a) (vertex b)).app (.op ⦋m⦌) (τ c hc hab σ)) =
          S'.chain ((EnrichedFunctor.map G (vertex a) (vertex b)).app (.op ⦋m⦌)
            (flagSimplex (fun l => c (σ l)) hab.le fun l => hc (σ l))) := by
      rw [← eq_flagSimplex (t := τ c hc hab σ) hab.le (fun l => hc (σ l)) fun r x => Iff.rfl]
      exact (h'.chain_model hi' _).symm
    refine forall₂_congr fun n G => exists_congr fun f => and_congr_right fun _ =>
      forall₅_congr fun I a b m h => ?_
    refine ⟨fun H e he => (H e he.between he.strictAnti he.eq).trans ?_,
      fun H c hc hs hI => (H c ⟨hs, hc, hI⟩).trans ?_⟩
    · exact Finset.sum_congr rfl fun σ _ => congrArg _ (hτ G e he.between h.2.2.1 σ)
    · exact Finset.sum_congr rfl fun σ _ => congrArg _ (hτ G c hc h.2.2.1 σ).symm
  have hN : N.Quasicategory := M.quasicategory
  refine ⟨?_, ?_, ?_, ⟨Φ, (hcmp Φ).2 rfl, fun Θ => (hcmp Θ).1⟩, fun Θ hΘ => ?_⟩
  · intro P P'
    infer_instance
  · infer_instance
  · exact fullSubcategory_quasicategory _
  obtain rfl := (hcmp Θ).1 hΘ
  refine ⟨hΦ', ?_, ?_⟩
  · exact (isCategoricalEquivalence_simplicialNerve_enrichedFunctor S').categoricalEquivalences
  · exact S'.exists_equivalence_simplicialObject M hΦ'

end HABook
