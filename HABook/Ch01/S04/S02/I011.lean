module

public import HASpec.Ch01.S04.S02.I011
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Pointed.LoopEquivalenceStability
import HigherAlgebra.Pointed.SuspensionColimits

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HigherAlgebra.Pointed
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.11 (pp. 142–143). In a pointed quasicategory with finite
limits and colimits, suspension and loop sections exist, fully faithful suspension makes every
pushout a pullback, fully faithful loops make every pullback a pushout, and an equivalence loop
functor makes the quasicategory stable. -/
public theorem HABook.stabilityOfLoopEquivalence : HASpec.stabilityOfLoopEquivalence.{u} := by
  intro C _ hC hfin
  have hpush : AdmitsPushouts C :=
    (admitsPushouts_iff_exists_isInfinityColimit C).2 fun p ↦ (hfin _ p).2
  have hpull : AdmitsPullbacks C := fun p ↦ by
    obtain ⟨c, hc⟩ := (hfin _ p).1
    exact ⟨_, (simplicialOvercategoryVertexEquiv p c).2,
      (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  have hs_iff (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
      (s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          (LeanFormalizations.Quasicategories.IsZero C
              (((SSet.functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x)).app (op ⦋0⦌)
                (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero C
              (((SSet.functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x)).app (op ⦋0⦌)
                (squareShapeVertex 0 1))) ∧
          IsPushoutSquare ((SSet.functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x))) ↔
      IsSuspensionSection s := by
    rw [isSuspensionSection_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_assoc
  have ht_iff (t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
      (t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          (LeanFormalizations.Quasicategories.IsZero C
              (((SSet.functionSpaceVertexEquiv _ C).symm (t.app (op ⦋0⦌) x)).app (op ⦋0⦌)
                (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero C
              (((SSet.functionSpaceVertexEquiv _ C).symm (t.app (op ⦋0⦌) x)).app (op ⦋0⦌)
                (squareShapeVertex 0 1))) ∧
          IsPullbackSquare ((SSet.functionSpaceVertexEquiv _ C).symm (t.app (op ⦋0⦌) x))) ↔
      IsLoopSection t := by
    rw [isLoopSection_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_assoc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_isSuspensionSection hC (hasCofiber_of_admitsPushouts hC hpush)
    exact ⟨s, (hs_iff s).2 hs⟩
  · obtain ⟨t, ht⟩ := exists_isLoopSection hC (hasFiber_of_admitsPullbacks hC hpull)
    exact ⟨t, (ht_iff t).2 ht⟩
  · intro s hs hff σ hσ
    exact isPullbackSquare_of_isFullyFaithful_suspension hC hpush hpull ((hs_iff s).1 hs) hff σ hσ
  · intro t ht hff σ hσ
    exact isPushoutSquare_of_isFullyFaithful_loopFunctor hC hpush hpull ((ht_iff t).1 ht) hff σ hσ
  · intro t ht heq
    exact isStableQuasicategory_of_categoricalEquivalences_loopFunctor hC hpush hpull
      ((ht_iff t).1 ht) heq
