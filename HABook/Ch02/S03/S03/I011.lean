module

public import HASpec.Ch02.S03.S03.I011
import HigherAlgebra.Operad.InertFactorizations
import HigherAlgebra.Operad.InertActiveFactorization
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits Opposite SSet
open HigherToposTheory (isCocartesianEdge_of_isPullback)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 2.3.3.11 (pp. 261–262).
Under (∗), a categorical fibration is a weak approximation exactly when
the strict fibers of its slice maps over active arrows are weakly contractible. -/
public theorem HABook.weakApproximationCriterion : HASpec.weakApproximationCriterion.{u} := by
  unfold HASpec.weakApproximationCriterion
  intro inert active ρ isOperad inertEdge activeEdge localEdge cond₁ cond₂ O _ p hp C f hf hl
  -- Apply (∗) to the inert projections, then pull back to the base edge.
  have hfirst : cond₁ p f := by
    intro c N hc i
    obtain ⟨e, he, hv, hco, hi⟩ := hl c N _ (ρ N i) hc (FinitePointed.isInert_ρ N i)
    refine ⟨e, he, hv, ?_, hi⟩
    apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact hco
  refine (and_iff_right hfirst).trans ?_
  apply forall_congr'
  intro c
  have hs : HasInertLifts p := hp.1
  exact FactorizationSystems.weaklyContractible_fullSubcategory_iff_forall_rightClass
    (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
    (Quasicategory.overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f))
    hs.isFactorizationSystem (isCocartesianFibration_overInertFactorizations p f hf hl c)
