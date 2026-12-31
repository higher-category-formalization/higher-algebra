module

public import HASpec.Ch01.S04.S02.I013
import HigherAlgebra.Excision.ExcisiveSuspensionComparison
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open HigherAlgebra.Excision HigherAlgebra.Limits HigherAlgebra.Pointed
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.13 (p. 143). A reduced functor between pointed
quasicategories, with finite colimits in the source and finite limits in the target, is excisive
if and only if the canonical comparison from `F(X)` to the loop object of `F(Σ X)` is an
equivalence for every `X`. -/
public theorem HABook.excisiveIffSuspensionComparison :
    HASpec.excisiveIffSuspensionComparison.{u} := by
  intro C D _ _ hC hcolim hD hlim F hred
  have hpush : AdmitsPushouts C :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hcolim).2
  have hpull : AdmitsPullbacks D := fun p ↦ hlim _ p
  obtain ⟨zD, hzD⟩ := hD
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC (hasCofiber_of_admitsPushouts hC hpush)
  constructor
  · intro hexc X
    refine ⟨?_, ?_⟩
    · let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
        (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) X)
      have hsq := (isSuspensionSection_iff.1 hs).2 X
      refine ⟨τ, ?_, ⟨hsq.1, hsq.2.1⟩, hsq.2.2⟩
      change τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      exact (hs.isSuspensionSquare X).zero_zero
    · intro τ ⟨hX, ⟨hz10, hz01⟩, hpo⟩
      dsimp only
      let q := horn22LeftConeIsoSquare.hom ≫ τ ≫ F
      let p := simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q
      let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
      refine ⟨⟨isZero_of_isFinal hzD (hred _ hz10.2), isZero_of_isFinal hzD (hred _ hz01.2)⟩,
        ?_, ?_, ?_⟩
      · exact (squareCone_projection (τ ≫ F)).trans (congrArg (F.app (op ⦋0⦌)) hX)
      · obtain ⟨d, hd, hdl⟩ := hlim _ p
        refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩,
          (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
        rw [Equiv.apply_symm_apply]
        exact hdl
      · intro l hl
        refine ⟨exists_limitComparison_edge c hl, fun e ↦ ?_⟩
        refine (isIso_limitComparison_iff hl e).2 ?_
        rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
        exact hexc τ hpo
  · intro h
    refine isExcisive_of_isPullbackSquare_suspension hC hpush ⟨zD, hzD⟩ hpull hred
      fun σ hz10 hz01 hpo ↦ ?_
    obtain ⟨_, _, ⟨l, hl⟩, hcomp⟩ := (h (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))).2 σ
      ⟨rfl, ⟨hz10, hz01⟩, hpo⟩
    obtain ⟨⟨e⟩, hiso⟩ := hcomp l hl
    have hc := (isIso_limitComparison_iff hl e).1 (hiso e)
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply] at hc
    exact hc
