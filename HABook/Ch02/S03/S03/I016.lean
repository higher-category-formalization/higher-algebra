module

public import HASpec.Ch02.S03.S03.I016
import HABook.Ch02.S03.S03.I014
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.TupleFibers

open CategoryTheory Opposite SSet HigherAlgebra HigherToposTheory
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open scoped Simplicial

universe u

namespace HABook

private theorem compatibleLifts {O C : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)
    [C.Quasicategory] (h : isGeneralizedInfinityOperad C (f ≫ p)) (hf : isOperadMap (f ≫ p) p f) :
    hasInertLifts p f := by
  intro c M N β hc hβ
  obtain ⟨y, e, he, hco⟩ := h.1 M N β hβ c hc
  have hover : SSet.yonedaEquiv.symm e.edge ≫ f ≫ p = nerveEdge β := by
    rw [SSet.yonedaEquiv_symm_comp, he]
    rfl
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, hover, hco, hf.2 _ ⟨⟨M, N, β, hover, hβ⟩, hco⟩⟩
  rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- Higher Algebra, Corollary 2.3.3.16 (September 2017, pp. 263–264).
Pass from the tuple groupoid to its vertices. Each vertex specifies the
entire active arrow into the arity of the chosen object. -/
public theorem weakApproximationIffActiveFiberEquivalences :
    HASpec.weakApproximationIffActiveFiberEquivalences.{u} := by
  intro O hO p ho hk C hC f hg hf
  have hp : Operad.HasInertLifts p := ho.1
  have hq : Operad.HasInertLifts (f ≫ p) := hg.1
  refine (weakApproximationIffTupleEquivalences O p ho hk C f
    (compatibleLifts p f hg hf)).trans ?_
  exact forall_congr' fun c ↦ Operad.Tuples.comparison_iff_active p f c
    hp.categoricalFibrations hq.categoricalFibrations

end HABook
