module

public import HASpec.Ch04.S07.S03.I007
import HigherAlgebra.Limits.ColimitConeAt
import HigherAlgebra.Limits.JointReflection
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.SiftedSimplexCategory

open CategoryTheory SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.SimplicialSet
open HASpec.BarrBeck
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

/-- Higher Algebra, Remark 4.7.3.7, p. 685. A preserved colimit and conservativity
detect all colimit cocones on the same diagram. Conversely, augmenting a constant
simplicial object by any given edge tests whether the edge is an equivalence. -/
public theorem barrBeckSplitColimitCriterion : HASpec.barrBeckSplitColimitCriterion.{u} := by
  unfold HASpec.barrBeckSplitColimitCriterion
  intro C D _ _ G F _ K incl split hasColimit
  constructor
  · rintro ⟨hG, hp⟩ V hV
    obtain ⟨hex, hpres⟩ := hp V hV
    refine ⟨hex, fun q hq ↦ ⟨hpres q hq, fun h ↦ ?_⟩⟩
    obtain ⟨l, hl, col⟩ := hex
    exact isColimitDiagram_of_jointlyReflectsEquivalences (D := fun _ : Unit ↦ C)
      (fun _ ↦ G) (fun f hf ↦ (hG f).2 (hf ())) (q := q) (l := l)
      (hq.trans hl.symm) col (fun _ ↦ hpres l hl col) (fun _ ↦ h)
  · intro h
    refine ⟨fun f ↦ ?_, fun V hV ↦ ⟨(h V hV).1, fun q hq ↦ ((h V hV).2 q hq).1⟩⟩
    let t := stdSimplex.isTerminalObj₀.from K
    have ht : IsCofinal t := (isCofinal_terminal_iff_isWeaklyContractible K).2
      isSifted_op_nerve_asSmall_simplexCategory.isWeaklyContractible
    -- Restrict the cone on a point given by f along the cofinal functor to a point.
    let J := simplicialJoinBifunctor.map (t ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    let I := (simplicialJoinStdIso.{u} 0 0).hom
    have test {X : SSet.{u}} [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) :
        IsEquivalenceEdge e ↔ IsColimitDiagram (J ≫ I ≫ e) :=
      (isColimitConeAt_const_one_iff e).symm.trans
        ((isColimitConeAt_iff simplicialJoinInr_simplicialJoinStdIso e).trans
          (isColimitDiagram_restrict_iff ht _))
    let q := J ≫ I ≫ f
    have hs : split (incl ≫ q) := by
      refine ⟨stdSimplex.isTerminalObj₀.from negInfIndex ≫
        simplicialJoinInl Δ[0] Δ[0] ≫ I ≫ f ≫ G, ?_⟩
      have w : incl ≫ J = t ≫ simplicialJoinInl Δ[0] Δ[0] :=
        simplicialJoinInl_naturality t (𝟙 _)
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (negInfOrdinaryIncl ≫ stdSimplex.isTerminalObj₀.from negInfIndex) t]
      simp only [q, ← Category.assoc, w]
    refine (test f).trans (((h (incl ≫ q) hs).2 q rfl).trans ?_)
    simpa only [q, Category.assoc] using (test (f ≫ G)).symm

end HABook
