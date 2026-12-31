module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.UniversalColimitsPrL
import HigherToposTheory.Chapter7.SheafLimitEquivalence

/-!
# Joint reflection of limits and colimits

A family of functors jointly reflecting equivalences detects the limit property
over a fixed diagram once it preserves one limit cone over that diagram.
We use the same comparison edge in every target. This extends the single
functor criterion in HTT's `UniversalColimitsPrL`.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherAlgebra.Limits

variable {I : Type v} {K C : SSet.{u}} [C.Quasicategory]
    {D : I → SSet.{u}} [∀ i, (D i).Quasicategory]

/-- Suppose a jointly conservative family sends a chosen limit cone to
limit cones. Another cone on the same diagram is limiting if its images are. -/
theorem isLimitDiagram_of_jointlyReflectsEquivalences
    (F : ∀ i, C ⟶ D i)
    (joint : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      (∀ i, IsEquivalenceEdge (f ≫ F i)) → IsEquivalenceEdge f)
    {q l : simplicialLeftCone K ⟶ C}
    (base : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ l)
    (hl : IsLimitDiagram l) (pres : ∀ i, IsLimitDiagram (l ≫ F i))
    (hq : ∀ i, IsLimitDiagram (q ≫ F i)) : IsLimitDiagram q := by
  let p := simplicialLeftConeDiagram.app K ≫ q
  obtain ⟨e⟩ := exists_coneComparisonEdge (p := p) q l rfl base.symm hl
  apply (isLimitDiagram_iff_isEquivalenceEdge_coneComparison hl e).mpr
  apply joint
  intro i
  let Φ := simplicialOvercategoryChange p (𝟙 K) (F i) (by rw [Category.id_comp])
  let e' := (e.map Φ).ofEq (change_coneVertex (F i) q rfl)
    (change_coneVertex (F i) l base.symm)
  have h : yonedaEquiv.symm (coneComparisonApexEdge e').edge =
      yonedaEquiv.symm (coneComparisonApexEdge e).edge ≫ F i := by
    rw [← HigherToposTheory.yonedaEquiv_symm_app]
    congr 1
    change (Φ ≫ simplicialOvercategoryProjection (p ≫ F i)).app _ e.edge =
      (simplicialOvercategoryProjection p ≫ F i).app _ e.edge
    rw [simplicialOvercategoryChange_projection]
  rw [← h]
  exact (isLimitDiagram_iff_isEquivalenceEdge_coneComparison (pres i) e').mp (hq i)

/-- A jointly conservative family preserving one colimit of a diagram
detects whether any other cocone over that diagram is colimiting. -/
theorem isColimitDiagram_of_jointlyReflectsEquivalences
    (F : ∀ i, C ⟶ D i)
    (joint : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      (∀ i, IsEquivalenceEdge (f ≫ F i)) → IsEquivalenceEdge f)
    {q l : simplicialRightCone K ⟶ C}
    (base : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ l)
    (hl : IsColimitDiagram l) (pres : ∀ i, IsColimitDiagram (l ≫ F i))
    (hq : ∀ i, IsColimitDiagram (q ≫ F i)) : IsColimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  let : ∀ i, (D i).op.Quasicategory := fun i => quasicategory_op
  apply (isColimitDiagram_iff_isLimitDiagram_opposite q).mpr
  refine isLimitDiagram_of_jointlyReflectsEquivalences (D := fun i => (D i).op)
    (fun i => opFunctor.map (F i)) ?_ ?_
    ((isColimitDiagram_iff_isLimitDiagram_opposite l).mp hl) ?_ ?_
  · intro e he
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective e
    apply isEquivalenceEdge_op_iff.mpr
    apply joint
    intro i
    apply isEquivalenceEdge_op_iff.mp
    rw [edgeOp, opFunctor.map_comp, ← Category.assoc]
    exact he i
  · exact (oppositeCoconeDiagram_restrict (K := K) q).trans
      ((congrArg (fun p : K ⟶ C => opFunctor.map p) base).trans
        (oppositeCoconeDiagram_restrict (K := K) l).symm)
  · intro i
    have h := (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) _).mp (pres i)
    exact (oppositeCoconeDiagram_postcomp (K := K) l (F i)) ▸ h
  · intro i
    have h := (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) _).mp (hq i)
    exact (oppositeCoconeDiagram_postcomp (K := K) q (F i)) ▸ h

end HigherAlgebra.Limits
