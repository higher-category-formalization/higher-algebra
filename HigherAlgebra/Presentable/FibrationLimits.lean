module

public import HigherAlgebra.Fibrations.BicartesianColimits
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Limits.ColimitPreservation
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.PresentableSmallLimits
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# Limits and colimits in a presentable fibration

[HA 7.3.1.12](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1285) applies the two
criteria to a tangent bundle. For the dual argument, the opposite fibers only need
colimits of the opposite shape. We obtain these from limits in the original fibers.
-/

open CategoryTheory CategoryTheory.Limits SSet HigherToposTheory
  HigherToposTheory.PresentableFibrations
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

private theorem hasColimitsOfShape_op_of_presentable {K C : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    HigherAlgebra.Limits.HasColimitsOfShape K.op C.op := by
  intro a
  let ff : SSet.opFunctor.{u + 1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  obtain ⟨c, hc, hlim⟩ :=
    IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hC (ff.preimage a : K ⟶ C)
  refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).mp hlim⟩
  change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c = a
  calc
    simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c =
        opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        Functor.map_comp]
    _ = a := (congrArg (fun f ↦ opFunctor.map f) hc).trans (ff.map_preimage a)

variable {K X S : SSet.{u + 1}} [S.Quasicategory] {p : X ⟶ S} [FunctorToTypes.Small.{u} K]

/-- A small cocone in a presentable fibration over a presentable base is colimiting exactly
when it is relatively colimiting and its projection is colimiting. -/
public theorem isColimitDiagram_iff_of_presentableFibration
    (hS : IsPresentableQuasicategory.{u, u + 1} S) (hp : IsPresentableFibration.{u, u + 1} p)
    (c : simplicialRightCone K ⟶ X) :
    IsColimitDiagram c ↔ IsRelativeColimitDiagram p c ∧ IsColimitDiagram (c ≫ p) := by
  refine HigherAlgebra.Fibrations.isColimitDiagram_iff_of_bicartesian
    hp.isCartesian hp.isCocartesian ?_ ?_ c
  · exact fun a ↦ hS.2 a
  · exact fun s a ↦ (hp.fiberPresentable_point s).2 a

/-- A small cone in a presentable fibration over a presentable base is limiting exactly
when it is relatively limiting and its projection is limiting. -/
public theorem isLimitDiagram_iff_of_presentableFibration
    (hS : IsPresentableQuasicategory.{u, u + 1} S) (hp : IsPresentableFibration.{u, u + 1} p)
    (c : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram c ↔
      PointwiseKanExtension.IsRelativeLimitDiagram p c ∧ IsLimitDiagram (c ≫ p) := by
  let : S.op.Quasicategory := quasicategory_op
  have hcart : IsCartesianFibration (opFunctor.map p) := hp.isCocartesian
  have hcoc : IsCocartesianFibration (opFunctor.map p) :=
    isCocartesianFibration_op p hp.isCartesian
  have hfib (s : (Δ[0] : SSet.{u + 1}) ⟶ S.op) :
      HigherAlgebra.Limits.HasColimitsOfShape K.op (pullback (opFunctor.map p) s) := by
    obtain ⟨x, hx⟩ := SSet.opObjEquiv.symm.surjective (SSet.yonedaEquiv s)
    have hs : s = SSet.const (SSet.opObjEquiv.symm x) := by
      rw [hx, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hs]
    let e : (strictFiber p x).op ≅ strictFiber (opFunctor.map p) (SSet.opObjEquiv.symm x) :=
      LeanFormalizations.Quasicategories.oppositeVertexFiberIso p x
    let : (strictFiber p x).Quasicategory := hp.fiberQuasicategory x
    let : (strictFiber p x).op.Quasicategory := quasicategory_op
    let : InnerFibration e.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    let : (strictFiber (opFunctor.map p) (SSet.opObjEquiv.symm x)).Quasicategory :=
      quasicategory_of_innerFibration e.inv
    exact HigherAlgebra.Limits.HasColimitsOfShape.of_iso e
      (hasColimitsOfShape_op_of_presentable (K := K) (hp.fiberPresentable_point (SSet.const x)))
  have h := HigherAlgebra.Fibrations.isColimitDiagram_iff_of_bicartesian hcart hcoc
    (hasColimitsOfShape_op_of_presentable (K := K) hS) hfib (oppositeLimitConeDiagram c)
  have hcomp : oppositeLimitConeDiagram (c ≫ p) =
      oppositeLimitConeDiagram c ≫ opFunctor.map p := by
    rw [oppositeLimitConeDiagram, oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c).trans (h.trans (and_congr ?_ ?_))
  · exact (PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
      (opFunctor.map p) (oppositeLimitConeDiagram c)).symm
  · exact (iff_of_eq (congrArg (IsColimitDiagram (K := K.op)) hcomp.symm)).trans
      (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ p)).symm

end HigherAlgebra.Presentable
