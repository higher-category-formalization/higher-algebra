module

public import HASpec.Ch03.S02.S02.I003

import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration IsRelativeColimit
  baseChangeMap baseChangeMap_fst baseChangeMap_snd innerFibration_baseChangeMap
  isRelativeColimit_pullback_iff isRelativeColimitDiagram_of_isPullback oppositeLimitConeDiagram
  quasicategory_op simplicialLeftCone simplicialRightCone
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories
  (innerFibrations_iff_op_innerFibrations opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HABook

private theorem relativeColimitDiagram_iff_baseChangePredicate {K C D : SSet.{u}}
    (p : C ⟶ D) (c : simplicialRightCone K ⟶ C) :
    HigherToposTheory.IsRelativeColimitDiagram p c ↔ IsRelativeColimit p c :=
  (HigherToposTheory.isRelativeColimitDiagram_iff_shared p c).trans
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ c p).symm

/-- The dual of HTT Corollary 4.3.1.15 on the actual strict fiber over `x`. -/
private theorem isRelativeLimitDiagram_strictFiber_iff {K C D O : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    {p : C ⟶ D} [InnerFibration p] {q : C ⟶ O} {r : D ⟶ O} (w : p ≫ r = q)
    (hq : IsCocartesianFibration q) (hr : IsCocartesianFibration r)
    (pres : ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge q e → IsCocartesianEdge r (e ≫ p))
    (x : O _⦋0⦌) (c : simplicialLeftCone K ⟶ pullback q (SSet.const x : Δ[0] ⟶ O)) :
    IsRelativeLimitDiagram (baseChangeMap w (SSet.const x)) c ↔
      IsRelativeLimitDiagram p (c ≫ pullback.fst q (SSet.const x)) := by
  let s : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  let pₓ := baseChangeMap w s
  let wOp : opFunctor.map p ≫ opFunctor.map r = opFunctor.map q :=
    (opFunctor.map_comp p r).symm.trans (congrArg opFunctor.map w)
  let pOpₓ := baseChangeMap wOp (opFunctor.map s)
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pbC := (IsPullback.of_hasPullback q s).map opFunctor
  let pbD := (IsPullback.of_hasPullback r s).map opFunctor
  let eC := pbC.isoPullback
  let eD := pbD.isoPullback
  have square : opFunctor.map pₓ ≫ eD.hom = eC.hom ≫ pOpₓ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pOpₓ, eD, eC, IsPullback.isoPullback_hom_fst,
        ← Functor.map_comp, pₓ, baseChangeMap_fst]
      rw [← Category.assoc, IsPullback.isoPullback_hom_fst, ← Functor.map_comp]
    · simp only [Category.assoc, pOpₓ, eD, eC, IsPullback.isoPullback_hom_snd,
        baseChangeMap_snd, ← Functor.map_comp, pₓ, baseChangeMap_snd]
  have oppositeInner {A B : SSet.{u}} (f : A ⟶ B) [InnerFibration f] :
      InnerFibration (opFunctor.map f) :=
    ⟨(innerFibrations_iff_op_innerFibrations f).1 (mem_innerFibrations f)⟩
  let : InnerFibration (opFunctor.map p) := oppositeInner p
  let : InnerFibration pₓ := innerFibration_baseChangeMap w s
  let : InnerFibration (opFunctor.map pₓ) := oppositeInner pₓ
  let : InnerFibration pOpₓ := innerFibration_baseChangeMap wOp (opFunctor.map s)
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : O.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u}).op.Quasicategory := quasicategory_op
  have preserves (a : (Δ[1] : SSet.{u}) ⟶ C.op) (ha : IsCartesianEdge (opFunctor.map q) a) :
      IsCartesianEdge (opFunctor.map r) (a ≫ opFunctor.map p) := by
    let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
    let e : (Δ[1] : SSet.{u}) ⟶ C := ff.preimage ((stdSimplex.opIso ⦋1⦌).hom ≫ a)
    have he : opEdgeMap e = a := by
      dsimp only [opEdgeMap, e]
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    rw [← he] at ha ⊢
    rw [← opEdgeMap_comp]
    exact pres e ha
  let cOp : HigherToposTheory.simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶
      opFunctor.obj (pullback q s) := oppositeLimitConeDiagram c
  have compare : HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map pₓ) cOp ↔
      HigherToposTheory.IsRelativeColimitDiagram pOpₓ (cOp ≫ eC.hom) := by
    constructor
    · intro h
      have invSquare : pOpₓ ≫ eD.inv = eC.inv ≫ opFunctor.map pₓ := by
        rw [← cancel_mono eD.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, square, Iso.inv_hom_id_assoc]
      apply isRelativeColimitDiagram_of_isPullback
        (IsPullback.of_horiz_isIso ⟨invSquare.symm⟩) (cOp ≫ eC.hom)
      rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact isRelativeColimitDiagram_of_isPullback (IsPullback.of_horiz_isIso ⟨square.symm⟩) cOp
  have projection : (cOp ≫ eC.hom) ≫ pullback.fst _ _ =
      oppositeLimitConeDiagram (c ≫ pullback.fst q s) := by
    rw [Category.assoc, IsPullback.isoPullback_hom_fst]
    simp only [cOp, oppositeLimitConeDiagram, Functor.map_comp]
    exact Category.assoc _ _ _
  have h := isRelativeColimit_pullback_iff wOp hq hr preserves (opFunctor.map s) (cOp ≫ eC.hom)
  rw [projection] at h
  exact (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    (compare.trans ((relativeColimitDiagram_iff_baseChangePredicate _ _).trans
      (h.trans ((HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
        _ _).trans (relativeColimitDiagram_iff_baseChangePredicate _ _)).symm)))

end HABook
