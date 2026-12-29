module

public import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative

/-!
# Lifting inert edges along maps of ∞-operads

An inner fibration that preserves inert edges is a categorical fibration precisely when it
lifts inert edges at their sources. In that case the inert edges are the coCartesian edges
over inert edges. Only the existence of inert lifts in the source operad is needed.

For the forward implication, compare the prescribed edge with the image of an inert lift.
Lift the comparison equivalence and take a composite. The relative edge representative lemma
lets us prescribe the image of that composite as a simplex.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge isIso_homMk_iff_nonempty_invStruct isIso_homMk_nerve_iff)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp isCartesianEdge_comp_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
  {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

omit [X.Quasicategory] in
private theorem exists_inert_image_of_isIso {x y : X _⦋0⦌} (e : Edge x y) [IsIso (homMk e)] :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), EdgeOver p e f ∧ FinitePointed.IsInert f := by
  have h : IsIso (homMk (e.map p)) := (mapHomotopyCategory p).map_isIso (homMk e)
  obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (p.app (op ⦋1⦌) e.edge)
  have : IsIso f := by
    apply (isIso_homMk_nerve_iff (nerve.edgeMk f)).1
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 h).map fun I ↦ I.ofEq hf)
  refine ⟨M, N, f, hf, fun i ↦ ?_⟩
  let J := asIso f
  have hJ : Function.Bijective J.hom.toFun :=
    Function.bijective_iff_has_inverse.mpr ⟨J.inv.toFun,
      fun x ↦ congrArg (fun k : M ⟶ M ↦ k.toFun x) J.hom_inv_id,
      fun y ↦ congrArg (fun k : N ⟶ N ↦ k.toFun y) J.inv_hom_id⟩
  obtain ⟨x, hx⟩ := hJ.2 (some i)
  exact ⟨x, hx, fun y hy ↦ hJ.1 (hy.trans hx.symm)⟩

private theorem isIso_of_lift {x z : X _⦋0⦌} {w : Y _⦋0⦌}
    (c : Edge x z) (d : Edge (F.app (op ⦋0⦌) x) w)
    (hc : F.app (op ⦋1⦌) c.edge = d.edge)
    (hd : IsIso (homMk d)) (hs : F ≫ q = p)
    (he : HigherToposTheory.IsCocartesianEdge p (SSet.yonedaEquiv.symm c.edge)) :
    IsIso (homMk c) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  apply nonempty_invStruct_of_isCocartesianEdge (p := p) c he
  obtain ⟨J⟩ := (isIso_homMk_iff_nonempty_invStruct d).1 hd
  subst p
  exact ⟨(J.map q).ofEq (congrArg (q.app (op ⦋1⦌)) hc.symm)⟩

-- First take any composite, then replace it in its homotopy class over the prescribed edge.
private theorem exists_composite_over [InnerFibration F] {x y z : X _⦋0⦌}
    (e : Edge x y) (k : Edge y z) {w : Y _⦋0⦌} (d : Edge (F.app (op ⦋0⦌) x) w)
    (j : Edge (F.app (op ⦋0⦌) y) w) (τ : Edge.CompStruct (e.map F) j d)
    (hk : F.app (op ⦋1⦌) k.edge = j.edge) :
    ∃ c : Edge x z, Nonempty (Edge.CompStruct e k c) ∧ F.app (op ⦋1⦌) c.edge = d.edge := by
  have hw : w = F.app (op ⦋0⦌) z :=
    j.tgt_eq.symm.trans ((congrArg (Y.δ 0) hk.symm).trans (k.map F).tgt_eq)
  have τ' : Edge.CompStruct (e.map F) (k.map F) (d.ofEq rfl hw) :=
    Edge.CompStruct.mk τ.simplex τ.d₂ (τ.d₀.trans hk.symm) τ.d₁
  obtain ⟨a, ⟨σ⟩⟩ := exists_compStruct e k
  obtain ⟨c, hc, hca⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration F a
      (d.ofEq rfl hw) ((homMk_comp_homMk (σ.map F)).symm.trans (homMk_comp_homMk τ'))
  exact ⟨c, nonempty_compStruct_iff.2 ((homMk_comp_homMk σ).trans hca.symm), congrArg Edge.edge hc⟩

/-- Lift a prescribed inert edge with given source, with equality of the underlying simplices. -/
theorem IsOperadFibration.exists_inertLift (hF : IsOperadFibration p q F) (hp : HasInertLifts p)
    (x : X _⦋0⦌) {y : Y _⦋0⦌} (d : Edge (F.app (op ⦋0⦌) x) y)
    (hd : IsInertEdge q (SSet.yonedaEquiv.symm d.edge)) :
    ∃ (x' : X _⦋0⦌) (l : Edge x x'), IsInertEdge p (SSet.yonedaEquiv.symm l.edge) ∧
      F.app (op ⦋1⦌) l.edge = d.edge := by
  obtain ⟨h, lift⟩ := (isOperadFibration_iff_exists_edge hF.1).1 hF
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨M, N, f, hf, hdf⟩ := isInertEdge_iff.1 hd
  have hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
    rw [← hF.1.1]
    exact hdf.1.source
  obtain ⟨z, e, he⟩ := hp M N f hf x hx
  have hq : IsCocartesianLift q (e.map F) f := by
    refine ⟨?_, ?_⟩
    · change EdgeOver (F ≫ q) e f
      rw [hF.1.1]
      exact he.1
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hF.1.2 _ (isInertEdge_iff.2 ⟨M, N, f, hf, he⟩)).2
  -- Compare two coCartesian lifts in Y and lift the equivalence between their targets.
  obtain ⟨j, hj, ⟨τ⟩, -⟩ := hq.exists_invStruct hdf
  obtain ⟨z', k, hk, hkj⟩ := lift _ _ j
    ((isEquivalenceEdge_edge_iff j).2 ((isIso_homMk_iff_nonempty_invStruct j).2 hj))
  obtain ⟨l, ⟨σ⟩, hl⟩ := exists_composite_over e k d j τ hkj
  refine ⟨z', l, ⟨?_, ?_⟩, hl⟩
  · rw [← hF.1.1, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hl]
    exact hd.1
  · have : IsIso (homMk k) := (isEquivalenceEdge_edge_iff k).1 hk
    exact (isCocartesianEdge_iff_of_compStruct σ he.2).1 (isCocartesianEdge_of_isIso_homMk p k)

/-- An inner fibration of simplicial sets which is a map of ∞-operads is a fibration of ∞-operads
if and only if it lifts all inert edges with prescribed source. -/
theorem isOperadFibration_iff_inertLifts (hp : HasInertLifts p) (hF : IsOperadMap p q F)
    [InnerFibration F] :
    IsOperadFibration p q F ↔
      ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌) (d : Edge (F.app (op ⦋0⦌) x) y),
        IsInertEdge q (SSet.yonedaEquiv.symm d.edge) →
        ∃ (x' : X _⦋0⦌) (l : Edge x x'), IsInertEdge p (SSet.yonedaEquiv.symm l.edge) ∧
          F.app (op ⦋1⦌) l.edge = d.edge := by
  refine ⟨fun h x _ ↦ h.exists_inertLift hp x, fun lift ↦
    (isOperadFibration_iff_exists_edge hF).2 ⟨‹_›, ?_⟩⟩
  intro x y d hd
  have : IsIso (homMk d) := (isEquivalenceEdge_edge_iff d).1 hd
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨M, N, f, hf, hi⟩ := exists_inert_image_of_isIso (p := q) d
  obtain ⟨z, l, hl, hld⟩ := lift x y d (isInertEdge_iff.2
    ⟨M, N, f, hi, hf, isCocartesianEdge_of_isIso_homMk q d⟩)
  exact ⟨z, l, (isEquivalenceEdge_edge_iff l).2 (isIso_of_lift l d hld ‹_› hF.1 hl.2), hld⟩

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The inert edges are exactly the relatively coCartesian edges with inert image. -/
theorem IsOperadFibration.isInertEdge_iff (hF : IsOperadFibration p q F)
    (a : (Δ[1] : SSet.{u}) ⟶ X) :
    IsInertEdge p a ↔ IsCocartesianEdge F a ∧ IsInertEdge q (a ≫ F) := by
  have : InnerFibration F :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hF.2
  have : InnerFibration (opFunctor.map F) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations F).1
      (mem_innerFibrations F))
  -- Apply HTT 2.4.1.3(3) to the opposite inner fibration.
  have hcomp (ha : IsCocartesianEdge q (a ≫ F)) :
      IsCocartesianEdge p a ↔ IsCocartesianEdge F a := by
    rw [← hF.1.1, IsCocartesianEdge, IsCocartesianEdge, opFunctor.map_comp,
      HigherToposTheory.isCartesianEdge_iff_shared, HigherToposTheory.isCartesianEdge_iff_shared]
    apply isCartesianEdge_comp_iff
    rwa [← opEdgeMap_comp,
      ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
      ← HigherToposTheory.isCocartesianEdge_iff_shared]
  refine ⟨fun ha ↦ ⟨(hcomp (hF.1.2 _ ha).2).1 ha.2, hF.1.2 _ ha⟩, ?_⟩
  rintro ⟨ha, hi⟩
  refine ⟨?_, (hcomp hi.2).2 ha⟩
  rw [← hF.1.1, ← Category.assoc]
  exact hi.1

end HigherAlgebra.Operad
