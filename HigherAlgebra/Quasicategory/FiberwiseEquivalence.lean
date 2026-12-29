module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.PresentableFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Equivalences of coCartesian fibrations and their fibers

Let `p : X ⟶ S` and `q : Y ⟶ S` be coCartesian fibrations and let `F : X ⟶ Y` be a map over `S`.
The map induced by `F` on the fibers over a vertex `s` is `HigherToposTheory.baseChangeMap` for the
inclusion of `s`.

* If `F` is an equivalence, then so is every base change of `F`
  (`categoricalEquivalences_of_isPullback`).
* If `F` preserves coCartesian edges and is an equivalence on all fibers, then `F` is an equivalence
  (`categoricalEquivalences_of_forall_fiber`). The proof passes to opposites, where it is the known
  statement on Cartesian fibrations.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration baseChangeMap baseChangeMap_fst)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F : X ⟶ Y}

/-- Let `F` be an equivalence between isofibrations over the quasicategory `S`. The induced map of
pullbacks along a map of quasicategories `b : T ⟶ S` is an equivalence. The pullbacks can be given
by any pullback squares. -/
theorem categoricalEquivalences_of_isPullback {T X' Y' : SSet.{u}} [S.Quasicategory]
    [T.Quasicategory] (hp : quasicategoryIsofibrations p) (hq : quasicategoryIsofibrations q)
    (w : F ≫ q = p) (hF : categoricalEquivalences F) {b : T ⟶ S} {j : X' ⟶ X} {j' : Y' ⟶ Y}
    {p' : X' ⟶ T} {q' : Y' ⟶ T} (sq : IsPullback j p' p b) (sq' : IsPullback j' q' q b)
    {F' : X' ⟶ Y'} (h : F' ≫ q' = p') (h' : F' ≫ j' = j ≫ F) : categoricalEquivalences F' :=
  HigherToposTheory.categoricalEquivalences_of_pullbackMap (r := 𝟙 T) (p := 𝟙 S) (q := F)
    sq.flip sq'.flip hp hq (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, w]) (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _) hF
    (by rw [h, Category.comp_id]) h'

/-- A square that is a pullback along a point is isomorphic to the fiber over this point. -/
private theorem isPullback_fiber {P : SSet.{u}} (hP : IsTerminal P) {t : P ⟶ S} {s : S _⦋0⦌}
    (ht : (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) = hP.from _ ≫ t) (p : X ⟶ S) :
    IsPullback (pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) (hP.from _) p t := by
  have : IsIso (hP.from (Δ[0] : SSet.{u})) :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, hP.hom_ext _ _⟩
  exact IsPullback.of_iso (IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (Iso.refl _) (Iso.refl _) (asIso (hP.from (Δ[0] : SSet.{u}))) (Iso.refl _)
    (by simp) (hP.hom_ext _ _) (by simp) (by simpa using ht)

/-- The map of fibers over a point can be computed with any pullback squares. -/
private theorem categoricalEquivalences_baseChangeMap_iff (w : F ≫ q = p) {X₀ Y₀ P : SSet.{u}}
    (hP : IsTerminal P) {t : P ⟶ S} {s : S _⦋0⦌}
    (ht : (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) = hP.from _ ≫ t) {j : X₀ ⟶ X} {j' : Y₀ ⟶ Y}
    (sq : IsPullback j (hP.from _) p t) (sq' : IsPullback j' (hP.from _) q t) {m : X₀ ⟶ Y₀}
    (hm : m ≫ j' = j ≫ F) : categoricalEquivalences m ↔
      categoricalEquivalences (baseChangeMap w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := by
  have s₁ := isPullback_fiber hP ht p
  have s₂ := isPullback_fiber hP ht q
  have e : (sq.isoIsPullback _ _ s₁).hom ≫ baseChangeMap w (SSet.const s) =
      m ≫ (sq'.isoIsPullback _ _ s₂).hom := by
    refine s₂.hom_ext ?_ (hP.hom_ext _ _)
    rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, IsPullback.isoIsPullback_hom_fst,
      Category.assoc, IsPullback.isoIsPullback_hom_fst, hm]
  rw [← MorphismProperty.cancel_left_of_respectsIso categoricalEquivalences
    (sq.isoIsPullback _ _ s₁).hom (baseChangeMap w _), e,
    MorphismProperty.cancel_right_of_respectsIso categoricalEquivalences m]

/-- Every edge of an opposite simplicial set is the opposite of an edge. -/
private theorem exists_opEdgeMap_eq {Z : SSet.{u}} (d : (Δ[1] : SSet.{u}) ⟶ Z.op) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ Z, opEdgeMap e = d := by
  let ff : SSet.opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  refine ⟨ff.preimage ((stdSimplex.opIso ⦋1⦌).hom ≫ d), ?_⟩
  change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (ff.preimage _) = d
  rw [ff.map_preimage, Iso.inv_hom_id_assoc]

/-- A map between coCartesian fibrations over `S` that preserves coCartesian edges is an equivalence
if it is an equivalence on the fiber over each vertex of `S`. -/
theorem categoricalEquivalences_of_forall_fiber (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) (w : F ≫ q = p)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
    (h : ∀ s : S _⦋0⦌, categoricalEquivalences
      (baseChangeMap w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) : categoricalEquivalences F := by
  rw [← categoricalEquivalences_op_iff,
    ← HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  subst w
  let B := SSet.opFunctor.{u}
  have : B.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hp' : HigherToposTheory.IsCartesianFibration (B.map F ≫ B.map q) := by
    rw [← Functor.map_comp]
    exact hp
  refine HigherToposTheory.categoricalEquivalence_of_cartesianFibration_vertexFibers (B.map F)
    (B.map q) hp' hq (fun e he ↦ ?_) fun z ↦ ?_
  · obtain ⟨e, rfl⟩ := exists_opEdgeMap_eq e
    rw [← opEdgeMap_comp]
    refine hF e ?_
    rw [← Functor.map_comp] at he
    exact he
  · rw [HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
    let s : S _⦋0⦌ := opObjEquiv z
    have hP : IsTerminal (B.obj Δ[0]) := IsTerminal.isTerminalObj B _ stdSimplex.isTerminalObj₀
    have hz : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S.op) = hP.from _ ≫ B.map (SSet.const s) := by
      have : B.map (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) = SSet.const z := rfl
      rw [this, SSet.comp_const]
    have sq := (IsPullback.of_hasPullback (F ≫ q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).map B
    have sq' := (IsPullback.of_hasPullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).map B
    rw [hP.hom_ext (B.map (pullback.snd _ _)) (hP.from _)] at sq sq'
    rw [Functor.map_comp] at sq
    refine (categoricalEquivalences_baseChangeMap_iff rfl hP hz sq sq'
      (m := B.map (baseChangeMap rfl (SSet.const s))) ?_).1
        ((categoricalEquivalences_op_iff _).2 (h s))
    rw [← Functor.map_comp, baseChangeMap_fst, Functor.map_comp]

end HigherAlgebra.Quasicategory
