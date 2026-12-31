module

public import HigherAlgebra.Operad.Tuples
public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.KanBasePullback
import HigherAlgebra.SimplicialSet.VertexFiberComparison
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Two fiber tests for the tuple comparison

For a categorical fibration with Kan comparison target, the fibers at
objects in the target are the strict fibers of the slice map at active arrows.

For a map between categorical fibrations over the arity nerve, use the
projections of both sides to the groupoid of tuples. Their vertex fibers
compute homotopy fibers even when the comparison target is not Kan.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Tuples

open LeanFormalizations.Quasicategories (vertexFiberMap)
open scoped SSet.modelCategoryQuillen

-- Apply the general Kan base result used for HA 2.3.3.13 to a single vertex.
private theorem vertexSquare {Y X : SSet.{u}} [X.KanComplex] (θ : Y ⟶ X)
    (hθ : SimplicialMap.IsCategoricalFibration θ) (x : X _⦋0⦌) :
    letI := kanQuillenModelCategory.{u}
    IsHomotopyPullback (IsPullback.of_hasPullback θ (SSet.const x : Δ[0] ⟶ X)).toCommSq := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact isHomotopyPullback_of_categoricalFibration_of_kan (IsPullback.of_hasPullback _ _) hθ

/-- Strict fibers of a base-changed map are the original strict fibers. -/
private theorem contractibleFiber {X Y B K : SSet.{u}} (g : X ⟶ Y) (q : Y ⟶ B)
    (t : K ⟶ B) (y : (pullback q t) _⦋0⦌) :
    IsWeaklyContractible (pullback (baseChangeMap (p := g ≫ q) (q := q) (r := g) rfl t)
      (SSet.const y : Δ[0] ⟶ pullback q t)) ↔
    IsWeaklyContractible (pullback g
      (SSet.const ((pullback.fst q t).app (op ⦋0⦌) y) : Δ[0] ⟶ Y)) := by
  let w : g ≫ q = g ≫ q := rfl
  have h := (IsPullback.of_hasPullback (baseChangeMap w t)
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _)).paste_horiz (isPullback_baseChangeMap w t)
  rw [SSet.const_comp] at h
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
      h.isoPullback.hom).2 (by infer_instance))

/-- The vertices seen by the tuple projection are exactly those over active arrows. -/
private theorem atAllTuples {Y : SSet.{u}} {b : FinitePointed.nerve.{u} _⦋0⦌}
    (q : Y ⟶ sliceAt b) (P : Y _⦋0⦌ → Prop) :
    (∀ y : (pullback q (tupleInclusion b)) _⦋0⦌,
      P ((pullback.fst q (tupleInclusion b)).app (op ⦋0⦌) y)) ↔
      ∀ a : Y _⦋0⦌, isActiveVertex (q.app (op ⦋0⦌) a) → P a := by
  constructor
  · intro h a ha
    let v := equivalenceCoreVertex (q.app (op ⦋0⦌) a)
    have hv : v ∈ (tuples b).obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero _ v).2 ha
    let x : (tuples b : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
    have w : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y) ≫ q = SSet.const x ≫ tupleInclusion b := by
      rw [SSet.const_comp, SSet.const_comp]
      rfl
    specialize h (SSet.yonedaEquiv (pullback.lift _ _ w))
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const] at h
    exact h
  · intro h y
    apply h
    let x := (pullback.snd q (tupleInclusion b)).app (op ⦋0⦌) y
    rw [← NatTrans.comp_app_apply, pullback.condition]
    exact (mem_fullSubcategory_obj_zero _ x.val).1 x.property

variable {O C : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)
variable (c : C _⦋0⦌)

/-- In the categorical fibration case with Kan target, the comparison
is a weak homotopy equivalence exactly when the fibers at active arrows
into the image of c are weakly contractible. -/
public theorem comparison_iff_contractible (hf : categoricalFibrations f)
    (hK : (pullback (onSlice p (f.app (op ⦋0⦌) c))
      (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))).KanComplex) :
    simplicialGeometricWeakEquivalences
      (comparison p f c (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))) ↔
      ∀ a : (sliceAt (f.app (op ⦋0⦌) c)) _⦋0⦌,
        isActiveVertex ((onSlice p (f.app (op ⦋0⦌) c)).app (op ⦋0⦌) a) →
        IsWeaklyContractible (pullback (onSlice f c) (SSet.const a : Δ[0] ⟶ _)) := by
  let x := f.app (op ⦋0⦌) c
  let t := tupleInclusion (p.app (op ⦋0⦌) x)
  have : (pullback (onSlice p x) t).KanComplex := hK
  have hθ : categoricalFibrations (comparison p f c t) :=
    categoricalFibrations_restrictOvercategoryMap
      (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f) (SSet.const_comp _ p) hf _
  -- The base is Kan by hypothesis. No fibrancy of the total space is needed.
  have hsq := vertexSquare (comparison p f c t)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hθ)
  refine (HigherAlgebra.SimplicialSet.geometricWeakEquivalence_iff_weaklyContractible_fibers
    hsq).trans ?_
  exact (forall_congr' fun y ↦ contractibleFiber (onSlice f c) (onSlice p x) t y).trans
    (atAllTuples (onSlice p x) fun a ↦
      IsWeaklyContractible (pullback (onSlice f c) (SSet.const a : Δ[0] ⟶ sliceAt x)))

/-- Pasting pullback squares identifies the fiber map with the comparison
at the selected vertex. Both projections agree, including the map to the point. -/
private theorem fibers {K : SSet.{u}} (t : K ⟶ sliceAt ((f ≫ p).app (op ⦋0⦌) c)) (x : K _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (vertexFiberMap _ _ (comparison p f c t) (pullback.lift_snd _ _ _) (SSet.const x)) ↔
    simplicialGeometricWeakEquivalences
      (comparison p f c (SSet.const (t.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ _)) := by
  rw [← SSet.const_comp x t]
  apply simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
  refine Arrow.isoMk
    (pullbackLeftPullbackSndIso (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c)) t (SSet.const x))
    (pullbackLeftPullbackSndIso (onSlice p (f.app (op ⦋0⦌) c)) t (SSet.const x)) ?_
  apply pullback.hom_ext <;>
    simp only [Arrow.mk_hom, Category.assoc, comparison, vertexFiberMap, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullbackLeftPullbackSndIso_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd]

/-- Test over the tuple groupoid using its individual vertices. Only the two
maps to the arity nerve must be categorical fibrations. -/
public theorem comparison_iff_active (hp : categoricalFibrations p) (hq : categoricalFibrations (f ≫ p)) :
    simplicialGeometricWeakEquivalences
      (comparison p f c (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))) ↔
    ∀ (α : (sliceAt ((f ≫ p).app (op ⦋0⦌) c)) _⦋0⦌), isActiveVertex α →
      simplicialGeometricWeakEquivalences (comparison p f c (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _)) := by
  let b := (f ≫ p).app (op ⦋0⦌) c
  let t := tupleInclusion b
  have ht := kanComplex b
  have h₁ : categoricalFibrations (onSlice (f ≫ p) c) :=
    HigherAlgebra.Quasicategory.categoricalFibrations_overcategoryMap (SSet.const_comp c (f ≫ p)) hq
  have h₂ : categoricalFibrations (onSlice p (f.app (op ⦋0⦌) c)) :=
    HigherAlgebra.Quasicategory.categoricalFibrations_overcategoryMap (SSet.const_comp _ p) hp
  let P := pullback.snd (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c)) t
  let Q := pullback.snd (onSlice p (f.app (op ⦋0⦌) c)) t
  have hP : SimplicialMap.IsCategoricalFibration P :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations P).2
      (categoricalFibrations.pullback_snd _ t h₁)
  have hQ : SimplicialMap.IsCategoricalFibration Q :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations Q).2
      (categoricalFibrations.pullback_snd _ t h₂)
  refine (HigherAlgebra.SimplicialSet.geometricWeakEquivalence_iff_vertexFiberMap
    (p := P) (q := Q) (comparison p f c t) (pullback.lift_snd _ _ _)
    (vertexSquare P hP)
    (vertexSquare Q hQ)).trans ?_
  constructor
  · intro h α hα
    let v := equivalenceCoreVertex α
    have hv : v ∈ (tuples b).obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero _ v).2 hα
    let x : (tuples b : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
    exact (fibers p f c t x).1 (h x)
  · intro h x
    apply (fibers p f c t x).2
    exact h _ ((mem_fullSubcategory_obj_zero _ x.val).1 x.property)

end HigherAlgebra.Operad.Tuples
