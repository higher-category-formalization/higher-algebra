module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedOpposite
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Left marked anodyne maps

A map of marked simplicial sets is left marked anodyne if its opposite is marked anodyne. Marked
anodyne maps describe Cartesian fibrations by a lifting property. In the same way left marked
anodyne maps describe coCartesian fibrations.

* `leftMarkedAnodyne_rlp_iff`: a map `p : X ⟶ Y` has the right lifting property for left marked
  anodyne maps if and only if it is an inner fibration, the marked edges of `X` are the
  `p`-coCartesian edges with marked image, and marked edges of `Y` lift to marked edges of `X` with
  a given source.
* `leftMarkedAnodyne_pushoutObjObj`: the pushout product of a left marked anodyne map and a
  cofibration is left marked anodyne.
* `leftMarkedAnodyne_sharp_map`: a left anodyne map with all edges marked is left marked anodyne.
* `exists_generators_leftMarkedAnodyne`: a set of left marked anodyne maps detects the right lifting
  property.

All of this is deduced from the results on marked anodyne maps by passing to opposites.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- The maps of marked simplicial sets whose opposite is marked anodyne. -/
def leftMarkedAnodyne : MorphismProperty MarkedSSet.{u} :=
  markedAnodyne.{u}.inverseImage oppositeFunctor

instance : leftMarkedAnodyne.{u}.RespectsIso :=
  inferInstanceAs ((markedAnodyne.{u}.inverseImage oppositeFunctor).RespectsIso)

private instance : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor

/-- The opposite of a map is left marked anodyne if and only if the map is marked anodyne. -/
theorem leftMarkedAnodyne_oppositeFunctor_map_iff {A B : MarkedSSet.{u}} (i : A ⟶ B) :
    leftMarkedAnodyne (oppositeFunctor.map i) ↔ markedAnodyne i :=
  markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk (oppositeFunctorCompIso.app A)
    (oppositeFunctorCompIso.app B) (oppositeFunctorCompIso.hom.naturality i).symm :
      Arrow.mk (oppositeFunctor.map (oppositeFunctor.map i)) ≅ Arrow.mk i)

/-- A left marked anodyne map is a monomorphism of simplicial sets. -/
theorem mono_hom_of_leftMarkedAnodyne {A B : MarkedSSet.{u}} {i : A ⟶ B}
    (hi : leftMarkedAnodyne i) : Mono i.hom := by
  have h : Mono (opFunctor.{u}.map i.hom) := markedAnodyne_le_cofibrations _ hi
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact opFunctor.{u}.mono_of_mono_map h

/-! ### Pushout products -/

/-- The pushout product of a left marked anodyne map and a cofibration is left marked anodyne. -/
theorem leftMarkedAnodyne_pushoutObjObj {A B C D : MarkedSSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (hf : leftMarkedAnodyne f) (hg : cofibrations g)
    (sq : (curriedTensor MarkedSSet.{u}).PushoutObjObj f g) : leftMarkedAnodyne sq.ι := by
  let F := oppositeFunctor.{u}
  let e (X Y : MarkedSSet.{u}) : F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y := prodComparisonIso F X Y
  let Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj (F.map f) (F.map g) :=
    { pt := F.obj sq.pt
      inl := (e _ _).inv ≫ F.map sq.inl
      inr := (e _ _).inv ≫ F.map sq.inr
      isPushout := by
        refine IsPushout.of_iso (sq.isPushout.map F) (e _ _) (e _ _) (e _ _) (Iso.refl _)
          ?_ ?_ ?_ ?_
        · exact prodComparison_natural _ _ _
        · exact prodComparison_natural _ _ _
        · exact (Category.comp_id _).trans (by simp)
        · exact (Category.comp_id _).trans (by simp)
      ι := F.map sq.ι ≫ (e _ _).hom
      inl_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, sq.inl_ι, Iso.inv_comp_eq]
        exact prodComparison_natural _ _ _
      inr_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, sq.inr_ι, Iso.inv_comp_eq]
        exact prodComparison_natural _ _ _ }
  have hg' : cofibrations (F.map g) := by
    rw [cofibrations_iff] at hg ⊢
    have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
    exact inferInstanceAs (Mono (opFunctor.map g.hom))
  exact (markedAnodyne.cancel_right_of_respectsIso _ _).1 (markedAnodyne_pushoutObjObj_ι hf hg' Q)

/-- The pushout product of a cofibration and a left marked anodyne map is left marked anodyne. -/
theorem leftMarkedAnodyne_pushoutObjObj' {A B C D : MarkedSSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (hf : cofibrations f) (hg : leftMarkedAnodyne g)
    (sq : (curriedTensor MarkedSSet.{u}).PushoutObjObj f g) : leftMarkedAnodyne sq.ι := by
  let Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj g f :=
    { pt := sq.pt
      inl := (β_ _ _).hom ≫ sq.inr
      inr := (β_ _ _).hom ≫ sq.inl
      isPushout := by
        refine IsPushout.of_iso sq.isPushout.flip (β_ _ _) (β_ _ _) (β_ _ _) (Iso.refl _)
          ?_ ?_ ?_ ?_
        · exact BraidedCategory.braiding_naturality_right _ _
        · exact BraidedCategory.braiding_naturality_left _ _
        · exact (Category.comp_id _).trans (by simp)
        · exact (Category.comp_id _).trans (by simp)
      ι := sq.ι ≫ (β_ _ _).hom
      inl_ι := by simp [Functor.PushoutObjObj.inr_ι_assoc]
      inr_ι := by simp [Functor.PushoutObjObj.inl_ι_assoc] }
  exact (leftMarkedAnodyne.cancel_right_of_respectsIso _ _).1
    (leftMarkedAnodyne_pushoutObjObj hg hf Q)

/-- The product of a left marked anodyne map with a marked simplicial set is left marked anodyne. -/
theorem leftMarkedAnodyne_whiskerRight {A B : MarkedSSet.{u}} {f : A ⟶ B}
    (hf : leftMarkedAnodyne f) (K : MarkedSSet.{u}) : leftMarkedAnodyne (f ▷ K) :=
  let F := oppositeFunctor.{u}
  (markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk (prodComparisonIso F A K) (prodComparisonIso F B K)
    (prodComparison_natural_whiskerRight F f).symm)).2 (markedAnodyne_whiskerRight hf (F.obj K))

/-- A left anodyne map with all edges marked is left marked anodyne. -/
theorem leftMarkedAnodyne_sharp_map {K L : SSet.{u}} (j : K ⟶ L)
    (hj : LeanFormalizations.Quasicategories.leftAnodyneExtensions j) :
    leftMarkedAnodyne (sharp.map j) :=
  (markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk (sharpOppositeIso _) (sharpOppositeIso _)
    (MarkedSSet.hom_ext rfl) : Arrow.mk (oppositeFunctor.map (sharp.map j)) ≅
      Arrow.mk (sharp.map (opFunctor.map j)))).2 (markedAnodyne_sharp_map_of_rightAnodyne
        ((LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions
          j).1 hj))

/-! ### The right lifting property -/

/-- Lifting for left marked anodyne maps is lifting of the opposite map for marked anodyne maps. -/
theorem leftMarkedAnodyne_rlp_iff_oppositeFunctor {X Y : MarkedSSet.{u}} (p : X ⟶ Y) :
    leftMarkedAnodyne.rlp p ↔ markedAnodyne.rlp (oppositeFunctor.map p) := by
  constructor
  · intro h A B i hi
    exact (hasLiftingProperty_oppositeFunctor_map_iff i p).1
      (h _ ((leftMarkedAnodyne_oppositeFunctor_map_iff i).2 hi))
  · intro h A B i hi
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (oppositeFunctorCompIso.app A) (oppositeFunctorCompIso.app B)
        (oppositeFunctorCompIso.hom.naturality i).symm :
          Arrow.mk (oppositeFunctor.map (oppositeFunctor.map i)) ≅ Arrow.mk i) p).1
      ((hasLiftingProperty_oppositeFunctor_map_iff _ p).2 (h _ hi))

/-- A set of left marked anodyne maps detects the right lifting property for all left marked
anodyne maps. -/
theorem exists_generators_leftMarkedAnodyne : ∃ (G : MorphismProperty MarkedSSet.{u})
    (_ : IsSmall.{u} G), G ≤ leftMarkedAnodyne ∧ G.rlp = leftMarkedAnodyne.rlp := by
  obtain ⟨G, _, -, hG⟩ := exists_hasSmallObjectArgument_weakSaturation_eq_markedAnodyne.{u}
  have hG' : G ≤ markedAnodyne := hG ▸ le_weakSaturation G
  let m (k : Shrink.{u} G.toSet) : Arrow MarkedSSet.{u} := ((equivShrink _).symm k).1
  let G' : MorphismProperty MarkedSSet.{u} := .ofHoms fun k ↦ oppositeFunctor.map (m k).hom
  have h : G' ≤ leftMarkedAnodyne := by
    rintro _ _ _ ⟨k⟩
    exact (leftMarkedAnodyne_oppositeFunctor_map_iff _).2 (hG' _ ((equivShrink _).symm k).2)
  refine ⟨G', inferInstance, h, le_antisymm (fun X Y p hp ↦ ?_) (antitone_rlp h)⟩
  rw [leftMarkedAnodyne_rlp_iff_oppositeFunctor, ← hG, rlp_weakSaturation]
  intro A B i hi
  rw [← hasLiftingProperty_oppositeFunctor_map_iff]
  let k := equivShrink _ (⟨Arrow.mk i, hi⟩ : G.toSet)
  have hk : m k = Arrow.mk i := congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  have key : HasLiftingProperty (oppositeFunctor.map (m k).hom) p := hp _ ⟨k⟩
  rw [hk] at key
  exact key

/-- Edges of `X` and edges of the opposite of `X`. -/
private def edgeOp (X : SSet.{u}) : ((Δ[1] : SSet.{u}) ⟶ X) ≃ ((Δ[1] : SSet.{u}) ⟶ X.op) :=
  yonedaEquiv.trans (opObjEquiv.symm.trans yonedaEquiv.symm)

private def vertexOp (X : SSet.{u}) : ((Δ[0] : SSet.{u}) ⟶ X) ≃ ((Δ[0] : SSet.{u}) ⟶ X.op) :=
  yonedaEquiv.trans (opObjEquiv.symm.trans yonedaEquiv.symm)

private theorem edgeOp_eq {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) : edgeOp X e = opEdgeMap e :=
  unopEdge_injective (((edgeOp X).symm_apply_apply e).trans (unopEdge_opEdgeMap e).symm)

private theorem edgeOp_comp {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOp X e ≫ opFunctor.map p = edgeOp Y (e ≫ p) := by
  apply yonedaEquiv.injective
  simp [edgeOp, yonedaEquiv_comp, opFunctor_map]

private theorem vertexOp_comp {X Y : SSet.{u}} (p : X ⟶ Y) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    vertexOp X x ≫ opFunctor.map p = vertexOp Y (x ≫ p) := by
  apply yonedaEquiv.injective
  simp [vertexOp, yonedaEquiv_comp, opFunctor_map]

private theorem δ_zero_edgeOp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ 0 ≫ edgeOp X e = vertexOp X (stdSimplex.δ 1 ≫ e) := by
  apply yonedaEquiv.injective
  simp only [vertexOp, edgeOp, Equiv.trans_apply, Equiv.apply_symm_apply,
    stdSimplex.yonedaEquiv_δ_comp, op_δ]
  rfl

private theorem mem_marked_edgeOp (X : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ X.obj) :
    edgeOp X.obj e ∈ (oppositeFunctor.obj X).marked ↔ e ∈ X.marked := by
  rw [edgeOp_eq]
  exact iff_of_eq (congrArg (· ∈ X.marked) (unopEdge_opEdgeMap e))

/-- A map `p : X ⟶ Y` has the right lifting property for left marked anodyne maps if and only if
it is an inner fibration, the marked edges of `X` are the `p`-coCartesian edges with marked image,
and every marked edge of `Y` that starts at the image of a vertex `x` lifts to a marked edge that
starts at `x`. -/
theorem leftMarkedAnodyne_rlp_iff {X Y : MarkedSSet.{u}} (p : X ⟶ Y) :
    leftMarkedAnodyne.rlp p ↔ InnerFibration p.hom ∧
      (∀ e, e ∈ X.marked ↔ e ≫ p.hom ∈ Y.marked ∧ IsCocartesianEdge p.hom e) ∧
      ∀ (x : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ Y.obj),
        e ∈ Y.marked → stdSimplex.δ 1 ≫ e = x ≫ p.hom →
          ∃ e' ∈ X.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ p.hom = e := by
  rw [leftMarkedAnodyne_rlp_iff_oppositeFunctor, rlp_markedAnodyne_iff]
  have hi : InnerFibration (oppositeFunctor.map p).hom ↔ InnerFibration p.hom := by
    rw [innerFibration_iff, innerFibration_iff]
    exact (LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p.hom).symm
  have hm (e : (Δ[1] : SSet.{u}) ⟶ X.obj) : edgeOp X.obj e ≫ opFunctor.map p.hom ∈
      (oppositeFunctor.obj Y).marked ↔ e ≫ p.hom ∈ Y.marked :=
    (iff_of_eq (congrArg (· ∈ (oppositeFunctor.obj Y).marked) (edgeOp_comp p.hom e))).trans
      (mem_marked_edgeOp Y _)
  have hc (e : (Δ[1] : SSet.{u}) ⟶ X.obj) : IsCartesianEdge (opFunctor.map p.hom)
      (edgeOp X.obj e) ↔ IsCocartesianEdge p.hom e := by
    rw [edgeOp_eq]
    exact Iff.rfl
  have hs (x : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ Y.obj) :
      stdSimplex.δ 0 ≫ edgeOp Y.obj e = vertexOp X.obj x ≫ opFunctor.map p.hom ↔
        stdSimplex.δ 1 ≫ e = x ≫ p.hom := by
    rw [δ_zero_edgeOp, vertexOp_comp, (vertexOp _).injective.eq_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hi.1 h₁, fun e ↦ ?_, fun x e he hx ↦ ?_⟩
    · exact (mem_marked_edgeOp X e).symm.trans ((h₂ _).trans (and_congr (hm e) (hc e)))
    · obtain ⟨e', he', h₄, h₅⟩ := h₃ (vertexOp _ x) (edgeOp _ e) ((mem_marked_edgeOp Y e).2 he)
        ((hs x e).2 hx)
      obtain ⟨e', rfl⟩ := (edgeOp _).surjective e'
      exact ⟨e', (mem_marked_edgeOp X e').1 he',
        (vertexOp _).injective ((δ_zero_edgeOp e').symm.trans h₄),
        (edgeOp _).injective ((edgeOp_comp p.hom e').symm.trans h₅)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hi.2 h₁, (edgeOp X.obj).forall_congr_right.1 fun e ↦ ?_,
      (vertexOp X.obj).forall_congr_right.1 fun x ↦
        (edgeOp Y.obj).forall_congr_right.1 fun e he hx ↦ ?_⟩
    · exact (mem_marked_edgeOp X e).trans ((h₂ e).trans (and_congr (hm e) (hc e)).symm)
    · obtain ⟨e', he', h₄, h₅⟩ := h₃ x e ((mem_marked_edgeOp Y e).1 he) ((hs x e).1 hx)
      exact ⟨edgeOp _ e', (mem_marked_edgeOp X e').2 he',
        (δ_zero_edgeOp e').trans (congrArg _ h₄), (edgeOp_comp p.hom e').trans (congrArg _ h₅)⟩

end HigherAlgebra
