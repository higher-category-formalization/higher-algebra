module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter6.FiberwiseLocalization

/-!
# Colocalizing edges in the fibers of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration of quasicategories and `P` a property of the objects of
`X` that is preserved along `p`-coCartesian edges. An edge of a fiber of `p` that is colocalizing
for the objects of the fiber with `P` is colocalizing for all objects of `X` with `P`
(`IsColocalizing.map_strictFiber`).

The proof passes to the opposite quasicategories. There a colocalizing edge is a localization
morphism (`isColocalizing_iff_isLocalizationMorphism`), and the statement for localization morphisms
in the fibers of a Cartesian fibration is known.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsLocalizationMorphism
  geometricHomOppositeIso homotopyEnrichmentEdge homotopyHomPrecompose opEdge
  rightMappingSpaceHomotopyIso toSimplicialGeometricHomotopyCategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}}

section Localization

variable [X.Quasicategory]

private theorem isIso_geometricMap_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toSimplicialGeometricHomotopyCategory.map f) ↔ IsIso (toKanHomotopyCategory.map f) := by
  let L₁ := toSimplicialGeometricHomotopyCategory.{u}
  let L₂ := toKanHomotopyCategory.{u}
  let W := HigherToposTheory.simplicialGeometricWeakEquivalences.{u}
  exact (isIso_iff_of_reflects_iso (L₁.map f) (Localization.uniq L₁ L₂ W).functor).symm.trans
    (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ W) f)

/-- An edge is a localization morphism if its target has the property and postcomposition with its
reversal in the opposite quasicategory is an equivalence. -/
private theorem isLocalizationMorphism_iff [X.op.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {a b : X _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ↔
      P (HomotopyCategory.mk b) ∧ ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
        IsIso (toKanHomotopyCategory.map
          (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e))) := by
  rw [HigherToposTheory.isLocalizationMorphism_iff_isIso_precompose_edge]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have h₁ := HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose (opObjEquiv.symm z)
    (opEdge e)
  have h₂ := HigherToposTheory.geometricHomOppositeIso_postcompose (c := z)
    (homotopyEnrichmentEdge (opEdge e))
  rw [HigherToposTheory.geometricHomOppositeIso_edge] at h₂
  let α (c : X _⦋0⦌) := rightMappingSpaceHomotopyIso (opObjEquiv.symm z) (opObjEquiv.symm c) ≪≫
    geometricHomOppositeIso c z
  have w : toSimplicialGeometricHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e)) ≫ (α a).hom =
        (α b).hom ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
          (HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex X z) := by
    simp only [α, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  rw [← isIso_geometricMap_iff, ← isIso_comp_right_iff _ (α a).hom, w, isIso_comp_left_iff]

/-- The property of the objects of the opposite quasicategory given by a property of the objects. -/
private def opProperty (P : ObjectProperty X.HomotopyCategory) :
    ObjectProperty X.op.HomotopyCategory :=
  fun c ↦ P (HomotopyCategory.mk (opObjEquiv (HomotopyCategory.objEquiv c)))

private theorem isColocalizing_iff_isLocalizationMorphism (P : ObjectProperty X.HomotopyCategory)
    {d x : X _⦋0⦌} (e : Edge d x) : (P (HomotopyCategory.mk d) ∧ IsColocalizing P e) ↔
      IsLocalizationMorphism (opProperty P) (SSet.yonedaEquiv.symm (opEdge e).edge) := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : X.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  rw [isLocalizationMorphism_iff, isColocalizing_iff]
  refine and_congr Iff.rfl ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
    exact (isIso_map_postcompose_opEdge_iff z e).2 (h z hz)
  · exact (isIso_map_postcompose_opEdge_iff z e).1 (h (opObjEquiv.symm z) hz)

end Localization

private theorem exists_opEdge_eq {a b : X _⦋0⦌}
    (g : Edge (X := X.op) (opObjEquiv.symm b) (opObjEquiv.symm a)) :
    ∃ e : Edge a b, opEdge e = g :=
  ⟨Edge.mk (opObjEquiv g.edge) (by simp [δ_opObjEquiv, g.tgt_eq])
    (by simp [δ_opObjEquiv, g.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

private theorem opEdgeMap_yonedaEquiv_symm (f : X _⦋1⦌) :
    LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm f) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (LeanFormalizations.Quasicategories.yonedaEquiv_map_op _).trans
    (congrArg opObjEquiv.symm (Equiv.apply_symm_apply _ _))

private theorem yonedaEquiv_symm_vertices {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  constructor
  · have h := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h
  · have h := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h

private theorem isPullback_op {S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    IsPullback (opFunctor.map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
      (stdSimplex.isTerminalObj₀.from _) (opFunctor.map p)
      (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ S.op) := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  refine IsPullback.of_iso ((IsPullback.of_hasPullback p
    (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).map opFunctor) (Iso.refl _) (Iso.refl _)
      (stdSimplex.opIso ⦋0⦌) (Iso.refl _) (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, SSet.comp_const]
  rfl

/-- Let `P` be a property of the objects of `X` that is preserved along `p`-coCartesian edges. An
edge of a fiber of the coCartesian fibration `p` whose source has the property and that is
colocalizing for the objects of the fiber with `P` is colocalizing for all objects with `P`. -/
theorem IsColocalizing.map_strictFiber [X.Quasicategory] {S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) {P : ObjectProperty X.HomotopyCategory}
    (hP : ∀ {x y : X _⦋0⦌} (e : Edge x y), IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) →
      P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y))
    {s : S _⦋0⦌} [(strictFiber p s).Quasicategory] {d x : (strictFiber p s) _⦋0⦌} {e : Edge d x}
    (hd : P (HomotopyCategory.mk ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) d)))
    (h : IsColocalizing
      (P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const s)))) e) :
    IsColocalizing P (e.map (pullback.fst p (SSet.const s))) := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (strictFiber p s).op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (strictFiber p s).op.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hp' : HigherToposTheory.IsCartesianFibration (opFunctor.map p) := hp
  have : InnerFibration (opFunctor.map p) := hp'.innerFibration
  let t := opObjEquiv.symm s
  have : (strictFiber (opFunctor.map p) t).Quasicategory := quasicategory_strictFiber t
  have : (strictFiber (opFunctor.map p) t).op.Quasicategory := HigherToposTheory.quasicategory_op
  -- The opposite of the fiber is the fiber of the opposite map.
  let θ := (isPullback_op p s).isoPullback
  have hθ : θ.hom ≫ pullback.fst _ _ = opFunctor.map (pullback.fst p (SSet.const s)) :=
    (isPullback_op p s).isoPullback_hom_fst
  have hθ₀ (z : (strictFiber p s) _⦋0⦌) : (pullback.fst (opFunctor.map p) (SSet.const t)).app
      (op ⦋0⦌) (θ.hom.app (op ⦋0⦌) (opObjEquiv.symm z)) =
        opObjEquiv.symm ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) (opObjEquiv.symm z)
  have key := hp'.isLocalizationMorphism_of_strictFiber (opProperty P) ?_ t
    (SSet.yonedaEquiv.symm ((opEdge e).map θ.hom).edge) ?_
  · refine ((isColocalizing_iff_isLocalizationMorphism P
      (e.map (pullback.fst p (SSet.const s)))).2 ?_).2
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hθ,
      SSet.yonedaEquiv_symm_comp] at key
    exact key
  · intro a ha hy
    obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
    obtain ⟨x, y, a, rfl⟩ : ∃ (x y : X.op _⦋0⦌) (a' : Edge x y), a'.edge = a :=
      ⟨_, _, Edge.mk' a, rfl⟩
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
    obtain ⟨b, rfl⟩ := exists_opEdge_eq a
    have hb : IsCocartesianEdge p (SSet.yonedaEquiv.symm b.edge) := by
      unfold IsCocartesianEdge
      rw [opEdgeMap_yonedaEquiv_symm]
      exact ha
    rw [(yonedaEquiv_symm_vertices (opEdge b)).2] at hy
    rw [(yonedaEquiv_symm_vertices (opEdge b)).1]
    exact hP b hb hy
  · refine (isLocalizationMorphism_iff _ _).2 ⟨?_, fun z hz ↦ ?_⟩
    · exact (congrArg (fun a ↦ opProperty P (HomotopyCategory.mk a)) (hθ₀ d)).mpr hd
    · obtain ⟨z, rfl⟩ : ∃ z', θ.hom.app (op ⦋0⦌) (opObjEquiv.symm z') = z :=
        ⟨opObjEquiv (θ.inv.app (op ⦋0⦌) z), by
          rw [Equiv.symm_apply_apply]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app θ.inv_hom_id (op ⦋0⦌)) z⟩
      have hz' : P (HomotopyCategory.mk ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) z)) :=
        (congrArg (fun a ↦ opProperty P (HomotopyCategory.mk a)) (hθ₀ z)).mp hz
      exact (isIso_map_postcompose_iff (isFullyFaithful_of_isIso (opFunctor.map θ.hom))
        (opObjEquiv.symm (opObjEquiv.symm z)) (opEdge (opEdge e))).1
          ((isIso_map_postcompose_opEdge_iff z e).2 (isColocalizing_iff.1 h z hz'))

end HigherAlgebra.Quasicategory
