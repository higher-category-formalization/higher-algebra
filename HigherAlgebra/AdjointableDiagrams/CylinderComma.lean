module

public import HigherAlgebra.AdjointableDiagrams.CylinderCocartesianEdges
public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Outgoing comma objects of a Cartesian cylinder

For a map `g : C ⟶ D`, take the full subcategory at the endpoint `1` of its
Cartesian cylinder. The comma object from a vertex over `0` to this subcategory
is the pullback along `g` of the undercategory in `D` at the corresponding vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero
  range_le_fullSubcategory_of_vertices
  simplicialJoin_vertex_mem_range simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeFunctor simplicialLeftConePoint simplicialUndercategory
  simplicialUndercategoryHomEquiv simplicialUndercategoryHomEquiv_naturality
  simplicialUndercategoryProjection simplicialUndercategoryProjection_homEquiv)
open HigherToposTheory.CartesianIntervalCorrespondence (correspondence targetFiberIso
  targetInclusion_sourceCoordinate)
open HigherToposTheory.PointwiseKanExtension (rightCommaLink vertexAt)
open LeanFormalizations.Quasicategories (isPullback_simplicialJoinInr_color simplicialJoinColor
  simplicialJoinInl_color stdSimplex_hom_ext_on_vertices)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

noncomputable section

variable {C D Y : SSet.{u}} (g : C ⟶ D)

/-- The vertices over the endpoint `1` of the interval. -/
@[expose] def targetProperty : ObjectProperty (cylinder g).HomotopyCategory :=
  fun x ↦ (projection g).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = stdSimplex.obj₀Equiv.symm 1

local notation "A" => fullSubcategory (cylinder g) (targetProperty g)

private theorem target_over : (A).ι ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  stdSimplex_hom_ext_on_vertices fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 x.property

private theorem target_isPullback :
    IsPullback (A).ι (stdSimplex.isTerminalObj₀.from _) (projection g) one := by
  refine IsPullback.mk' ((target_over g).trans (SSet.comp_const _ _).symm)
    (fun _ _ _ h _ ↦ (cancel_mono (A).ι).1 h) fun X a b h ↦ ?_
  have ha : Subcomplex.range a ≤ A := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
  exact ⟨Subcomplex.lift a ha, Subcomplex.lift_ι _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The full subcategory over `1` identifies with the domain of the map. -/
def targetIso : (A : SSet.{u}) ≅ C :=
  (target_isPullback g).isoPullback ≪≫ (targetFiberIso g).symm

/-- The identification respects the specified target inclusion. -/
@[reassoc]
theorem targetIso_hom_targetInclusion :
    (targetIso g).hom ≫ (correspondence g).targetInclusion = (A).ι := by
  change ((target_isPullback g).isoPullback.hom ≫ (targetFiberIso g).inv) ≫
    (targetFiberIso g).hom ≫ pullback.fst _ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, IsPullback.isoPullback_hom_fst]

private theorem targetIso_hom_comp : (targetIso g).hom ≫ g = (A).ι ≫ toBase g := by
  exact (congrArg ((targetIso g).hom ≫ ·) (targetInclusion_sourceCoordinate g).symm).trans
    (targetIso_hom_targetInclusion_assoc g (toBase g))

variable (z : (cylinder g) _⦋0⦌)

local notation "R" => rightCommaLink (targetProperty g) z
local notation "σ" => (SSet.const (NatTrans.app (toBase g) (op ⦋0⦌) z) : Δ[0] ⟶ D)

/-- Projecting the canonical comma cone to the base gives a map to its undercategory. -/
def rightCommaToUnder : R ⟶ simplicialUndercategory σ :=
  (simplicialUndercategoryHomEquiv σ R).symm
    ⟨rightCommaCone (targetProperty g) z ≫ toBase g,
      (point_rightCommaCone_assoc _ _ _).trans (SSet.const_comp _ _)⟩

private theorem rightCommaToUnder_val (a : Y ⟶ R) :
    (simplicialUndercategoryHomEquiv σ Y (a ≫ rightCommaToUnder g z)).val =
      simplicialLeftConeFunctor.map a ≫ rightCommaCone (targetProperty g) z ≫ toBase g := by
  rw [simplicialUndercategoryHomEquiv_naturality, rightCommaToUnder, Equiv.apply_symm_apply]
  rfl

private theorem rightCommaToUnder_comm :
    (rightCommaTarget (targetProperty g) z ≫ (targetIso g).hom) ≫ g =
      rightCommaToUnder g z ≫ simplicialUndercategoryProjection σ := by
  rw [Category.assoc, targetIso_hom_comp, simplicialUndercategoryProjection_homEquiv,
    rightCommaToUnder, Equiv.apply_symm_apply]
  exact (diagram_rightCommaCone_assoc _ _ _).symm

private theorem cone_isPullback (Y : SSet.{u}) :
    IsPullback (simplicialLeftConeDiagram.app Y) (stdSimplex.isTerminalObj₀.from _)
      (simplicialJoinColor Δ[0] Y) one := by
  have sq := isPullback_simplicialJoinInr_color Δ[0] Y
  rw [stdSimplex.δ_zero_eq_const] at sq
  exact sq

private theorem conePoint_color (Y : SSet.{u}) :
    simplicialLeftConePoint.app Y ≫ simplicialJoinColor Δ[0] Y =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  have h := simplicialJoinInl_color Δ[0] Y
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
  exact h

private theorem projection_eq_zero (hz : ¬ targetProperty g (vertexAt z 0)) :
    (projection g).app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 0 := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp [vertexAt, h] at hz
  generalize he : (projection g).app (op ⦋0⦌) z = w
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases k
  · rfl
  · exact (hz he).elim

private theorem diagram_map_cone (a : Y ⟶ R) :
    simplicialLeftConeDiagram.app Y ≫ simplicialLeftConeFunctor.map a ≫
      rightCommaCone (targetProperty g) z =
        (a ≫ rightCommaTarget (targetProperty g) z) ≫ (A).ι := by
  rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone, Category.assoc]
  rfl

private theorem map_cone_color (hz : ¬ targetProperty g (vertexAt z 0)) (a : Y ⟶ R) :
    (simplicialLeftConeFunctor.map a ≫ rightCommaCone (targetProperty g) z) ≫ projection g =
      simplicialJoinColor Δ[0] Y := by
  have h₀ : simplicialLeftConePoint.app Y ≫
      (simplicialLeftConeFunctor.map a ≫ rightCommaCone (targetProperty g) z) ≫ projection g =
      simplicialLeftConePoint.app Y ≫ simplicialJoinColor Δ[0] Y := by
    rw [← Category.assoc, point_comp_map_rightCommaCone, SSet.const_comp,
      projection_eq_zero g z hz, conePoint_color]
  have h₁ : simplicialLeftConeDiagram.app Y ≫
      (simplicialLeftConeFunctor.map a ≫ rightCommaCone (targetProperty g) z) ≫ projection g =
      simplicialLeftConeDiagram.app Y ≫ simplicialJoinColor Δ[0] Y := by
    rw [← Category.assoc, diagram_map_cone, Category.assoc, target_over, (cone_isPullback Y).w,
      SSet.comp_const, SSet.comp_const]
  apply stdSimplex_hom_ext_on_vertices
  intro v
  rcases simplicialJoin_vertex_mem_range Δ[0] Y v with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) y
  · exact ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) y

variable {g z}

private theorem cone_label (c : simplicialLeftCone Y ⟶ cylinder g)
    (hc : c ≫ projection g = simplicialJoinColor Δ[0] Y)
    (hd : (simplicialLeftConeDiagram.app Y ≫ c) ≫ projection g =
      SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    label (isPullback_const Y) (simplicialLeftConeDiagram.app Y ≫ c) hd =
      label (cone_isPullback Y) c hc :=
  (comp_label (cone_isPullback Y) (isPullback_const Y) _ (𝟙 _) rfl c hc hd).trans
    (Category.id_comp _)

private theorem diagram_over (c : simplicialLeftCone Y ⟶ cylinder g)
    (hc : c ≫ projection g = simplicialJoinColor Δ[0] Y) :
    (simplicialLeftConeDiagram.app Y ≫ c) ≫ projection g =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [Category.assoc, hc, (cone_isPullback Y).w, SSet.comp_const]

private theorem cone_ext {c c' : simplicialLeftCone Y ⟶ cylinder g}
    (hc : c ≫ projection g = simplicialJoinColor Δ[0] Y)
    (hc' : c' ≫ projection g = simplicialJoinColor Δ[0] Y)
    (h₀ : c ≫ toBase g = c' ≫ toBase g)
    (h₁ : simplicialLeftConeDiagram.app Y ≫ c = simplicialLeftConeDiagram.app Y ≫ c') : c = c' := by
  refine hom_ext_label (cone_isPullback Y) hc hc' h₀ ?_
  rw [← cone_label c hc (diagram_over c hc), ← cone_label c' hc' (diagram_over c' hc')]
  congr 1

private theorem exists_cone (hz : ¬ targetProperty g (vertexAt z 0))
    (c : simplicialLeftCone Y ⟶ D) (hc : simplicialLeftConePoint.app Y ≫ c = σ)
    (d : Y ⟶ (A : SSet.{u})) (hd : d ≫ (A).ι ≫ toBase g = simplicialLeftConeDiagram.app Y ≫ c) :
    ∃ c' : simplicialLeftCone Y ⟶ cylinder g, c' ≫ toBase g = c ∧
      simplicialLeftConePoint.app Y ≫ c' = SSet.const z ∧
      simplicialLeftConeDiagram.app Y ≫ c' = d ≫ (A).ι := by
  have h₁ : (d ≫ (A).ι) ≫ projection g = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Category.assoc, target_over, SSet.comp_const]
  let l := label (isPullback_const Y) (d ≫ (A).ι) h₁
  have hl : l ≫ g = simplicialLeftConeDiagram.app Y ≫ c := by
    rw [← hd, show l ≫ g = _ from label_comp (isPullback_const Y) _ h₁,
      Category.id_comp, Category.assoc]
  obtain ⟨c', hc', hb, ht⟩ := exists_hom_label (cone_isPullback Y) c l hl
  refine ⟨c', hb, ?_, ?_⟩
  · refine hom_ext_zero ?_ ?_ ?_
    · rw [Category.assoc, hc', conePoint_color]
    · rw [SSet.const_comp, projection_eq_zero g z hz]
    · rw [Category.assoc, hb, hc, SSet.const_comp]
  · refine hom_ext_label (isPullback_const Y) (diagram_over c' hc') h₁ ?_
      ((cone_label c' hc' _).trans ht)
    rw [Category.assoc, hb, Category.assoc, hd]

variable (g z)

/-- The outgoing comma object at a vertex over `0` is the pullback of the
undercategory in `D` along `g`, compatibly with the projection to `C`. -/
theorem isPullback_rightCommaTarget (hz : ¬ targetProperty g (vertexAt z 0)) :
    IsPullback (rightCommaTarget (targetProperty g) z ≫ (targetIso g).hom)
      (rightCommaToUnder g z) g (simplicialUndercategoryProjection σ) := by
  refine IsPullback.mk' (rightCommaToUnder_comm g z) ?_ ?_
  · intro Y a b h₁ h₂
    apply rightCommaLink_hom_ext
    refine cone_ext (map_cone_color g z hz a) (map_cone_color g z hz b) ?_ ?_
    · rw [Category.assoc, Category.assoc, ← rightCommaToUnder_val, ← rightCommaToUnder_val, h₂]
    · rw [diagram_map_cone, diagram_map_cone]
      rw [← Category.assoc, ← Category.assoc] at h₁
      rw [(cancel_mono (targetIso g).hom).1 h₁]
  · intro Y a b h
    let c := simplicialUndercategoryHomEquiv σ Y b
    have hd : (a ≫ (targetIso g).inv) ≫ (A).ι ≫ toBase g =
        simplicialLeftConeDiagram.app Y ≫ c.val := by
      rw [Category.assoc, ← targetIso_hom_comp, Iso.inv_hom_id_assoc, h,
        simplicialUndercategoryProjection_homEquiv]
      rfl
    obtain ⟨c', hb, hc, ht⟩ := exists_cone hz c.val c.property _ hd
    obtain ⟨s, hs, hs'⟩ := exists_map_comp_rightCommaCone c' _ hc ht
    refine ⟨s, ?_, ?_⟩
    · rw [← Category.assoc, hs', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · apply (simplicialUndercategoryHomEquiv σ Y).injective
      apply Subtype.ext
      rw [rightCommaToUnder_val, ← Category.assoc, hs, hb]

end

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
