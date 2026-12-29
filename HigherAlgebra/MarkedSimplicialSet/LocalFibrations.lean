module

public import HigherAlgebra.MarkedSimplicialSet.CotensorLifting
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Maps between local marked simplicial sets over a base

Let `S` be a quasicategory and `T` a set of edges of `S` that contains the degenerate edges and the
invertible edges. An object `Z` of `MarkedOver T` is local for the left marked anodyne maps if and
only if `Z ⟶ S` is an inner fibration, the marked edges are the coCartesian edges over `T`, and all
edges in `T` have coCartesian lifts with given source
(`isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge`).

We show that a map `F : X ⟶ Y` between local objects has the right lifting property for the left
marked anodyne maps if and only if it is a categorical fibration
(`leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration`). A categorical fibration between
quasicategories is an inner fibration that lifts invertible edges with given source. Invertible
edges of `Y` are marked, which gives one direction. For the other direction let `e` be a marked edge
of `Y` that starts at the image of `x`. Choose a marked edge `a` of `X` with source `x` over the
image of `e` in `S`. The edges `F(a)` and `e` are coCartesian over the same edge of `S`, so they
differ by an invertible edge of `Y`. A lift of this invertible edge, composed with `a`, is a marked
lift of `e`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory Limits
open Opposite SSet
open HigherToposTheory (IsCocartesianEdge isIso_homMk_iff_nonempty_invStruct)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace Quasicategory

/-! ### Lifting composites -/

/-- Let `X ⟶ Y` be an inner fibration. Every composite in `Y` of the images of composable edges of
`X` is the image of a composite of these edges. -/
theorem exists_compStruct_map_eq {X Y : SSet.{u}} (F : X ⟶ Y) [InnerFibration F]
    {x y z : X _⦋0⦌} (a : Edge x y) (b : Edge y z) {c : Edge (F.app _ x) (F.app _ z)}
    (τ : Edge.CompStruct (a.map F) (b.map F) c) :
    ∃ c' : Edge x z, Nonempty (Edge.CompStruct a b c') ∧ F.app _ c'.edge = c.edge := by
  let H := horn₂₁.isPushout.{u}
  let d := H.desc (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) (by
    rw [a.δ_zero_yonedaEquiv_symm, b.δ_one_yonedaEquiv_symm])
  have hd₂ : horn₂₁.ι₀₁ ≫ d = _ := H.inl_desc _ _ _
  have hd₀ : horn₂₁.ι₁₂ ≫ d = _ := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 1).ι F (SSet.yonedaEquiv.symm τ.simplex) := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ.d₂, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ.d₀, SSet.yonedaEquiv_symm_comp]
      rfl⟩
  have : HasLiftingProperty (horn 2 1).ι F :=
    mem_innerFibrations F _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let s := SSet.yonedaEquiv sq.lift
  have h₂ : X.δ 2 s = a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc,
      sq.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₂).trans (Equiv.apply_symm_apply _ _)
  have h₀ : X.δ 0 s = b.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc,
      sq.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₀).trans (Equiv.apply_symm_apply _ _)
  have hF : F.app _ s = τ.simplex := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 1 s) ?_ ?_, ⟨Edge.CompStruct.mk s h₂ h₀ rfl⟩, ?_⟩
  · rw [← a.src_eq, ← h₂]
    exact (ConcreteCategory.congr_hom (X.δ_comp_δ (i := 1) (j := 1) le_rfl) s).symm
  · rw [← b.tgt_eq, ← h₀]
    exact ConcreteCategory.congr_hom (X.δ_comp_δ (i := 0) (j := 0) le_rfl) s
  · exact (SSet.δ_naturality_apply F _ s).trans ((congrArg (Y.δ 1) hF).trans τ.d₁)

end Quasicategory

namespace MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- An object is local for the left marked anodyne maps if and only if its map to `S` is an inner
fibration, its marked edges are the coCartesian edges over `T`, and every edge in `T` that starts at
the image of a vertex has a marked lift that starts at this vertex. -/
theorem isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge [HasTerminal (MarkedOver T)]
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) {Z : MarkedOver T} :
    IsLocal (leftMarkedAnodyneOver T) Z ↔ InnerFibration Z.obj.hom.hom ∧
      Z.obj.left.marked = {e | e ≫ Z.obj.hom.hom ∈ T ∧ IsCocartesianEdge Z.obj.hom.hom e} ∧
      ∀ (x : (Δ[0] : SSet.{u}) ⟶ Z.obj.left.obj), ∀ e ∈ T,
        stdSimplex.δ 1 ≫ e = x ≫ Z.obj.hom.hom →
          ∃ e' ∈ Z.obj.left.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ Z.obj.hom.hom = e :=
  (isLocal_leftMarkedAnodyneOver_iff hT ((isTerminalBase hT).from Z)).trans
    (leftMarkedAnodyneOver_rlp_base_iff hT _)

/-- An edge whose image is coCartesian is coCartesian for a composite if and only if it is so for
the first map. -/
private theorem isCocartesianEdge_comp_iff {X Y Z : SSet.{u}} (p : X ⟶ Y) [InnerFibration p]
    (q : Y ⟶ Z) (e : (Δ[1] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge q (e ≫ p)) :
    IsCocartesianEdge (p ≫ q) e ↔ IsCocartesianEdge p e := by
  open LeanFormalizations.Quasicategories in
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  rw [HigherToposTheory.isCocartesianEdge_iff_shared,
    isCocartesianEdge_iff_isCartesianEdge_op] at h ⊢
  rw [HigherToposTheory.isCocartesianEdge_iff_shared, isCocartesianEdge_iff_isCartesianEdge_op,
    opFunctor.map_comp]
  exact isCartesianEdge_comp_iff _ _ _ (by rwa [← opEdgeMap_comp])

variable [HasTerminal (MarkedOver T)] [S.Quasicategory]

/-- Assume that all degenerate and all invertible edges of the quasicategory `S` are in `T`. A map
between local objects has the right lifting property for the left marked anodyne maps if and only if
it is a categorical fibration. -/
theorem leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
    (hT' : ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), Nonempty e.InvStruct → SSet.yonedaEquiv.symm e.edge ∈ T)
    {X Y : MarkedOver T} (hX : IsLocal (leftMarkedAnodyneOver T) X)
    (hY : IsLocal (leftMarkedAnodyneOver T) Y) (F : X ⟶ Y) :
    (leftMarkedAnodyneOver T).rlp F ↔ IsCategoricalFibration F.hom.left.hom := by
  obtain ⟨iX, mX, lX⟩ := (isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge hT).1 hX
  obtain ⟨iY, mY, lY⟩ := (isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge hT).1 hY
  have := quasicategory_of_innerFibration X.obj.hom.hom
  have := quasicategory_of_innerFibration Y.obj.hom.hom
  let f : X.obj.left.obj ⟶ Y.obj.left.obj := F.hom.left.hom
  have hf : f ≫ Y.obj.hom.hom = X.obj.hom.hom :=
    congrArg HigherToposTheory.MarkedSSet.Hom.hom (Over.w F.hom)
  rw [leftMarkedAnodyneOver_rlp_iff, leftMarkedAnodyne_rlp_iff,
    HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations,
    categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine and_congr_right fun iF ↦ ⟨fun ⟨hm, hl⟩ a e ha ⟨I⟩ ↦ ?_, fun hF ↦ ⟨fun e ↦ ?_, ?_⟩⟩
  · have he : e ∈ Y.obj.left.marked := by
      rw [mY]
      refine ⟨?_, ?_⟩
      · have h := hT' _ ⟨I.map Y.obj.hom.hom⟩
        rwa [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply] at h
      · have := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I⟩
        have h := isCocartesianEdge_of_isIso_homMk Y.obj.hom.hom (Edge.mk' (SSet.yonedaEquiv e))
        rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h
    obtain ⟨l, hl, h₁, h₂⟩ := hl a e he ha.symm
    refine ⟨l, h₁, h₂, nonempty_invStruct_of_isCocartesianEdge (p := f) _ ?_ ⟨I.ofEq ?_⟩⟩
    · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
      exact ((hm l).1 hl).2
    · rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
      exact congrArg SSet.yonedaEquiv h₂.symm
  · have h (he : e ≫ f ∈ Y.obj.left.marked) := isCocartesianEdge_comp_iff f Y.obj.hom.hom e (by
      rw [mY] at he
      exact he.2)
    constructor
    · intro he
      have he' : e ≫ f ∈ Y.obj.left.marked := F.hom.left.map_mem he
      rw [mX] at he
      exact ⟨he', (h he').1 (hf ▸ he.2)⟩
    · rintro ⟨he, hc⟩
      have hc' := (h he).2 hc
      rw [mY] at he
      rw [mX]
      refine ⟨?_, hf ▸ hc'⟩
      rw [← hf, ← Category.assoc]
      exact he.1
  · intro x e he hx
    have he' := he
    rw [mY] at he'
    obtain ⟨a, ha, ha₁, ha₂⟩ := lX x _ he'.1 (by rw [← hf, ← Category.assoc, hx, Category.assoc])
    have hFa : a ≫ f ∈ Y.obj.left.marked := F.hom.left.map_mem ha
    rw [mY] at hFa
    rw [mX] at ha
    let A : Edge (SSet.yonedaEquiv x) (X.obj.left.obj.δ 0 (SSet.yonedaEquiv a)) :=
      Edge.mk (SSet.yonedaEquiv a) (by rw [← stdSimplex.yonedaEquiv_δ_comp, ha₁]) rfl
    let E : Edge (f.app _ (SSet.yonedaEquiv x)) (Y.obj.left.obj.δ 0 (SSet.yonedaEquiv e)) :=
      Edge.mk (SSet.yonedaEquiv e) (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_comp]) rfl
    have hA : SSet.yonedaEquiv.symm A.edge = a := Equiv.symm_apply_apply _ _
    have hE : SSet.yonedaEquiv.symm E.edge = e := Equiv.symm_apply_apply _ _
    have hAf : SSet.yonedaEquiv.symm (A.map f).edge = a ≫ f := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hA]
    obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (p := Y.obj.hom.hom)
      (A.map f) E (by rw [hAf]; exact hFa.2) (by rw [hE]; exact he'.2) (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, hAf, hE, Category.assoc, hf,
          ha₂])
    obtain ⟨z, B, hB', hB⟩ := ((isCategoricalFibration_iff_exists_edge f).1
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).2
        ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges f).2 ⟨iF, hF⟩))).2
          _ _ k ((isEquivalenceEdge_edge_iff k).2 ((isIso_homMk_iff_nonempty_invStruct k).2 ⟨I⟩))
    have := (isEquivalenceEdge_edge_iff B).1 hB'
    have hz : f.app _ z = _ := (B.map f).tgt_eq.symm.trans ((congrArg _ hB).trans k.tgt_eq)
    let E' : Edge (f.app _ (SSet.yonedaEquiv x)) (f.app _ z) :=
      Edge.mk E.edge E.src_eq (E.tgt_eq.trans hz.symm)
    obtain ⟨C, ⟨σ⟩, hC⟩ := exists_compStruct_map_eq f A B (c := E')
      (Edge.CompStruct.mk τ.simplex τ.d₂ (τ.d₀.trans hB.symm) τ.d₁)
    have hCf : SSet.yonedaEquiv.symm C.edge ≫ f = e := by
      rw [SSet.yonedaEquiv_symm_comp, hC]
      exact hE
    refine ⟨SSet.yonedaEquiv.symm C.edge, ?_, ?_, hCf⟩
    · rw [mX]
      refine ⟨?_, (isCocartesianEdge_iff_of_compStruct σ (by rw [hA]; exact ha.2)).1
        (isCocartesianEdge_of_isIso_homMk _ B)⟩
      rw [← hf, ← Category.assoc, hCf]
      exact he'.1
    · rw [C.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const])

end MarkedOver

end HigherAlgebra
