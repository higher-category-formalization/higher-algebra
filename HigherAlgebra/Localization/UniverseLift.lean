module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.MarkedReplacement
import HigherToposTheory.Chapter1.CatColimitUniverseLift
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramTensorCofibrations
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import HigherToposTheory.Chapter5.HomotopyReflection
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Localizations in a larger universe

If a functor `L : C ⟶ D` exhibits `D` as the localization of `C` at a collection of edges, then the
lift of `L` to a larger universe exhibits the lift of `D` as the localization of the lift of `C` at
the same edges (`isLocalizationAt_uliftFunctor_map`). This is not part of the definition, because
the universal property in the larger universe refers to more quasicategories.

For the proof we may replace `L` by a marked anodyne map. The lift of marked simplicial sets to a
larger universe preserves small colimits, and it carries the generating marked anodyne maps to
marked anodyne maps. So it preserves marked anodyne maps, and these are localizations.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherAlgebra.Localization

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{v, u}

/-- The lift of an edge. -/
private abbrev up {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{max u v}) ⟶ Lift.{v, u}.obj X :=
  (uliftStdIso.{u, v} ⦋1⦌).inv ≫ Lift.{v, u}.map e

private theorem up_bijective {X : SSet.{u}} : Function.Bijective (up.{v, u} (X := X)) := by
  have h : up.{v, u} (X := X) = uliftStdMapEquiv.{u, v} ⦋1⦌ X :=
    funext fun e ↦ (uliftStdMapEquiv_apply e).symm
  rw [h]
  exact Equiv.bijective _

private theorem up_comp {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (f : X ⟶ Y) :
    up.{v} (e ≫ f) = up.{v} e ≫ Lift.{v, u}.map f := by
  rw [up, up, Functor.map_comp, Category.assoc]

private theorem up_const {X : SSet.{u}} (x : X _⦋0⦌) :
    up.{v} (SSet.const x : Δ[1] ⟶ X) = SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective
  rfl

/-- The marked simplicial set in a larger universe with the same marked edges. -/
private def liftMarked : MarkedSSet.{u} ⥤ MarkedSSet.{max u v} where
  obj X :=
    { obj := Lift.{v, u}.obj X.obj
      marked := up '' X.marked
      const_mem x := ⟨_, X.const_mem x.down, up_const _⟩ }
  map f :=
    { hom := Lift.{v, u}.map f.hom
      map_mem := by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨_, f.map_mem he, up_comp e f.hom⟩ }

private theorem marked_of_isColimit {J : Type u} [Category.{u} J] {K : J ⥤ MarkedSSet.{u}}
    {c : Cocone K} (hc : IsColimit c) {e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj} (he : e ∈ c.pt.marked) :
    (∃ (j : J) (a : (Δ[1] : SSet.{u}) ⟶ (K.obj j).obj), a ∈ (K.obj j).marked ∧
      a ≫ (c.ι.app j).hom = e) ∨ e ∈ Set.range SSet.const := by
  let E : Set ((Δ[1] : SSet.{u}) ⟶ c.pt.obj) := {e | ∃ (j : J)
    (a : (Δ[1] : SSet.{u}) ⟶ (K.obj j).obj), a ∈ (K.obj j).marked ∧ a ≫ (c.ι.app j).hom = e}
  let s : Cocone K :=
    { pt := ofEdges c.pt.obj E
      ι :=
        { app j := ⟨(c.ι.app j).hom, fun {a} ha ↦ Or.inl ⟨j, a, ha, rfl⟩⟩
          naturality i j f := hom_ext (by
            have := congrArg Hom.hom (c.ι.naturality f)
            exact this) } }
  let p : ofEdges c.pt.obj E ⟶ c.pt := ofEdgesLift E c.pt (𝟙 _) (by
    rintro _ ⟨j, a, ha, rfl⟩
    rw [Category.comp_id]
    exact (c.ι.app j).map_mem ha)
  have h : hc.desc s ≫ p = 𝟙 _ := hc.hom_ext fun j ↦ by
    rw [hc.fac_assoc, Category.comp_id]
    exact hom_ext (Category.comp_id _)
  have h' : (hc.desc s).hom = 𝟙 c.pt.obj :=
    (Category.comp_id _).symm.trans (congrArg Hom.hom h)
  have := (hc.desc s).map_mem he
  rwa [h', Category.comp_id] at this

private instance : PreservesColimitsOfSize.{u, u} liftMarked.{v, u} where
  preservesColimitsOfShape {J} _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
    have : PreservesColimitsOfSize.{u, u} MarkedSSet.forget.{u} :=
      sharpAdjunction.leftAdjoint_preservesColimits
    let hU := isColimitOfPreserves (MarkedSSet.forget.{u} ⋙ Lift.{v, u}) hc
    refine ⟨{
      desc s := ⟨hU.desc (MarkedSSet.forget.mapCocone s), ?_⟩
      fac s j := hom_ext (hU.fac (MarkedSSet.forget.mapCocone s) j)
      uniq s m hm := hom_ext (hU.uniq (MarkedSSet.forget.mapCocone s) m.hom
        fun j ↦ congrArg Hom.hom (hm j)) }⟩
    rintro _ ⟨e, he, rfl⟩
    rcases marked_of_isColimit hc he with ⟨j, a, ha, rfl⟩ | ⟨x, rfl⟩
    · have h₁ := hU.fac (MarkedSSet.forget.mapCocone s) j
      have h₂ : up (a ≫ (c.ι.app j).hom) ≫ hU.desc (MarkedSSet.forget.mapCocone s) =
          up a ≫ (s.ι.app j).hom :=
        (congrArg (· ≫ _) (up_comp a (c.ι.app j).hom)).trans
          ((Category.assoc _ _ _).trans (congrArg (up a ≫ ·) h₁))
      exact (congrArg (· ∈ s.pt.marked) h₂).mpr ((s.ι.app j).map_mem ⟨a, ha, rfl⟩)
    · rw [up_const]
      exact s.pt.const_comp_mem _ _⟩⟩

/-- An isomorphism of marked simplicial sets from an isomorphism of simplicial sets. -/
private def isoOfMarked {X Y : MarkedSSet.{u}} (e : X.obj ≅ Y.obj)
    (h : ∀ a, a ∈ X.marked ↔ a ≫ e.hom ∈ Y.marked) : X ≅ Y where
  hom := ⟨e.hom, fun ha ↦ (h _).1 ha⟩
  inv := ⟨e.inv, fun ha ↦ (h _).2 (by rwa [Category.assoc, e.inv_hom_id, Category.comp_id])⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

private theorem comp_mem_range_const {X Y : SSet.{u}} (e : X ≅ Y) (a : (Δ[1] : SSet.{u}) ⟶ X) :
    a ∈ Set.range SSet.const ↔ a ≫ e.hom ∈ Set.range SSet.const := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (SSet.const_comp x e.hom).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.inv.app _ y, ?_⟩
    rw [← SSet.const_comp, hy, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem up_mem_range_const {X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X) :
    a ∈ Set.range SSet.const ↔ up.{v} a ∈ Set.range SSet.const := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (up_const x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.down, up_bijective.1 ((up_const _).trans hx)⟩

private theorem up_mem_image_iff {X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    {a : (Δ[1] : SSet.{u}) ⟶ X} : up.{v} a ∈ up.{v} '' S ↔ a ∈ S :=
  up_bijective.1.mem_set_image

/-- Lift a marked simplicial set and then replace the underlying simplicial set by an
isomorphic one. -/
private def liftIso {X : MarkedSSet.{u}} {Y : MarkedSSet.{max u v}}
    (e : Lift.{v, u}.obj X.obj ≅ Y.obj)
    (h : ∀ a, a ∈ X.marked ↔ up.{v} a ≫ e.hom ∈ Y.marked) : liftMarked.{v}.obj X ≅ Y :=
  isoOfMarked e fun b ↦ by
    obtain ⟨a, rfl⟩ := up_bijective.2 b
    exact up_mem_image_iff.trans (h a)

private theorem flat_marked_iff {X : SSet.{u}} {Y : SSet.{max u v}} (e : Lift.{v, u}.obj X ≅ Y)
    (a : (Δ[1] : SSet.{u}) ⟶ X) :
    a ∈ (flat.obj X).marked ↔ up.{v} a ≫ e.hom ∈ (flat.obj Y).marked :=
  (up_mem_range_const a).trans (comp_mem_range_const e _)

private theorem up_finalEdge (n : ℕ) :
    up.{v, u} (finalEdge n) ≫ (uliftStdIso.{u, v} ⦋n + 1⦌).hom = finalEdge n := by
  apply SSet.yonedaEquiv.injective
  rfl

private theorem finalEdge_marked_iff (n : ℕ) (a : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1]) :
    a ∈ (stdSimplexFinalEdgeMarked n).marked ↔
      up.{v} a ≫ (uliftStdIso.{u, v} ⦋n + 1⦌).hom ∈ (stdSimplexFinalEdgeMarked n).marked := by
  refine or_congr ?_ (flat_marked_iff (uliftStdIso.{u, v} ⦋n + 1⦌) a)
  change a = finalEdge n ↔ _ = finalEdge n
  rw [← up_finalEdge.{v, u}, cancel_mono]
  exact up_bijective.1.eq_iff.symm

private theorem markedAnodyne_liftMarked_generators :
    markedAnodyneGenerators.{u} ≤ markedAnodyne.{max u v}.inverseImage liftMarked.{v, u} := by
  rintro _ _ _ (((h | h) | h) | h)
  · obtain ⟨n, i, h₀, hn⟩ := h
    refine (arrow_mk_iso_iff _ (Arrow.isoMk (f := Arrow.mk (liftMarked.{v, u}.map _))
      (g := Arrow.mk (flat.map _))
      (liftIso (uliftHornIso.{u, v} n i) (flat_marked_iff _))
      (liftIso (uliftStdIso.{u, v} ⦋n⦌) (flat_marked_iff _)) (hom_ext ?_))).2
      (markedAnodyne_flat_map_horn_ι h₀ hn)
    exact uliftHornIso_ι n i
  · obtain @⟨n⟩ := h
    refine (arrow_mk_iso_iff _ (Arrow.isoMk (f := Arrow.mk (liftMarked.{v, u}.map _))
      (g := Arrow.mk (lastHornInclusion n))
      (liftIso (uliftHornIso.{u, v} (n + 1) (Fin.last (n + 1))) fun a ↦ ?_)
      (liftIso (uliftStdIso.{u, v} ⦋n + 1⦌) (finalEdge_marked_iff n)) (hom_ext ?_))).2
      (markedAnodyne_lastHornInclusion n)
    · refine (finalEdge_marked_iff.{v, u} n _).trans (iff_of_eq (congrArg (· ∈ _) ?_))
      exact (congrArg (· ≫ _) (up_comp a Λ[n + 1, Fin.last (n + 1)].ι)).trans
        ((Category.assoc _ _ _).trans ((congrArg (up a ≫ ·)
          (uliftHornIso_ι (n + 1) (Fin.last (n + 1))).symm).trans (Category.assoc _ _ _).symm))
    · exact uliftHornIso_ι (n + 1) (Fin.last (n + 1))
  · cases h
    refine (arrow_mk_iso_iff _ (Arrow.isoMk (f := Arrow.mk (liftMarked.{v, u}.map _))
      (g := Arrow.mk (markSubcomplexToSharp Λ[2, 1]))
      (liftIso (uliftStdIso.{u, v} ⦋2⦌) fun a ↦ ?_)
      (liftIso (uliftStdIso.{u, v} ⦋2⦌) (fun _ ↦ iff_of_true trivial trivial)) (hom_ext ?_))).2
      markedAnodyne_markSubcomplexToSharp_horn_two_one
    · refine or_congr ⟨?_, ?_⟩ (flat_marked_iff (uliftStdIso.{u, v} ⦋2⦌) a)
      · rintro ⟨e, rfl⟩
        refine ⟨up e ≫ (uliftHornIso.{u, v} 2 1).hom, ?_⟩
        change (up e ≫ (uliftHornIso.{u, v} 2 1).hom) ≫ Λ[2, 1].ι = up (e ≫ Λ[2, 1].ι) ≫ _
        exact (Category.assoc _ _ _).trans ((congrArg (up e ≫ ·) (uliftHornIso_ι 2 1)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (up_comp e Λ[2, 1].ι).symm)))
      · rintro ⟨e, he⟩
        obtain ⟨b, hb⟩ := up_bijective.{v, u}.2 (e ≫ (uliftHornIso.{u, v} 2 1).inv)
        refine ⟨b, up_bijective.{v, u}.1 ?_⟩
        rw [← cancel_mono (uliftStdIso.{u, v} ⦋2⦌).hom, ← he]
        change up (b ≫ Λ[2, 1].ι) ≫ _ = e ≫ Λ[2, 1].ι
        rw [up_comp, hb, Category.assoc, ← uliftHornIso_ι, Category.assoc, Iso.inv_hom_id_assoc]
    · exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (Lift.{v, u}.map_id _).symm))
  · obtain @⟨K, _⟩ := h
    have : (Lift.{v, u}.obj K).KanComplex := (kanComplex_ulift_iff K).2 inferInstance
    refine (arrow_mk_iso_iff _ (Arrow.isoMk (f := Arrow.mk (liftMarked.{v, u}.map _))
      (g := Arrow.mk (flatToSharp.app (Lift.{v, u}.obj K)))
      (liftIso (Iso.refl _) (flat_marked_iff _))
      (liftIso (Iso.refl _) (fun _ ↦ iff_of_true trivial trivial)) (hom_ext ?_))).2
      (markedAnodyne_flatToSharp _)
    exact (Category.comp_id _).trans ((Category.comp_id _).trans
      (Lift.{v, u}.map_id _).symm)

private theorem markedAnodyne_liftMarked {X Y : MarkedSSet.{u}} {f : X ⟶ Y} (hf : markedAnodyne f) :
    markedAnodyne (liftMarked.{v, u}.map f) := by
  have : IsWeaklySaturated.{u} markedAnodyne.{max u v} := by
    rw [← llp_rlp_markedAnodyne]
    infer_instance
  have : IsWeaklySaturated.{u} (markedAnodyne.{max u v}.inverseImage liftMarked.{v, u}) :=
    EnrichedModel.isWeaklySaturated_inverseImage_of_preservesColimits _ _
  exact weakSaturation_le markedAnodyne_liftMarked_generators _ hf

private theorem natural_marked_iff {D : SSet.{u}} [D.Quasicategory]
    [(Lift.{v, u}.obj D).Quasicategory] (a : (Δ[1] : SSet.{u}) ⟶ D) :
    a ∈ (naturalOverPoint D).left.marked ↔
      up.{v} a ≫ (Iso.refl _).hom ∈ (naturalOverPoint (Lift.{v, u}.obj D)).left.marked := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  let e := SSet.Edge.mk' s
  have h : up.{v} (SSet.yonedaEquiv.symm s) ≫ (Iso.refl _).hom =
      SSet.yonedaEquiv.symm (edgeULiftUp.{v} e).edge := by
    apply SSet.yonedaEquiv.injective
    rfl
  refine (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀ e).trans
    (Iff.trans ?_ (iff_of_eq (congrArg (· ∈ _) h)).symm)
  refine Iff.trans ?_ (isCartesianEdge_iff_isIso_homMk_of_isTerminal _
    SSet.stdSimplex.isTerminalObj₀ (edgeULiftUp.{v} e)).symm
  refine Iff.trans (iff_of_eq ?_) (isIso_iff_of_reflects_iso
    (SSet.HomotopyCategory.homMk (edgeULiftUp.{v} e)) (homotopyCategoryULiftDown.{v} D))
  exact congrArg (fun f ↦ IsIso f) (homotopyCategoryULiftDown_map D (edgeULiftUp.{v} e)).symm

/-- The universe lift of a localization is a localization. -/
theorem isLocalizationAt_uliftFunctor_map {C D : SSet.{u}} [D.Quasicategory]
    {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {L : C ⟶ D} (hL : IsLocalizationAt S L) :
    IsLocalizationAt (fun _ _ e ↦ S (edgeULiftDown e)) ((SSet.uliftFunctor.{v, u}).map L) := by
  let E := {s | ∃ (x y : C _⦋0⦌) (e : C.Edge x y), S e ∧ SSet.yonedaEquiv.symm e.edge = s}
  obtain ⟨D₀, _, i, hi⟩ : ∃ (D₀ : SSet.{u}) (_ : D₀.Quasicategory)
      (i : overPoint (ofEdges C E) ⟶ naturalOverPoint D₀), markedAnodyne i.left := by
    obtain ⟨D₀, p, hp, i, hi⟩ := exists_markedAnodyne_to_natural (overPoint (ofEdges C E))
    have : SSet.InnerFibration p := hp.innerFibration
    have : D₀.Quasicategory := SSet.quasicategory_of_innerFibration p
    obtain rfl := SSet.stdSimplex.isTerminalObj₀.hom_ext p
      (SSet.stdSimplex.isTerminalObj₀.from D₀)
    exact ⟨D₀, inferInstance, i, hi⟩
  let f₀ : C ⟶ D₀ := i.left.hom
  have hi₀ : IsLocalizationAt S f₀ := isLocalizationAt_of_markedAnodyne S i hi
  have : (Lift.{v, u}.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have : (Lift.{v, u}.obj D₀).Quasicategory := (quasicategory_ulift_iff D₀).2 inferInstance
  obtain ⟨g, hg⟩ := exists_areHomotopic_comp_of_isLocalizationAt hi₀ hL.1
  have hg' := categoricalEquivalences_of_isLocalizationAt hi₀ hL hg
  refine isLocalizationAt_of_areHomotopic ?_ hg.uliftFunctor_map
  rw [Functor.map_comp]
  refine isLocalizationAt_comp_of_categoricalEquivalences ?_
    (categoricalEquivalences_uliftFunctor_map hg')
  let E' := {s | ∃ (x y : (Lift.{v, u}.obj C) _⦋0⦌) (e : (Lift.{v, u}.obj C).Edge x y),
    S (edgeULiftDown e) ∧ SSet.yonedaEquiv.symm e.edge = s}
  have hE (a : (Δ[1] : SSet.{u}) ⟶ C) : a ∈ E ↔ up.{v} a ∈ E' := by
    have h (x y : C _⦋0⦌) (e : C.Edge x y) : up.{v} (SSet.yonedaEquiv.symm e.edge) =
        SSet.yonedaEquiv.symm (edgeULiftUp.{v} e).edge := by
      apply SSet.yonedaEquiv.injective
      rfl
    constructor
    · rintro ⟨x, y, e, he, rfl⟩
      exact ⟨_, _, edgeULiftUp e, he, (h _ _ e).symm⟩
    · rintro ⟨x, y, e, he, ha⟩
      exact ⟨_, _, edgeULiftDown e, he, up_bijective.1 ((h _ _ _).trans ha)⟩
  let a : liftMarked.{v}.obj (ofEdges C E) ≅ ofEdges (Lift.{v, u}.obj C) E' :=
    liftIso (Iso.refl _) fun a ↦ or_congr
      ((hE a).trans (iff_of_eq (congrArg (· ∈ _) (Category.comp_id _).symm)))
      (flat_marked_iff (Iso.refl _) a)
  let b : liftMarked.{v}.obj (naturalOverPoint D₀).left ≅
      (naturalOverPoint (Lift.{v, u}.obj D₀)).left :=
    liftIso (Iso.refl _) (natural_marked_iff (D := D₀))
  let j : overPoint (ofEdges (Lift.{v, u}.obj C) E') ⟶ naturalOverPoint (Lift.{v, u}.obj D₀) :=
    Over.homMk (a.inv ≫ liftMarked.map i.left ≫ b.hom)
      (hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hj : markedAnodyne j.left := by
    change markedAnodyne (a.inv ≫ liftMarked.map i.left ≫ b.hom)
    exact (cancel_left_of_respectsIso markedAnodyne a.inv _).2
      ((cancel_right_of_respectsIso markedAnodyne _ b.hom).2 (markedAnodyne_liftMarked hi))
  have hj' : j.left.hom = Lift.{v, u}.map f₀ :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact hj' ▸ isLocalizationAt_of_markedAnodyne (fun _ _ e ↦ S (edgeULiftDown e)) j hj

end

end HigherAlgebra.Localization
