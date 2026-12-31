module

public import HASpec.Ch04.S01.S02.I011
import HASpec.Ch04.S08.S04.I010
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter3.OrdinaryIsofibration
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

section Replacement

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)

/-- Replete replacement of the functor, with arrows determined by their simplex component. -/
private structure Replacement where
  source : C
  target : D
  label : F.obj source ≅ target

private instance : SmallCategory (Replacement F) where
  Hom a b := a.source ⟶ b.source
  id a := 𝟙 a.source
  comp f g := CategoryStruct.comp (obj := C) f g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

private def replacementInclusion : C ⥤ Replacement F where
  obj x := ⟨x, F.obj x, Iso.refl _⟩
  map f := f

private def replacementProjection : Replacement F ⥤ D where
  obj x := x.target
  map {x y} f := x.label.inv ≫ F.map f ≫ y.label.hom
  map_id x := by
    change x.label.inv ≫ F.map (𝟙 x.source) ≫ x.label.hom = _
    simp
  map_comp {x y z} f g := by
    change x.label.inv ≫ F.map (CategoryStruct.comp (obj := C) f g) ≫ z.label.hom =
      (x.label.inv ≫ F.map f ≫ y.label.hom) ≫ (y.label.inv ≫ F.map g ≫ z.label.hom)
    simp

private theorem replacementInclusion_comp_projection :
    replacementInclusion F ⋙ replacementProjection F = F := by
  refine CategoryTheory.Functor.ext (F := replacementInclusion F ⋙ replacementProjection F)
    (G := F) (fun _ ↦ rfl) ?_
  intro x y f
  change (𝟙 (F.obj x) ≫ F.map f ≫ 𝟙 (F.obj y)) =
    (𝟙 (F.obj x) ≫ F.map f ≫ 𝟙 (F.obj y))
  rfl

private def replacementForget : Replacement F ⥤ C where
  obj x := x.source
  map f := f

private def replacementEquivalence : C ≌ Replacement F where
  functor := replacementInclusion F
  inverse := replacementForget F
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun x ↦
    { hom := 𝟙 x.source
      inv := 𝟙 x.source
      hom_inv_id := Category.id_comp _
      inv_hom_id := Category.id_comp _ }) (by
    intro x y f
    change f ≫ 𝟙 y.source = 𝟙 x.source ≫ f
    exact (Category.comp_id (obj := C) f).trans (Category.id_comp (obj := C) f).symm)
  functor_unitIso_comp x := Category.id_comp (𝟙 x)

private theorem replacementInclusion_nerveEquivalence :
    IsCategoricalEquivalence (nerveMap (replacementInclusion F)) := by
  let : (replacementInclusion F).IsEquivalence := (replacementEquivalence F).isEquivalence_functor
  exact IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_nerveMap (replacementInclusion F))

private def replacementIso (x : Replacement F) {y : D} (e : x.target ≅ y) :
    x ≅ (⟨x.source, y, x.label ≪≫ e⟩ : Replacement F) where
  hom := 𝟙 x.source
  inv := 𝟙 x.source
  hom_inv_id := Category.id_comp _
  inv_hom_id := Category.id_comp _

private theorem replacementProjection_iso : OrdinaryCat.IsIsofibration (replacementProjection F) := by
  intro x y e
  change x.target ≅ y at e
  refine ⟨⟨x.source, y, x.label ≪≫ e⟩, rfl, replacementIso F x e, ?_⟩
  change (x.label.inv ≫ F.map (𝟙 x.source) ≫ x.label.hom ≫ e.hom) ≫ 𝟙 y = e.hom
  simp

private theorem nerveEdge_invStruct_iff {E : Type u} [SmallCategory E] {x y : E}
    (f : x ⟶ y) : Nonempty (nerve.edgeMk f).InvStruct ↔ IsIso f := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨g, hg⟩ := nerve.edgeMk_surjective i.inv
    have h₁ : Nonempty ((nerve.edgeMk f).CompStruct (nerve.edgeMk g) (nerve.edgeMk (𝟙 x))) := by
      rw [hg, nerve.edgeMk_id]
      exact ⟨i.homInvId⟩
    have h₂ : Nonempty ((nerve.edgeMk g).CompStruct (nerve.edgeMk f) (nerve.edgeMk (𝟙 y))) := by
      rw [hg, nerve.edgeMk_id]
      exact ⟨i.invHomId⟩
    exact ⟨g, (nerve.nonempty_compStruct_iff _ _ _).1 h₁,
      (nerve.nonempty_compStruct_iff _ _ _).1 h₂⟩
  · intro hf
    exact ⟨{ inv := nerve.edgeMk (inv f)
             homInvId := by
               rw [← nerve.edgeMk_id]
               exact ((nerve.nonempty_compStruct_iff _ _ _).2 (by simp)).some
             invHomId := by
               rw [← nerve.edgeMk_id]
               exact ((nerve.nonempty_compStruct_iff _ _ _).2 (by simp)).some }⟩

private theorem replacementProjection_nerveFibration :
    IsCategoricalFibration (nerveMap (replacementProjection F)) := by
  apply IsCategoricalFibration.of_categoricalFibrations
  apply (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
  refine ⟨innerFibration_nerveMap _, ?_⟩
  intro a e ha he
  obtain ⟨x, rfl⟩ := NerveSimplices.point_surjective a
  obtain ⟨v, w, f, rfl⟩ := NerveSimplices.edge_exists e
  rw [NerveSimplices.edge_source, NerveSimplices.point_map] at ha
  have hv := NerveSimplices.point_injective ha
  subst v
  have he' : Nonempty (nerve.edgeMk f).InvStruct := by
    obtain ⟨i⟩ := he
    exact ⟨i.ofEq (Equiv.apply_symm_apply _ _)⟩
  let : IsIso f := (nerveEdge_invStruct_iff f).1 he'
  obtain ⟨y, hy, i, hi⟩ := replacementProjection_iso F x w (asIso f)
  subst w
  simp only [eqToHom_refl, Category.comp_id] at hi
  refine ⟨NerveSimplices.edge i.hom, NerveSimplices.edge_source _, ?_, ?_⟩
  · rw [NerveSimplices.edge_map, hi]
    rfl
  · obtain ⟨j⟩ := (nerveEdge_invStruct_iff i.hom).2 inferInstance
    exact ⟨j.ofEq (Equiv.apply_symm_apply _ _).symm⟩

end Replacement

end HABook
