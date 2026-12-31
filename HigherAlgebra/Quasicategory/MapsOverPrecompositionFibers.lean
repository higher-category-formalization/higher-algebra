module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Prescribing a restriction in a comparison of mapping categories

Consider a commuting square of shapes with maps `i : A ⟶ B` and `i' : A' ⟶ B'`
and comparison maps `j : A' ⟶ A` and `k : B' ⟶ B`. All mapping categories
have the same target `p : X ⟶ S`. Suppose restriction along `k` and `j` gives
equivalences on the chosen full subcategories of maps over `S`. Then
restriction along `k` still gives an equivalence after fixing a particular
map on `A` and its restriction on `A'`.

The strict fibers are formed in the ambient functor categories as in
[HA 4.2.2.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=518).
We first express them as fibers of categorical fibrations between the chosen
full subcategories.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B A' B' X S : SSet.{u}} {p : X ⟶ S}
  {a : A ⟶ S} {b : B ⟶ S} {a' : A' ⟶ S} {b' : B' ⟶ S}
  {Q : (B ⟶ X) → Prop} {R : (A ⟶ X) → Prop}
  {Q' : (B' ⟶ X) → Prop} {R' : (A' ⟶ X) → Prop}

/-- A restriction between full subcategories inherits the fibration property
when the full subcategory of maps on the larger shape is replete. -/
private theorem restrictionFibration [ObjectProperty.IsClosedUnderIsomorphisms
    fun F : (overMappingSpace (Over.mk b) (Over.mk p)).HomotopyCategory ↦
      Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    (hp : categoricalFibrations p) (i : A ⟶ B) [Mono i] (hi : i ≫ b = a)
    {r : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p R : SSet.{u})}
    (hr : r ≫ mapsOverInclusion a p R = mapsOverInclusion b p Q ≫ (pre i).app X) :
    quasicategoryIsofibrations r := by
  obtain ⟨m, hm, hf⟩ := exists_overMappingSpace_precomp (p := p) i hi
  have hc : HigherToposTheory.SimplicialMap.IsCategoricalFibration p :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2 hp
  have : InnerFibration (Over.mk p).hom := hc.innerFibration
  have : (overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have h : r ≫ (mapsOverSubcomplex a p R).ι = (mapsOverSubcomplex b p Q).ι ≫ m := by
    apply overMappingSpace_hom_ext
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc _ _ ((pre i).app X)]
    exact hr
  have hcomp : categoricalFibrations (r ≫ (mapsOverSubcomplex a p R).ι) := by
    rw [h]
    exact categoricalFibrations.comp_mem _ _
      (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _) (hf inferInstance hp)
  apply categoricalFibrations_le_quasicategoryIsofibrations
  rw [← HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations] at hcomp ⊢
  intro U V l _ hl
  have := hcomp l hl
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ι := (mapsOverSubcomplex a p R).ι
  have sq' : CommSq f l (r ≫ ι) (g ≫ ι) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left, by
    rw [← cancel_mono ι, Category.assoc, sq'.fac_right]⟩

/-- The pullback formed in all functors is still a pullback over the
subcategory of maps satisfying the prescribed condition. -/
private theorem restrictionPullback {Y Z W : SSet.{u}} (r : Y ⟶ Z) (u : (Δ[0] : SSet.{u}) ⟶ Z)
    (ι : Z ⟶ W) [Mono ι] {g : Y ⟶ W} {h : (Δ[0] : SSet.{u}) ⟶ W}
    (hr : r ≫ ι = g) (hu : u ≫ ι = h) :
    IsPullback (pullback.fst g h) (pullback.snd g h) r u :=
  ⟨⟨(cancel_mono ι).1 (by rw [Category.assoc, Category.assoc, hr, hu, pullback.condition])⟩,
    ⟨PullbackCone.isLimitOfFactors g h ι r u hr hu _ (limit.isLimit (cospan g h))⟩⟩

/-- Compare maps on `B` whose restriction to `A` is `t` with maps on `B'` whose
restriction to `A'` is `j ≫ t`. The two input equivalences must be induced by
precomposition on underlying functors, and the equivalence on the strict fibers
has the same compatibility. Only the predicates on `B` and `B'` need be replete. -/
public theorem exists_categoricalEquivalences_precompositionFibers
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b) (Over.mk p)).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b') (Over.mk p)).HomotopyCategory ↦
        Q' (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    (hp : categoricalFibrations p)
    (i : A ⟶ B) (i' : A' ⟶ B') [Mono i] [Mono i']
    (j : A' ⟶ A) (k : B' ⟶ B) (w : i' ≫ k = j ≫ i)
    (hi : i ≫ b = a) (hi' : i' ≫ b' = a')
    (hQ : ∀ F, F ≫ p = b → Q F → R (i ≫ F))
    (hQ' : ∀ F, F ≫ p = b' → Q' F → R' (i' ≫ F))
    {f : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex b' p Q' : SSet.{u})}
    {g : (mapsOverSubcomplex a p R : SSet.{u}) ⟶ (mapsOverSubcomplex a' p R' : SSet.{u})}
    (hf : f ≫ mapsOverInclusion b' p Q' = mapsOverInclusion b p Q ≫ (pre k).app X)
    (hg : g ≫ mapsOverInclusion a' p R' = mapsOverInclusion a p R ≫ (pre j).app X)
    (ef : categoricalEquivalences f) (eg : categoricalEquivalences g)
    (t : A ⟶ X) (ht : t ≫ p = a) (hR : R t) :
    ∃ m : pullback (mapsOverInclusion b p Q ≫ (pre i).app X) (functionSpaceDiagramPoint t) ⟶
        pullback (mapsOverInclusion b' p Q' ≫ (pre i').app X) (functionSpaceDiagramPoint (j ≫ t)),
      m ≫ pullback.fst _ _ ≫ mapsOverInclusion b' p Q' =
        pullback.fst _ _ ≫ mapsOverInclusion b p Q ≫ (pre k).app X ∧
        categoricalEquivalences m := by
  obtain ⟨r, hr⟩ := exists_mapsOverSubcomplex_precomp i hi hQ
  obtain ⟨r', hr'⟩ := exists_mapsOverSubcomplex_precomp i' hi' hQ'
  have comm : r ≫ g = f ≫ r' := by
    rw [← cancel_mono (mapsOverInclusion a' p R'), Category.assoc, hg, reassoc_of% hr,
      Category.assoc, hr', reassoc_of% hf, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← pre_map, ← pre_map, w]
  obtain ⟨v, hv, -⟩ := exists_mapsOverInclusion_app_eq t ht hR
  let u := SSet.yonedaEquiv.symm v
  have hu : u ≫ mapsOverInclusion a p R = functionSpaceDiagramPoint t := by
    rw [SSet.yonedaEquiv_symm_comp, hv]
  have hu' : (u ≫ g) ≫ mapsOverInclusion a' p R' = functionSpaceDiagramPoint (j ≫ t) := by
    rw [Category.assoc, hg, reassoc_of% hu]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
      Equiv.apply_symm_apply]
  have sq := restrictionPullback r u _ hr hu
  have sq' := restrictionPullback r' (u ≫ g) _ hr' hu'
  let m := sq'.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by
    rw [Category.assoc, ← comm, ← Category.assoc, sq.w, Category.assoc])
  have hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := sq'.lift_fst _ _ _
  refine ⟨m, by rw [← Category.assoc, hm, Category.assoc, hf], ?_⟩
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have := quasicategory_mapsOverSubcomplex a p R
  have := quasicategory_mapsOverSubcomplex a' p R'
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap sq.flip sq'.flip
    (restrictionFibration hp i hi hr) (restrictionFibration hp i' hi' hr')
    (Category.id_comp _).symm comm (categoricalEquivalences.id_mem _) eg ef
    (stdSimplex.isTerminalObj₀.hom_ext _ _) hm

end HigherAlgebra.Quasicategory
