module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Composition of maps over a base with an equivalence

Let `F : Y ⟶ Z` be a map between categorical fibrations over a quasicategory `S`. If `F` is a
categorical equivalence, then composition with `F` is an equivalence from the maps to `Y` over `S`
to the maps to `Z` over `S`. The same is true for the maps with a property that is invariant under
equivalence and respected by `F`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (fullSubcategory overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y Z S : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory] [S.Quasicategory] {a : X ⟶ S}
  {q : Y ⟶ S} {r : Z ⟶ S} {F : Y ⟶ Z}

omit [Y.Quasicategory] in
private theorem quasicategoryIsofibrations_ihom_map {p : Y ⟶ S} (hp : categoricalFibrations p) :
    quasicategoryIsofibrations ((ihom X).map p) :=
  LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor
    ((categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp)
    (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to X) p initialIsInitial)

/-- Composition with an equivalence `F` between categorical fibrations over `S` is an equivalence
between the ∞-categories of maps over `S`. -/
theorem exists_categoricalEquivalences_overMappingSpace_comp (w : F ≫ r = q)
    (hF : categoricalEquivalences F) (hq : categoricalFibrations q)
    (hr : categoricalFibrations r) :
    ∃ Φ : overMappingSpace (Over.mk a) (Over.mk q) ⟶ overMappingSpace (Over.mk a) (Over.mk r),
      Φ ≫ pullback.fst ((ihom X).map r) (functionSpaceDiagramPoint a) =
          pullback.fst ((ihom X).map q) (functionSpaceDiagramPoint a) ≫ (ihom X).map F ∧
        categoricalEquivalences Φ := by
  have hS := HigherToposTheory.functorSimplicialSet_quasicategory X S
  let P₁ := functionSpaceDiagramPoint a
  let Φ : pullback ((ihom X).map q) P₁ ⟶ pullback ((ihom X).map r) P₁ :=
    pullback.lift (pullback.fst _ _ ≫ (ihom X).map F) (pullback.snd _ _) (by
      rw [Category.assoc, ← Functor.map_comp, w, pullback.condition])
  refine ⟨Φ, pullback.lift_fst _ _ _, ?_⟩
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback ((ihom X).map q) P₁).flip
    (IsPullback.of_hasPullback ((ihom X).map r) P₁).flip
    (quasicategoryIsofibrations_ihom_map hq) (quasicategoryIsofibrations_ihom_map hr)
    (r := 𝟙 _) (p := 𝟙 _) (q := (ihom X).map F)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (by rw [← Functor.map_comp, w]))
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
    (HigherToposTheory.PresheafToposCotensors.categoricalEquivalences_ihom_map hF)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) (pullback.lift_fst _ _ _)

omit [Y.Quasicategory] [S.Quasicategory] in
/-- A vertex of the simplicial set of maps over `S` is a map. As a map of simplicial sets it is the
vertex of the simplicial set of all maps. -/
theorem overMappingSpaceVertexEquiv_left
    (x : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) x).left =
      (functionSpaceVertexEquiv X Y).symm
        ((pullback.fst ((ihom X).map q) (functionSpaceDiagramPoint a)).app (op ⦋0⦌) x) :=
  (functionSpaceVertexEquiv_symm_mapsOverInclusion (Q := fun _ ↦ True)
    ⟨x, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩).symm

/-- Suppose that a map `G` to `Y` over `S` has the property `Q` if and only if `G ≫ F` has the
property `Q'`, and that `Q'` is invariant under equivalence. Then composition with the equivalence
`F` is an equivalence between the maps with the property `Q` and the maps with the property
`Q'`. -/
theorem exists_categoricalEquivalences_mapsOverSubcomplex_comp (w : F ≫ r = q)
    (hF : categoricalEquivalences F) (hq : categoricalFibrations q)
    (hr : categoricalFibrations r) {Q : (X ⟶ Y) → Prop} {Q' : (X ⟶ Z) → Prop}
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun G : (overMappingSpace (Over.mk a) (Over.mk r)).HomotopyCategory ↦
        Q' (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv G)).left]
    (hQ : ∀ G : X ⟶ Y, G ≫ q = a → (Q G ↔ Q' (G ≫ F))) :
    ∃ Φ : (mapsOverSubcomplex a q Q : SSet.{u}) ⟶ (mapsOverSubcomplex a r Q' : SSet.{u}),
      Φ ≫ mapsOverInclusion a r Q' = mapsOverInclusion a q Q ≫ (ihom X).map F ∧
        categoricalEquivalences Φ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_categoricalEquivalences_overMappingSpace_comp (a := a) w hF hq hr
  have hq' : InnerFibration (Over.mk q).hom :=
    ((quasicategoryIsofibrations_iff q).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations q).1 hq)).1
  have hr' : InnerFibration (Over.mk r).hom :=
    ((quasicategoryIsofibrations_iff r).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations r).1 hr)).1
  have : (overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (overMappingSpace (Over.mk a) (Over.mk r)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let P : ObjectProperty (overMappingSpace (Over.mk a) (Over.mk q)).HomotopyCategory := fun G ↦
    Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv G)).left
  let P' : ObjectProperty (overMappingSpace (Over.mk a) (Over.mk r)).HomotopyCategory := fun G ↦
    Q' (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv G)).left
  have h := HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    P P' Φ hΦ' (fun x ↦ ?_) fun ⟨i⟩ ↦ P'.prop_iff_of_iso i
  · refine ⟨_, ?_, h⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΦ).trans (Category.assoc _ _ _).symm)
  · have hx : (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk r) (Φ.app _ x)).left =
        (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) x).left ≫ F := by
      rw [overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left,
        Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post]
      refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hΦ (op ⦋0⦌)) x).trans ?_
      exact congrArg (((ihom X).map F).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm
    exact (hQ _ (Over.w (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) x))).trans
      (iff_of_eq (congrArg Q' hx.symm))

end HigherAlgebra.Quasicategory
