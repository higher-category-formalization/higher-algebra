module

public import HigherAlgebra.Operad.PreoperadModel
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.AlgebraFiberRestriction
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Equivalences of ∞-operads and mapping spaces

Let `f` be a map between marked ∞-operads whose underlying map of simplicial sets is a categorical
equivalence. Then composition with `f` is a weak equivalence on the mapping spaces out of every
marked simplicial set over `N(Fin⁎)`. Indeed these mapping spaces are the largest Kan complexes in
∞-categories of maps over `N(Fin⁎)`, and `f` preserves and detects marked edges.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge overMappingSpace overMappingSpaceVertexEquiv
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.SimplicialMap (isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories
  (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.IsMarkedOperad

variable {Z Z' : MarkedOver inertEdges.{u}}

private theorem postcomp_comp_homInclusion (X : MarkedOver inertEdges.{u}) (f : Z ⟶ Z') :
    eHomWhiskerLeft SSet.{u} X f ≫ homInclusion X Z' =
      homInclusion X Z ≫ (ihom X.obj.left.obj).map f.hom.left.hom := by
  rw [eHomWhiskerLeft, Category.assoc, Category.assoc, eComp_comp_homInclusion,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, eHomEquiv_comp_homInclusion, Category.id_comp,
    tensorHom_def, Category.assoc, whiskerLeft_curry'_comp, rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- The maps from `X` over `N(Fin⁎)` that preserve marked edges are closed under equivalence. -/
private theorem isClosedUnderIsomorphisms (hZ : IsMarkedOperad Z) (X : MarkedOver inertEdges.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun G : (overMappingSpace (Over.mk X.obj.hom.hom) (Over.mk Z.obj.hom.hom)).HomotopyCategory ↦
        ∀ a ∈ X.obj.left.marked, a ≫ (overMappingSpaceVertexEquiv _ _
          (HomotopyCategory.objEquiv G)).left ∈ Z.obj.left.marked where
  of_iso {A B} i hA := by
    obtain ⟨_, hZ, hm⟩ := hZ
    have : (Over.mk Z.obj.hom.hom).left.Quasicategory := ‹_›
    have : InnerFibration Z.obj.hom.hom :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
    have : InnerFibration (Over.mk Z.obj.hom.hom).hom := this
    have : (overMappingSpace (Over.mk X.obj.hom.hom) (Over.mk Z.obj.hom.hom)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
      (G := HomotopyCategory.objEquiv B) i
    intro a ha
    have h := hA a ha
    rw [hm] at h ⊢
    refine ⟨?_, (isCocartesianEdge_comp_iff_of_homotopy (q := Z.obj.hom.hom) H hH a).1 h.2⟩
    rw [Category.assoc]
    exact Set.mem_of_eq_of_mem (congrArg (a ≫ ·) (Over.w (overMappingSpaceVertexEquiv _ _
      (HomotopyCategory.objEquiv B)))) (X.property a ha)

/-- Composition with a map of marked ∞-operads that is a categorical equivalence is a weak
equivalence on the mapping spaces. -/
theorem simplicialGeometricWeakEquivalences_postcomp (hZ : IsMarkedOperad Z)
    (hZ' : IsMarkedOperad Z') (X : MarkedOver inertEdges.{u}) (f : Z ⟶ Z')
    (hf : categoricalEquivalences f.hom.left.hom) :
    simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{u} X f) := by
  have := hZ.choose
  have := hZ'.choose
  let p := Z.obj.hom.hom
  let p' := Z'.obj.hom.hom
  have hw : f.hom.left.hom ≫ p' = p := congrArg (fun k ↦ k.hom) (Over.w f.hom)
  have hc := hZ'.isClosedUnderIsomorphisms X
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_categoricalEquivalences_mapsOverSubcomplex_comp
    (a := X.obj.hom.hom) (Q := fun G ↦ ∀ a ∈ X.obj.left.marked, a ≫ G ∈ Z.obj.left.marked)
    (Q' := fun G ↦ ∀ a ∈ X.obj.left.marked, a ≫ G ∈ Z'.obj.left.marked) hw hf
    hZ.choose_spec.1.categoricalFibrations hZ'.choose_spec.1.categoricalFibrations fun G _ ↦ by
      refine forall₂_congr fun a _ ↦ ?_
      rw [hZ.choose_spec.2, hZ'.choose_spec.2, ← Category.assoc]
      exact (isInertEdge_comp_iff_of_isCategoricalEquivalence hZ.choose_spec.1
        hZ'.choose_spec.1 hw ((isCategoricalEquivalence_iff_categoricalEquivalences _).2 hf) _).symm
  have hQ {W : MarkedOver inertEdges.{u}} {K : SSet.{u}}
      (h : X.obj.left.obj ⊗ K ⟶ W.obj.left.obj) :
      (∃ g : K ⟶ (mapsOverSubcomplex X.obj.hom.hom W.obj.hom.hom (fun G ↦
        ∀ a ∈ X.obj.left.marked, a ≫ G ∈ W.obj.left.marked) : SSet.{u}),
          g ≫ mapsOverInclusion _ _ _ = curry h) ↔ h ≫ W.obj.hom.hom = fst _ _ ≫ X.obj.hom.hom ∧
        ∀ k : K _⦋0⦌, ∀ a ∈ X.obj.left.marked,
          a ≫ lift (𝟙 _) (SSet.const k) ≫ h ∈ W.obj.left.marked :=
    exists_comp_mapsOverInclusion_iff h
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have : InnerFibration p' := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have := quasicategory_mapsOverSubcomplex X.obj.hom.hom p
    fun G ↦ ∀ a ∈ X.obj.left.marked, a ≫ G ∈ Z.obj.left.marked
  have := quasicategory_mapsOverSubcomplex X.obj.hom.hom p'
    fun G ↦ ∀ a ∈ X.obj.left.marked, a ≫ G ∈ Z'.obj.left.marked
  obtain ⟨i, hi⟩ := hZ.exists_homIsoEquivalenceCore (mapsOverInclusion _ _ _) hQ
  obtain ⟨i', hi'⟩ := hZ'.exists_homIsoEquivalenceCore (mapsOverInclusion _ _ _) hQ
  have h : eHomWhiskerLeft SSet.{u} X f ≫ i'.hom = i.hom ≫ equivalenceCoreMap Φ := by
    rw [← cancel_mono ((equivalenceCore _).ι ≫ mapsOverInclusion _ _ _), Category.assoc, hi',
      postcomp_comp_homInclusion, ← hi, Category.assoc, Category.assoc, Category.assoc, ← hΦ,
      ← Category.assoc (equivalenceCoreMap Φ), equivalenceCoreMap_ι, Category.assoc]
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk i i' h.symm)).2 ?_
  exact HigherToposTheory.simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hΦ')

end HigherAlgebra.Operad.IsMarkedOperad
