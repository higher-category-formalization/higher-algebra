module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter4.SectionSpaceGluing

/-!
# Uniqueness of relative Kan extensions in the space of maps over the base

Two pointwise relative left Kan extensions with the same restriction and the same base are
equivalent in the simplicial set of maps over the base. This is more precise than a homotopy
between the two underlying maps. We also show that an equivalence in the simplicial set of maps
over the base gives a homotopy of the underlying maps.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {A B D E : SSet.{u}} {p : D ⟶ E}

private theorem strictSection_symm_eq (f : B ⟶ E) {F : B ⟶ D} (hF : F ≫ p = f) :
    (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk F hF) =
      (strictSectionVertexEquiv p f).symm ⟨F, hF⟩ := by
  rw [Equiv.symm_apply_eq]
  refine Over.OverMorphism.ext ?_
  rw [overMappingSpaceVertexEquiv_left]
  refine ((Equiv.symm_apply_eq _).2 ?_).symm
  refine (strictSectionVertex_projection p f _).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- Equivalent vertices in the simplicial set of maps over the base have homotopic underlying
maps. -/
theorem areHomotopic_of_iso_overMappingSpace {f : B ⟶ E} {F F' : B ⟶ D} (hF : F ≫ p = f)
    (hF' : F' ≫ p = f)
    (h : Nonempty (HomotopyCategory.mk
        ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk F hF)) ≅
      HomotopyCategory.mk
        ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk F' hF')))) :
    AreHomotopic F F' := by
  rw [strictSection_symm_eq, strictSection_symm_eq] at h
  obtain ⟨i⟩ := h
  let proj := pullback.fst ((ihom B).map p)
    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint f)
  have key {G : B ⟶ D} (hG : G ≫ p = f) : proj.app (op ⦋0⦌)
      ((strictSectionVertexEquiv p f).symm ⟨G, hG⟩) = SSet.functionSpaceVertexEquiv B D G := by
    rw [← strictSectionVertex_projection, Equiv.apply_symm_apply]
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B D F) ≅
    HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B D F'))
  rw [← key hF, ← key hF']
  exact ⟨(SSet.mapHomotopyCategory proj).mapIso i⟩

private theorem nonempty_iso_strictSection [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) {P : ObjectProperty B.HomotopyCategory}
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {g : B ⟶ E} {F F' : B ⟶ D}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p g F)
    (hF' : IsPointwiseRelativeLeftKanExtension P F₀ p g F') :
    Nonempty (HomotopyCategory.mk ((strictSectionVertexEquiv p g).symm ⟨F, hF.base_eq⟩) ≅
      HomotopyCategory.mk ((strictSectionVertexEquiv p g).symm ⟨F', hF'.base_eq⟩)) := by
  let r := pointwiseRestriction P p g
  have mem {G : B ⟶ D} (hG : IsPointwiseRelativeLeftKanExtension P F₀ p g G) :
      (strictSectionVertexEquiv p g).symm ⟨G, hG.base_eq⟩ ∈
        (pointwiseExtensions P p g).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, Equiv.apply_symm_apply, hG.prefix_eq]
    exact hG
  have restrict {G : B ⟶ D} (hG : IsPointwiseRelativeLeftKanExtension P F₀ p g G) :
      (strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ g)
        (r.app (op ⦋0⦌) ⟨_, mem hG⟩).val).val = F₀ := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseRestriction_ι P p g)
      (op ⦋0⦌)) ⟨_, mem hG⟩
    refine (congrArg (fun x ↦ (strictSectionVertexEquiv p _ x).val) h).trans ?_
    refine (strictSectionVertexEquiv_restriction p g (fullSubcategory B P).ι _).trans ?_
    exact (congrArg (fun x ↦ (fullSubcategory B P).ι ≫ x.val)
      (Equiv.apply_symm_apply (strictSectionVertexEquiv p g) ⟨G, hG.base_eq⟩)).trans hG.prefix_eq
  have hr : r.app (op ⦋0⦌) ⟨_, mem hF⟩ = r.app (op ⦋0⦌) ⟨_, mem hF'⟩ :=
    Subtype.ext ((strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ g)).injective
      (Subtype.ext ((restrict hF).trans (restrict hF').symm)))
  have hlp : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_pointwiseRestriction P p g hp
  obtain ⟨i⟩ := Quotient.exact ((SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hlp).1
    (a₁ := Quotient.mk _ (HomotopyCategory.mk ⟨_, mem hF⟩))
    (a₂ := Quotient.mk _ (HomotopyCategory.mk ⟨_, mem hF'⟩))
    (congrArg (fun x ↦ Quotient.mk _ (HomotopyCategory.mk x)) hr))
  exact ⟨(SSet.mapHomotopyCategory (pointwiseExtensions P p g).ι).mapIso i⟩

private theorem strictSection_restrict (k : A ⟶ B) {g : B ⟶ E} {f : A ⟶ E} (h : k ≫ g = f)
    {G : B ⟶ D} (hG : G ≫ p = g) :
    (sectionSpaceRestrictTo p k h).app (op ⦋0⦌) ((strictSectionVertexEquiv p g).symm ⟨G, hG⟩) =
      (strictSectionVertexEquiv p f).symm ⟨k ≫ G, by rw [Category.assoc, hG, h]⟩ := by
  subst h
  rw [Equiv.eq_symm_apply]
  refine Subtype.ext ((strictSectionVertexEquiv_restriction p g k _).trans ?_)
  rw [Equiv.apply_symm_apply]

/-- Let `e` be an isomorphism of shapes. If the composites of two maps over the base with `e` are
pointwise relative left Kan extensions of the same map, then the two maps are equivalent in the
simplicial set of maps over the base. -/
theorem nonempty_iso_overMappingSpace_of_isPointwiseRelativeLeftKanExtension
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (e : B ≅ A) {P : ObjectProperty B.HomotopyCategory}
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {f : A ⟶ E} {F F' : A ⟶ D} (hF : F ≫ p = f)
    (hF' : F' ≫ p = f)
    (h : IsPointwiseRelativeLeftKanExtension P F₀ p (e.hom ≫ f) (e.hom ≫ F))
    (h' : IsPointwiseRelativeLeftKanExtension P F₀ p (e.hom ≫ f) (e.hom ≫ F')) :
    Nonempty (HomotopyCategory.mk
        ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk F hF)) ≅
      HomotopyCategory.mk
        ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk F' hF'))) := by
  obtain ⟨i⟩ := nonempty_iso_strictSection hp h h'
  have hf : e.inv ≫ e.hom ≫ f = f := e.inv_hom_id_assoc f
  have key {G : A ⟶ D} (hG : G ≫ p = f) (hG' : (e.hom ≫ G) ≫ p = e.hom ≫ f) :
      (sectionSpaceRestrictTo p e.inv hf).app (op ⦋0⦌)
        ((strictSectionVertexEquiv p (e.hom ≫ f)).symm ⟨e.hom ≫ G, hG'⟩) =
      (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk p)).symm (Over.homMk G hG) := by
    rw [strictSection_restrict, strictSection_symm_eq]
    congr 2
    exact e.inv_hom_id_assoc G
  rw [← key hF h.base_eq, ← key hF' h'.base_eq]
  exact ⟨(SSet.mapHomotopyCategory (sectionSpaceRestrictTo p e.inv hf)).mapIso i⟩

end

end HigherAlgebra.Quasicategory
