module

public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.InvertingEdges
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

/-!
# Composites of localizations

Let `f : C ⟶ D` be the localization at a collection `S` of edges, and let `g : D ⟶ E` be the
localization at a collection `T` of edges. Suppose that a collection `R` of edges of `C` contains
`S`, that `f` carries `R` to `T`, and that every edge in `T` is the image of an edge in `R`. Then
the composite of `f` and `g` is the localization at `R`.

An isomorphism of simplicial sets is the localization at the empty collection. So localizations can
be transported along isomorphisms of their sources.
-/

public section

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C D E : SSet.{u}}

/-- An isomorphism of simplicial sets is the localization at the empty collection of edges. -/
theorem isLocalizationAt_of_isIso (f : C ⟶ D) [IsIso f] :
    IsLocalizationAt (fun _ _ _ ↦ False) f := by
  refine ⟨fun _ _ _ h ↦ h.elim, fun X _ ↦ ?_⟩
  have : IsIso ((pre f).app X) := by
    refine ⟨(pre (inv f)).app X, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]
  obtain ⟨hff, hes⟩ := (SimplicialMap.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (MorphismProperty.of_isIso categoricalEquivalences ((pre f).app X)))
  exact ⟨hff, fun F ↦ ⟨fun _ _ _ _ h ↦ h.elim, fun _ ↦ hes.mem_essImage _⟩⟩

variable {S R : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {T : ∀ ⦃x y : D _⦋0⦌⦄, D.Edge x y → Prop}
  {f : C ⟶ D} {g : D ⟶ E}

/-- Let `f` be the localization at `S` and let `g` be the localization at `T`. Let `R` be a
collection that contains `S`, such that `f` carries `R` to `T` and every edge in `T` is the image of
an edge in `R`. Then the composite is the localization at `R`. -/
theorem isLocalizationAt_comp [E.Quasicategory] (hf : IsLocalizationAt S f)
    (hg : IsLocalizationAt T g) (hS : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), S e → R e)
    (hR : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), R e → T (e.map f))
    (hT : ∀ ⦃x y : D _⦋0⦌⦄ (e : D.Edge x y), T e →
      ∃ (x' y' : C _⦋0⦌) (e' : C.Edge x' y'), R e' ∧ (e'.map f).edge = e.edge) :
    IsLocalizationAt R (f ≫ g) := by
  have hfg : InvertsMorphisms R (f ≫ g) := fun x y e he ↦ hg.1 _ (hR e he)
  refine ⟨hfg, fun X _ ↦ ?_⟩
  have hp : (pre (f ≫ g)).app X = (pre g).app X ≫ (pre f).app X := by
    rw [pre_map, NatTrans.comp_app]
  refine ⟨hp ▸ (hg.2 X).1.comp (hf.2 X).1, fun F ↦ ⟨?_, fun hF ↦ ?_⟩⟩
  · rintro ⟨G, ⟨e⟩⟩
    induction G using HomotopyCategory.rec with | mk G => ?_
    obtain ⟨k, rfl⟩ := (functionSpaceVertexEquiv E X).surjective G
    have hk : AreHomotopic ((f ≫ g) ≫ k) F :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound
        ⟨eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ k).symm) ≪≫ e⟩)
    refine (invertsMorphisms_iff_of_areHomotopic hk).1 fun x y e he ↦ ?_
    have := hfg e he
    exact (mapHomotopyCategory k).map_isIso (HomotopyCategory.homMk (e.map (f ≫ g)))
  · obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hf
      fun x y e he ↦ hF e (hS e he)
    have hk' : InvertsMorphisms T k := fun x y e he ↦ by
      obtain ⟨x', y', e', he', h⟩ := hT e he
      refine (isEquivalenceEdge_yonedaEquiv_symm_comp_iff e k).1 ?_
      rw [← h]
      exact (isEquivalenceEdge_yonedaEquiv_symm_comp_iff (e'.map f) k).2
        ((invertsMorphisms_iff_of_areHomotopic hk).2 hF e' he')
    obtain ⟨l, hl⟩ := exists_areHomotopic_comp_of_isLocalizationAt hg hk'
    have h : AreHomotopic ((f ≫ g) ≫ l) F := by
      rw [Category.assoc]
      exact (hl.comp_left f).trans hk
    obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
    exact ⟨HomotopyCategory.mk (functionSpaceVertexEquiv E X l),
      ⟨eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ l)) ≪≫ e⟩⟩

/-- Localizations can be transported along an isomorphism of their sources. -/
theorem isLocalizationAt_of_isIso_comp [E.Quasicategory] {W : Set ((Δ[1] : SSet.{u}) ⟶ D)}
    (i : C ⟶ D) [IsIso i]
    (h : IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ≫ i ∈ W) (i ≫ g)) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) g := by
  have hi {x y : D _⦋0⦌} (e : D.Edge x y) :
      SSet.yonedaEquiv.symm (e.map (inv i)).edge ≫ i = SSet.yonedaEquiv.symm e.edge := by
    rw [Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  have := isLocalizationAt_comp (R := fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W)
    (isLocalizationAt_of_isIso (inv i)) h (fun _ _ _ h ↦ h.elim)
    (fun x y e he ↦ (hi e).symm ▸ he) fun x y e he ↦ ⟨_, _, e.map i, ?_, ?_⟩
  · rwa [IsIso.inv_hom_id_assoc] at this
  · rwa [Edge.map_edge, ← yonedaEquiv_symm_comp]
  · refine SSet.yonedaEquiv.symm.injective ?_
    rw [Edge.map_edge, ← yonedaEquiv_symm_comp, Edge.map_edge, ← yonedaEquiv_symm_comp,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end HigherAlgebra.Localization
