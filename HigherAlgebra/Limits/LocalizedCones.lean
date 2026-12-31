module

public import HigherAlgebra.Quasicategories.DecreasingFamilies
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
-- Reuse the private lemma `isEquivalenceEdge_comp_iff` on the arrows that a localization inverts.
import all HigherAlgebra.Localization.CocartesianFibration
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.TruncationFiniteProducts

/-!
# Localizations between colimits in full subcategories

Let `R ≤ W` be classes of objects of a quasicategory `C`, such that `R` is reflective. Consider a
map from a cone `c₀` to a cone `c₁`, where `c₀` is a colimit in the full subcategory on `W` and `c₁`
is a colimit in the full subcategory on `R`. If this map is an `R`-localization at each vertex of
the diagram, then it is an `R`-localization at the cone point.

We apply this to the functors `x : S ⟶ C` with `x s` in `D s`, for a decreasing family `D` of
reflective classes. The functors `x` such that `x s ⟶ x t` is a localization for each edge `s ⟶ t`
are closed under the colimits computed at each vertex.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open SSet (Subcomplex stdSimplex Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- The arrow of `C` that belongs to a vertex of `Fun(Δ[1], C)`. -/
private noncomputable abbrev arrowOf (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm v

private theorem arrowVertexEdge_edge (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (arrowVertexEdge v).edge = SSet.yonedaEquiv (arrowOf v) := by
  obtain ⟨f, rfl⟩ := (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).surjective v
  rw [arrowOf, Equiv.symm_apply_apply]
  exact congrArg SSet.yonedaEquiv (edgeOfArrowVertex_arrowVertex f)

private theorem yonedaEquiv_inr_comp {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q) = q.app (op ⦋0⦌)
      ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) := by
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (q.app (op ⦋0⦌)) ((congrArg SSet.yonedaEquiv
    (Category.id_comp (simplicialJoinInr K Δ[0])).symm).trans (SSet.yonedaEquiv_comp _ _))

private theorem isIso_arrowVertexEdge_iff [C.Quasicategory]
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsIso (homMk (arrowVertexEdge v)) ↔ IsEquivalenceEdge (arrowOf v) :=
  ⟨isIso_homMk_of_edge_eq _ _ (arrowVertexEdge_edge v),
    isIso_homMk_of_edge_eq _ _ (arrowVertexEdge_edge v).symm⟩

private theorem isEquivalenceEdge_comp_iff_of_isFullyFaithful [C.Quasicategory]
    {D : SSet.{u}} [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (f ≫ F) ↔ IsEquivalenceEdge f := by
  obtain ⟨φ⟩ := hF.ordinary
  have h : (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge =
      ((Edge.mk' (SSet.yonedaEquiv f)).map F).edge := SSet.yonedaEquiv_comp f F
  refine ⟨fun k ↦ ?_, fun k ↦ isIso_homMk_of_edge_eq _ _ h.symm ?_⟩
  · have : IsIso ((SSet.mapHomotopyCategory F).map (homMk (Edge.mk' (SSet.yonedaEquiv f)))) :=
      isIso_homMk_of_edge_eq _ _ h k
    exact φ.isIso_of_isIso_map _
  · have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f))) := k
    exact inferInstanceAs
      (IsIso ((SSet.mapHomotopyCategory F).map (homMk (Edge.mk' (SSet.yonedaEquiv f)))))

variable [C.Quasicategory]

/-- The left adjoint of the inclusion of a full subcategory inverts exactly the arrows that are
inverted by the objects of this subcategory. -/
theorem isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy {R : ObjectProperty C.HomotopyCategory}
    [R.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C R : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C R).ι) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (f ≫ L) ↔ f ∈ arrowsInvertedBy R := by
  have : (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := Localization.isEquivalenceEdge_comp_iff
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL) f
  have hR := essentialImageProperty_of_leftAdjoint_fullSubcategory hL
  exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι R)
    (f ≫ L)).symm.trans (h.trans (iff_of_eq (congrArg (f ∈ arrowsInvertedBy ·) hR)))

/-- **Localization at a cone point.** Let `R ≤ W` be classes of objects of `C` with `R` reflective.
Let `α` be a map from a colimit cone in the full subcategory on `W` to a colimit cone in the full
subcategory on `R`. If `α` is an `R`-localization at each vertex of the diagram, then it is an
`R`-localization at each vertex of the cone. -/
theorem isLocalizationMorphism_of_isColimitDiagram {K : SSet.{u}}
    {R W : ObjectProperty C.HomotopyCategory} [R.IsClosedUnderIsomorphisms] (hRW : R ≤ W)
    (hR : IsReflectiveSubcategory R) {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {c₀ : simplicialRightCone K ⟶ (fullSubcategory C W : SSet.{u})} (h₀ : IsColimitDiagram c₀)
    {c₁ : simplicialRightCone K ⟶ (fullSubcategory C R : SSet.{u})} (h₁ : IsColimitDiagram c₁)
    (e₀ : α ≫ arrowEndpoint C 0 = c₀ ≫ (fullSubcategory C W).ι)
    (e₁ : α ≫ arrowEndpoint C 1 = c₁ ≫ (fullSubcategory C R).ι)
    (hα : ∀ k : K _⦋0⦌, IsLocalizationMorphism R ((SSet.functionSpaceVertexEquiv Δ[1] C).symm
      ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k)))
    (w : (simplicialRightCone K) _⦋0⦌) :
    IsLocalizationMorphism R ((SSet.functionSpaceVertexEquiv Δ[1] C).symm
      (α.app (op ⦋0⦌) w)) := by
  have : (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := hR
  let j : (fullSubcategory C R : SSet.{u}) ⟶ (fullSubcategory C W : SSet.{u}) :=
    Subcomplex.homOfLE fun _ _ hx v ↦ hRW _ (hx v)
  have hL' : IsQuasicategoryLeftAdjoint ((fullSubcategory C W).ι ≫ L) j :=
    isQuasicategoryLeftAdjoint_of_fullyFaithful (j := 𝟙 _) (isFullyFaithful_fullSubcategory_ι W)
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (SSet.categoricalEquivalences.id_mem _)) hL (.refl _) (.refl _)
  let β := α ≫ (ihom (Δ[1] : SSet.{u})).map L
  have hβ (w) : arrowOf (β.app (op ⦋0⦌) w) = arrowOf (α.app (op ⦋0⦌) w) ≫ L := by
    rw [arrowOf, Equiv.symm_apply_eq, ← SSet.functionSpaceVertexEquiv_post,
      Equiv.apply_symm_apply]
    rfl
  have hβ' (i : Fin 2) : β ≫ arrowEndpoint _ i = (α ≫ arrowEndpoint C i) ≫ L := by
    rw [Category.assoc, Category.assoc, arrowEndpoint_postcomp]
  have ht (w) : R (mk (edgeTarget (arrowOf (α.app (op ⦋0⦌) w)))) := by
    have h : edgeTarget (arrowOf (α.app (op ⦋0⦌) w)) =
        ((α ≫ arrowEndpoint C 1).app (op ⦋0⦌) w) := by
      obtain ⟨f, hf⟩ := (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).surjective
        (α.app (op ⦋0⦌) w)
      rw [← hf, arrowOf, Equiv.symm_apply_apply]
      exact ((congrArg ((arrowEndpoint C 1).app (op ⦋0⦌)) hf).symm.trans
        (evalAtVertex_app_functionSpaceVertexEquiv f _)).symm
    rw [h, e₁]
    exact (mem_fullSubcategory_obj_zero _ _).1 (c₁.app (op ⦋0⦌) w).2
  have key (w) : IsLocalizationMorphism R (arrowOf (α.app (op ⦋0⦌) w)) ↔
      IsIso (homMk (arrowVertexEdge (β.app (op ⦋0⦌) w))) := by
    rw [isIso_arrowVertexEdge_iff, hβ, isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hL,
      isLocalizationMorphism_iff_mem_arrowsInvertedBy]
    exact and_iff_right (ht w)
  have hb (k : K _⦋0⦌) := (key _).1 (hα k)
  have ha := isIso_apex_of_isColimitDiagram β ?_ ?_ hb
  · rw [key]
    obtain ⟨k, rfl⟩ | ⟨v, rfl⟩ := simplicialJoin_vertex_mem_range K Δ[0] w
    · exact hb k
    · obtain rfl : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact (congrArg (fun v ↦ IsIso (homMk (arrowVertexEdge v))) (yonedaEquiv_inr_comp β)).mp ha
  · exact (congrArg IsColimitDiagram ((hβ' 0).trans (congrArg (· ≫ L) e₀))).mpr
      (hL'.isColimitDiagram_comp _ h₀)
  · exact (congrArg IsColimitDiagram ((hβ' 1).trans (congrArg (· ≫ L) e₁))).mpr
      ((isColimitDiagram_comp_iff_of_areHomotopic (areHomotopic_ι_comp_reflector hL) c₁).2 h₁)

/-- Let `D` be a decreasing family of reflective classes of objects of `C`, indexed by the vertices
of `S`. Let `c` be a cone of functors `S ⟶ C` with values in the classes `D s`, such that the values
of `c` at each `s` form a colimit cone in the full subcategory on `D s`. If each functor `x` of the
diagram sends each edge `s ⟶ t` to a localization for `D t`, then so does each functor of the
cone. -/
theorem isLocalizationMorphism_of_isColimitDiagram_pointwiseEval {K S : SSet.{u}}
    {D : S _⦋0⦌ → ObjectProperty C.HomotopyCategory} (hD : ∀ {s t : S _⦋0⦌}, Edge s t → D t ≤ D s)
    (hD' : ∀ s, (D s).IsClosedUnderIsomorphisms) (hR : ∀ s, IsReflectiveSubcategory (D s))
    {c : simplicialRightCone K ⟶ (pointwiseFullSubcategory D : SSet.{u})}
    (hc : ∀ s, IsColimitDiagram (c ≫ pointwiseEval D s)) {s t : S _⦋0⦌} (e : Edge s t)
    (hK : ∀ k : K _⦋0⦌, IsLocalizationMorphism (D t) (SSet.yonedaEquiv.symm e.edge ≫
      (SSet.functionSpaceVertexEquiv S C).symm
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).1))
    (w : (simplicialRightCone K) _⦋0⦌) :
    IsLocalizationMorphism (D t) (SSet.yonedaEquiv.symm e.edge ≫
      (SSet.functionSpaceVertexEquiv S C).symm (c.app (op ⦋0⦌) w).1) := by
  have := hD' t
  let f := SSet.yonedaEquiv.symm e.edge
  let α := c ≫ (pointwiseFullSubcategory D).ι ≫ (MonoidalClosed.pre f).app C
  have hv (x : ((ihom S).obj C) _⦋0⦌) : arrowOf (((MonoidalClosed.pre f).app C).app (op ⦋0⦌) x) =
      f ≫ (SSet.functionSpaceVertexEquiv S C).symm x := by
    rw [arrowOf, Equiv.symm_apply_eq, ← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  have hf (i : Fin 2) (r : S _⦋0⦌) (hr : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = r) :
      α ≫ arrowEndpoint C i = (c ≫ pointwiseEval D r) ≫ (fullSubcategory C (D r)).ι := by
    subst hr
    have h : (MonoidalClosed.pre f).app C ≫ arrowEndpoint C i =
        evalAtVertex (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) C := by
      rw [arrowEndpoint_eq_evalAtVertex, comp_evalAtVertex, MonoidalClosed.uncurry_pre,
        CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      rfl
    rw [Category.assoc, Category.assoc, h, Category.assoc, pointwiseEval_ι]
  have h := isLocalizationMorphism_of_isColimitDiagram (hD e) (hR t) (α := α) (hc s) (hc t)
    (hf 0 s ((CombinatorialModelPresentability.edgeOfSimplicialMap f).src_eq.symm.trans
      ((congrArg (S.δ 1) (Equiv.apply_symm_apply _ _)).trans e.src_eq)))
    (hf 1 t ((CombinatorialModelPresentability.edgeOfSimplicialMap f).tgt_eq.symm.trans
      ((congrArg (S.δ 0) (Equiv.apply_symm_apply _ _)).trans e.tgt_eq)))
    (fun k ↦ (iff_of_eq (congrArg _ (hv _))).2 (hK k)) w
  exact (iff_of_eq (congrArg _ (hv _))).1 h

/-- Let `x ⟶ g x` be a natural transformation from the identity of `C` to a functor with values in
the full subcategory on `R`. If its components are inverted by the objects of `R`, then `g` is
homotopic to each left adjoint of the inclusion of the full subcategory. -/
theorem areHomotopic_leftAdjoint_of_mem_arrowsInvertedBy {R : ObjectProperty C.HomotopyCategory}
    [R.IsClosedUnderIsomorphisms] {L g : C ⟶ (fullSubcategory C R : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C R).ι) (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 C) (h₁ : SSet.ι₁ ≫ H = g ≫ (fullSubcategory C R).ι)
    (hH : ∀ x : C _⦋0⦌, lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H ∈ arrowsInvertedBy R) :
    AreHomotopic L g := by
  have : (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory R
  have key := areHomotopic_of_pointwise_isIso (H ≫ L) rfl rfl fun x ↦ by
    rw [← Category.assoc]
    exact (isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hL _).2 (hH x)
  rw [← Category.assoc, h₀, Category.id_comp, ← Category.assoc, h₁, Category.assoc] at key
  have h := (areHomotopic_ι_comp_reflector hL).comp_left g
  rw [Category.comp_id] at h
  exact key.trans h

end HigherAlgebra.Limits
