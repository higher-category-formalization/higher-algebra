module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate

/-!
# Transformations out of a left Kan extension

Let `F` and `G` be functors from the nerve of a category `D` to a quasicategory, and suppose that
`F` is a left Kan extension of its restriction to a full subcategory `A`. If `F` and `G` agree on
`A`, then there is a transformation from `F` to `G` which is constant on `A`. Two transformations
with the same restriction to `A` have the same components in the homotopy category. Both statements
follow because restriction to `A` is a trivial Kan fibration on the mapping spaces out of `F`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories (exists_edge_eq edge_app_zero edge_app_one)
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K B C : SSet.{u}}

/-- The component of a homotopy at a vertex as a simplex of the target. -/
theorem homEdge_edge {F G : B ⟶ C} (H : SSet.Homotopy F G) (x : B _⦋0⦌) :
    (homEdge H x).edge = H.h.app (op ⦋1⦌) (B.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) := by
  refine (SSet.yonedaEquiv.symm_apply_eq.1 (homEdge_yoneda H x)).trans
    ((SSet.yonedaEquiv_comp _ _).trans ?_)
  refine congrArg (H.h.app (op ⦋1⦌)) (_root_.Prod.ext ?_ rfl)
  exact congrArg (fun z ↦ B.map z x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A homotopy as an edge of the simplicial set of maps. -/
private theorem exists_edge {F G : B ⟶ C} (H : SSet.Homotopy F G) :
    ∃ e : Edge (functionSpaceVertexEquiv _ C F) (functionSpaceVertexEquiv _ C G),
      SSet.yonedaEquiv.symm e.edge = curry H.h := by
  have h := exists_edge_eq (curry H.h)
  rw [curry_app_vertex, curry_app_vertex] at h
  have h₀ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H.h = F := H.h₀
  have h₁ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H.h = G := H.h₁
  rwa [h₀, h₁] at h

private theorem exists_homotopy {F G : B ⟶ C}
    (e : Edge (functionSpaceVertexEquiv _ C F) (functionSpaceVertexEquiv _ C G)) :
    ∃ H : SSet.Homotopy F G, H.h = uncurry (SSet.yonedaEquiv.symm e.edge) := by
  have h (k) := curry_app_vertex (uncurry (SSet.yonedaEquiv.symm e.edge)) k
  simp only [curry_uncurry] at h
  exact ⟨{ h := uncurry (SSet.yonedaEquiv.symm e.edge)
           h₀ := (functionSpaceVertexEquiv _ C).injective ((h _).symm.trans (edge_app_zero e))
           h₁ := (functionSpaceVertexEquiv _ C).injective ((h _).symm.trans (edge_app_one e))
           rel := ((Subcomplex.isInitialBot (X := B)).isInitialObj
            (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }, rfl⟩

private theorem homMk_eq_of_edge_eq {x y x' y' : C _⦋0⦌} {a b : Edge x y} {a' b' : Edge x' y'}
    (hx : x = x') (hy : y = y') (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : homMk a = homMk b) : homMk a' = homMk b' := by
  subst hx hy
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  exact h

section

variable [B.Quasicategory] [C.Quasicategory] {P : ObjectProperty B.HomotopyCategory} {F G : B ⟶ C}

private theorem exists_extension (hF : IsPointwiseLeftKan P F)
    (H₀ : SSet.Homotopy ((fullSubcategory B P).ι ≫ F) ((fullSubcategory B P).ι ≫ G)) :
    ∃ H : SSet.Homotopy F G, (fullSubcategory B P).ι ▷ Δ[1] ≫ H.h = H₀.h := by
  have := quasicategory_ihom B C
  have := quasicategory_ihom (fullSubcategory B P : SSet.{u}) C
  let p := (pre (fullSubcategory B P).ι).app C
  obtain ⟨e₀, he₀⟩ := exists_edge H₀
  let d : Edge (p.app _ (functionSpaceVertexEquiv _ C F))
      (p.app _ (functionSpaceVertexEquiv _ C G)) :=
    .mk e₀.edge (e₀.src_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
      (e₀.tgt_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
  obtain ⟨φ, hφ⟩ := (bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan P F G hF).2 (homMk d)
  obtain ⟨e, rfl⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  have : InnerFibration p := ((quasicategoryIsofibrations_iff _).1
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ C)).1
  obtain ⟨e', he', -⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration p e d hφ
  obtain ⟨H, hH⟩ := exists_homotopy e'
  refine ⟨H, ?_⟩
  rw [hH, ← uncurry_pre_app, yonedaEquiv_symm_comp]
  refine (congrArg (fun z : Edge _ _ ↦ uncurry (SSet.yonedaEquiv.symm z.edge)) he').trans ?_
  exact (congrArg uncurry he₀).trans (uncurry_curry _)

private theorem homMk_homEdge_eq (hF : IsPointwiseLeftKan P F) (H H' : SSet.Homotopy F G)
    (h : (fullSubcategory B P).ι ▷ Δ[1] ≫ H.h = (fullSubcategory B P).ι ▷ Δ[1] ≫ H'.h)
    (x : B _⦋0⦌) : homMk (homEdge H x) = homMk (homEdge H' x) := by
  have := quasicategory_ihom B C
  obtain ⟨e, he⟩ := exists_edge H
  obtain ⟨e', he'⟩ := exists_edge H'
  have key : homMk e = homMk e' := by
    refine (bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan P F G hF).1 ?_
    have he'' : e.map ((pre (fullSubcategory B P).ι).app C) =
        e'.map ((pre (fullSubcategory B P).ι).app C) := by
      refine Edge.ext (SSet.yonedaEquiv.symm.injective ?_)
      rw [Edge.map_edge, Edge.map_edge, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, he,
        he', curry_pre_app, curry_pre_app, h]
    exact congrArg homMk he''
  have hx {H : SSet.Homotopy F G} {e : Edge (functionSpaceVertexEquiv _ C F)
      (functionSpaceVertexEquiv _ C G)} (he : SSet.yonedaEquiv.symm e.edge = curry H.h) :
      (e.map (evalAtVertex x C)).edge = (homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← yonedaEquiv_symm_comp, he, comp_evalAtVertex, uncurry_curry]
    exact (homEdge_yoneda H x).symm
  exact homMk_eq_of_edge_eq (evalAtVertex_app_functionSpaceVertexEquiv _ _)
    (evalAtVertex_app_functionSpaceVertexEquiv _ _) (hx he) (hx he')
    (congrArg (mapHomotopyCategory (evalAtVertex x C)).map key)

end

namespace IsFullInclusion

variable {A D : Type u} [SmallCategory A] [SmallCategory D] {j : A ⥤ D} [C.Quasicategory]
  {P : ObjectProperty (nerve D).HomotopyCategory} {F G : nerve D ⟶ C}

/-- Let `F` be a left Kan extension of its restriction to the full subcategory `A`. Then every
transformation from the restriction of `F` to the restriction of `G` extends to a transformation
from `F` to `G`. -/
theorem exists_homotopy (h : IsFullInclusion j P) (hF : IsPointwiseLeftKan P F)
    (H₀ : SSet.Homotopy (nerveMap j ≫ F) (nerveMap j ≫ G)) :
    ∃ H : SSet.Homotopy F G, nerveMap j ▷ Δ[1] ≫ H.h = H₀.h := by
  obtain ⟨e, -, he⟩ := h.exists_iso_fullSubcategory
  have hi (x : (Δ[1] : SSet.{u}) _⦋0⦌) : lift (𝟙 _) (SSet.const x) ≫ e.inv ▷ Δ[1] ≫ H₀.h =
    e.inv ≫ lift (𝟙 _) (SSet.const x) ≫ H₀.h := rfl
  obtain ⟨H, hH⟩ := exists_extension (G := G) hF
    { h := e.inv ▷ Δ[1] ≫ H₀.h
      h₀ := (hi _).trans ((congrArg (e.inv ≫ ·) H₀.h₀).trans (by
        exact (Iso.inv_comp_eq e).2 (congrArg (· ≫ _) he).symm))
      h₁ := (hi _).trans ((congrArg (e.inv ≫ ·) H₀.h₁).trans (by
        exact (Iso.inv_comp_eq e).2 (congrArg (· ≫ _) he).symm))
      rel := ((Subcomplex.isInitialBot (X := (fullSubcategory (nerve D) P : SSet.{u}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine ⟨H, ?_⟩
  refine (congrArg (· ▷ (Δ[1] : SSet.{u}) ≫ H.h) he).symm.trans ?_
  rw [comp_whiskerRight, Category.assoc, hH, ← comp_whiskerRight_assoc, e.hom_inv_id,
    id_whiskerRight, Category.id_comp]

/-- Let `F` be a left Kan extension of its restriction to the full subcategory `A`. Two
transformations from `F` to `G` with the same restriction to `A` have the same components in the
homotopy category. -/
theorem homMk_homEdge_eq (h : IsFullInclusion j P) (hF : IsPointwiseLeftKan P F)
    {H H' : SSet.Homotopy F G} (hH : nerveMap j ▷ Δ[1] ≫ H.h = nerveMap j ▷ Δ[1] ≫ H'.h)
    (x : (nerve D) _⦋0⦌) : homMk (homEdge H x) = homMk (homEdge H' x) := by
  obtain ⟨e, -, he⟩ := h.exists_iso_fullSubcategory
  refine Limits.homMk_homEdge_eq hF H H' ?_ x
  rwa [← he, comp_whiskerRight, Category.assoc, Category.assoc, cancel_epi] at hH

end IsFullInclusion

end HigherAlgebra.Limits
