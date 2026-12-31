module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
-- Reuse the private isomorphism `nerveAsSmallIso` of nerves in two universes.
import all HigherAlgebra.Nerve.AbelianProjectiveObjects
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-!
# Maps to a nerve and functors on the homotopy category

Let `S` be a simplicial set and let `A` be a category. A functor from the homotopy category of `S`
to `A` gives a map from `S` to the nerve of `A`. It is the only map that sends each edge to the
value of the functor on the morphism of the edge.

Suppose that the canonical map from `S` to the nerve of its homotopy category is a categorical
equivalence. If the functor is an equivalence of categories, then we prove that the map from `S` to
the nerve of `A` is a categorical equivalence.

The morphisms of `A` may be in a smaller universe than the simplices of `S`. We use a copy of `A` in
the larger universe, whose nerve is isomorphic to the nerve of `A`.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe w v u

namespace HigherAlgebra

private theorem subsingleton_hom_stdSimplex_one (a b : (Δ[1] : SSet.{w}).HomotopyCategory) :
    Subsingleton (a ⟶ b) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  congr 1
  refine SSet.Edge.ext (stdSimplex.ext _ _ fun j => ?_)
  match j with
  | 0 => exact congrArg (fun v : (Δ[1] : SSet.{w}) _⦋0⦌ => v 0) (e.src_eq.trans e'.src_eq.symm)
  | 1 => exact congrArg (fun v : (Δ[1] : SSet.{w}) _⦋0⦌ => v 0) (e.tgt_eq.trans e'.tgt_eq.symm)

private theorem unit_app_obj {S : SSet.{w}} (s : S _⦋1⦌) (i : Fin 2) :
    ((nerveAdjunction.unit.app S).app (op ⦋1⦌) s).obj i =
      SSet.HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s) :=
  (congrArg nerveEquiv ((nerveAdjunction.unit.app S).naturality_apply
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s)).symm.trans
      (HigherToposTheory.nerveAdjunction_unit_vertex _)

/-- The canonical map to the nerve of the homotopy category sends an edge to its morphism. -/
theorem nerveAdjunction_unit_app_edge {S : SSet.{w}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s = ComposableArrows.mk₁ (homMk (Edge.mk' s)) := by
  let ι : (Δ[1] : SSet.{w}) _⦋1⦌ := yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{w}) ⟶ S := yonedaEquiv.symm s
  have hp : p.app _ ι = s := yonedaEquiv_symm_app_id s
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{w})).app (op ⦋1⦌) ι =
      ComposableArrows.mk₁ (homMk (Edge.mk' ι)) := by
    have := subsingleton_hom_stdSimplex_one.{w}
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · refine (unit_app_obj ι 0).trans ?_
      rw [← SimplexCategory.δ_one_eq_const]
      rfl
    · refine (unit_app_obj ι 1).trans ?_
      rw [← SimplexCategory.δ_zero_eq_const]
      rfl
  have h : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app _ ι) =
      (nerveMap (mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{w})).app (op ⦋1⦌) ι) :=
    ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality p) (op ⦋1⦌)) ι
  rw [hp, hΔ, nerveMap_app_mk₁, mapHomotopyCategory_map_homMk] at h
  rw [h]
  exact ComposableArrows.arrowEquiv.injective (Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((Edge.mk' ι).map p).toTruncated (Edge.mk' s).toTruncated hp)

variable {A : Type u} [Category.{v} A] {S : SSet.{max u v}}

private noncomputable def ofFunctor (H : S.HomotopyCategory ⥤ A) : S ⟶ nerve A :=
  nerveAdjunction.unit.app S ≫ nerveMap (H ⋙ AsSmall.up.{v, u, max u v}) ≫ nerveAsSmallIso.hom

private theorem ofFunctor_app_edge (H : S.HomotopyCategory ⥤ A) (s : S _⦋1⦌) :
    (ofFunctor H).app (op ⦋1⦌) s = ComposableArrows.mk₁ (H.map (homMk (Edge.mk' s))) := by
  refine (congrArg (fun x => ((nerveMap (H ⋙ AsSmall.up.{v, u, max u v}) ≫
    nerveAsSmallIso.hom).app (op ⦋1⦌)) x) (nerveAdjunction_unit_app_edge s)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl
    (show _ = 𝟙 _ ≫ H.map (homMk (Edge.mk' s)) ≫ 𝟙 _ by
      rw [Category.id_comp, Category.comp_id]
      rfl)

private theorem hom_nerve_ext_of_edges {f g : S ⟶ nerve A}
    (h : ∀ s : S _⦋1⦌, f.app (op ⦋1⦌) s = g.app (op ⦋1⦌) s) : f = g :=
  (cancel_mono nerveAsSmallIso.inv).1
    (nerve_hom_ext_of_edges fun s => congrArg (nerveAsSmallIso.inv.app (op ⦋1⦌)) (h s))

/-- A functor `H` from the homotopy category of `S` to `A` gives a unique map from `S` to the nerve
of `A` that sends each edge to the value of `H` on its morphism. -/
theorem existsUnique_hom_nerve (H : S.HomotopyCategory ⥤ A) :
    ∃! Φ : S ⟶ nerve A, ∀ s : S _⦋1⦌,
      Φ.app (op ⦋1⦌) s = ComposableArrows.mk₁ (H.map (homMk (Edge.mk' s))) :=
  ⟨ofFunctor H, ofFunctor_app_edge H, fun _ hΦ =>
    hom_nerve_ext_of_edges fun s => (hΦ s).trans (ofFunctor_app_edge H s).symm⟩

/-- Let the canonical map from `S` to the nerve of its homotopy category be a categorical
equivalence, and let `H` be an equivalence from the homotopy category to `A`. Then the map from `S`
to the nerve of `A` given by `H` is a categorical equivalence. -/
theorem categoricalEquivalences_of_hom_nerve
    (hS : categoricalEquivalences (nerveAdjunction.unit.app S)) (H : S.HomotopyCategory ⥤ A)
    [H.IsEquivalence] {Φ : S ⟶ nerve A} (hΦ : ∀ s : S _⦋1⦌,
      Φ.app (op ⦋1⦌) s = ComposableArrows.mk₁ (H.map (homMk (Edge.mk' s)))) :
    categoricalEquivalences Φ := by
  rw [(existsUnique_hom_nerve H).unique hΦ (ofFunctor_app_edge H)]
  have : (AsSmall.up.{v, u, max u v} (C := A)).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  exact MorphismProperty.comp_mem _ _ _ hS (MorphismProperty.comp_mem _ _ _
    (HigherToposTheory.categoricalEquivalences_nerveMap _)
    (MorphismProperty.of_isIso _ _))

end HigherAlgebra
