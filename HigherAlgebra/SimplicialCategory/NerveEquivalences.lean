module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Equivalences in a simplicial nerve, by precomposition

Let `f : x ⟶ y` be a morphism of a simplicial category `C`. Assume that precomposition with `f` is a
weak homotopy equivalence on the mapping spaces to `x` and to `y`. We show that the edge of `f` in
the simplicial nerve of `C` is an equivalence. On path components, precomposition with `f` is a
bijection for the targets `x` and `y`, so `f` has an inverse in the homotopy category.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe v u

namespace HigherAlgebra.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

local notation "π" => simplicialHomClassFunctor C

private theorem bijective_precomp {x y z : C} (f : x ⟶ y)
    (h : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{v} f z)) :
    Function.Bijective fun g : (π).obj y ⟶ (π).obj z ↦ (π).map f ≫ g := by
  have hb := bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _
    (Localization.inverts _ simplicialGeometricWeakEquivalences _ h)
  have e : (fun g : (π).obj y ⟶ (π).obj z ↦ (π).map f ≫ g) =
      SSet.mapπ₀ (eHomWhiskerRight SSet.{v} f z) := funext fun g ↦ by
    obtain ⟨g, rfl⟩ := homMk_surjective y z g
    exact homMk_comp _ _
  exact e ▸ hb

/-- A morphism of a simplicial category gives an equivalence in the simplicial nerve, if
precomposition with it is a weak homotopy equivalence on the mapping spaces to its source and to its
target. -/
theorem isEquivalenceEdge_simplicialNerveEdge [(SimplicialNerve C).Quasicategory] {x y : C}
    (f : x ⟶ y) (hx : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{v} f x))
    (hy : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{v} f y)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge) := by
  rw [EdgeClass.isEquivalenceEdge_edge_iff]
  have : IsIso ((simplicialHomClassFunctor C).map f) := by
    obtain ⟨g, hg⟩ := (bijective_precomp f hx).2 (𝟙 _)
    refine ⟨g, hg, (bijective_precomp f hy).1 ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (π).map f) hg).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have : IsIso ((nerveHomotopyCategoryToComponents C).map
      (SSet.HomotopyCategory.homMk (simplicialNerveEdge f))) :=
    (nerveHomotopyCategoryToComponents_map_edge f).symm ▸ this
  exact isIso_of_reflects_iso _ (nerveHomotopyCategoryToComponents C)

end HigherAlgebra.SimplicialCategory
