module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Weak Cartesian structures in terms of homotopy categories

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category. The condition that a map `F : X ⟶ D` is a
weak Cartesian structure depends only on the functor of homotopy categories given by `F`. It says
that this functor carries each object to the product of the values of its components, and that it
inverts the coCartesian maps over active maps to `⟨1⟩`.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategories
  HigherAlgebra.Quasicategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X D : SSet.{u}} [X.Quasicategory] [D.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {F : X ⟶ D}

/-- A lax Cartesian structure carries each object of the homotopy category to the product of the
values of its components. -/
theorem isOperadMonoid_iff_homotopyCategory (hp : IsCocartesianFibration p) :
    IsOperadMonoid p F ↔ ∀ (N : FinitePointed.{u}) (s : X.HomotopyCategory)
      (z : ULift.{u} (Fin N.arity) → X.HomotopyCategory) (e : ∀ i, s ⟶ z i),
        (homotopyCategoryToBase p).obj s = N →
        (∀ i, (homotopyCategoryToBase p).IsStronglyCocartesian (ρ N i) (e i)) →
          ExhibitsProduct fun i ↦ (mapHomotopyCategory F).map (e i) := by
  rw [isOperadMonoid_iff_exhibitsProduct]
  refine ⟨fun h N s z e hs he ↦ ?_, fun h N x hx z e he ↦ ?_⟩
  · induction s using HomotopyCategory.rec with | mk x => ?_
    obtain ⟨z, rfl⟩ : ∃ z' : ULift.{u} (Fin N.arity) → X _⦋0⦌,
      (fun i ↦ HomotopyCategory.mk (z' i)) = z := ⟨fun i ↦ HomotopyCategory.objEquiv (z i), rfl⟩
    choose e' he' using fun i ↦
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (e i)
    obtain rfl : (fun i ↦ homMk (e' i)) = e := funext he'
    exact h N x (homotopyCategoryToBase_obj_eq_iff.1 hs) z e' fun i ↦
      (isStronglyCocartesian_homMk_iff hp).1 (he i)
  · exact h N _ _ (fun i ↦ homMk (e i)) (homotopyCategoryToBase_obj_eq_iff.2 hx) fun i ↦
      (he i).isStronglyCocartesian_homMk

/-- The conditions for a weak Cartesian structure in terms of homotopy categories. -/
theorem isWeakCartesianStructure_iff_homotopyCategory (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad p) :
    IsWeakCartesianStructure p F ↔ IsOperadMonoid p F ∧
      ∀ ⦃N : FinitePointed.{u}⦄ ⦃s t : X.HomotopyCategory⦄ (k : s ⟶ t),
        (homotopyCategoryToBase p).IsStronglyCocartesian (toOne N) k →
          IsIso ((mapHomotopyCategory F).map k) := by
  refine and_congr_right fun _ ↦ ⟨fun h N s t k hk ↦ ?_,
    fun h ↦ ⟨⟨hp, hop⟩, fun n α hα f hf hc ↦ ?_⟩⟩
  · induction s using HomotopyCategory.rec with | mk x => ?_
    induction t using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom k
    have he := (isStronglyCocartesian_homMk_iff hp).1 hk
    have := h.2 N.arity (toOne N) (toOne_preimage_none N) _
      ((symm_edge_comp_eq_nerveEdge_iff e _).2 he.1) he.2
    rw [← yonedaEquiv_symm_edge_map] at this
    exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 this
  · obtain rfl := eq_toOne hα
    obtain ⟨x, y, e, rfl⟩ : ∃ (x y : X _⦋0⦌) (e : Edge x y), SSet.yonedaEquiv.symm e.edge = f :=
      ⟨_, _, Edge.mk' (SSet.yonedaEquiv f), Equiv.symm_apply_apply _ _⟩
    have := h (homMk e) ((isStronglyCocartesian_homMk_iff hp).2
      ⟨(symm_edge_comp_eq_nerveEdge_iff e _).1 hf, hc⟩)
    rw [← yonedaEquiv_symm_edge_map]
    exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).2 this

end HigherAlgebra.Operad
