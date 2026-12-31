module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import all HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Fully faithful left adjoints from invertible universal arrows

In [HA 4.7.3.13 and 4.7.3.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=688),
one obtains invertible universal arrows for a comparison functor by resolving
objects by free objects. Here we deduce the global adjunction and the criterion
for the comparison to be an equivalence. We need no compatibility between the
chosen universal arrows.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialMap
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {C B : SSet.{u}} [C.Quasicategory] [B.Quasicategory] {U : C ⟶ B}

/-- If every object of the target admits an invertible universal arrow for
`U`, then `U` has a fully faithful left adjoint. -/
public theorem exists_fullyFaithfulLeftAdjoint_of_universalEquivalences
    (h : ∀ b : B _⦋0⦌, ∃ (x : C _⦋0⦌) (α : Edge b (U.app (op ⦋0⦌) x)),
      IsUniversalArrow U b x α ∧ IsIso (homMk α)) :
    ∃ L : B ⟶ C, IsQuasicategoryLeftAdjoint L U ∧ IsFullyFaithful L := by
  obtain ⟨L, hL⟩ := exists_quasicategoryLeftAdjoint_of_universalArrows U fun b ↦ by
    obtain ⟨x, α, hα, _⟩ := h b
    exact ⟨x, α, hα⟩
  obtain ⟨a⟩ := hL.nonempty_adjunction
  refine ⟨L, hL, (hL.isFullyFaithful_iff_isIso_unit a).2 fun b ↦ ?_⟩
  induction b using HomotopyCategory.rec with | mk b => ?_
  obtain ⟨x, α, hα, hi⟩ := h b
  -- The universal arrow factors through the unit by an isomorphism.
  obtain ⟨e, he⟩ := exists_iso_homEquiv_eq_of_universalArrow a α hα
  erw [a.homEquiv_unit] at he
  apply (isIso_comp_right_iff _ ((mapHomotopyCategory U).map e.hom)).1
  erw [he]
  exact hi

/-- A right adjoint with fully faithful left adjoint is an equivalence
if and only if it detects equivalences. -/
public theorem isCategoricalEquivalence_iff_of_fullyFaithfulLeftAdjoint
    {L : B ⟶ C} (hL : IsQuasicategoryLeftAdjoint L U) (ff : IsFullyFaithful L) :
    IsCategoricalEquivalence U ↔
      ∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ U) := by
  constructor
  · intro h f
    exact (FunctorEquivalenceTest.isEquivalenceEdge_comp_iff
      ((isGeometricEquivalence_iff U).1 h).1 f).symm
  · intro h
    obtain ⟨a⟩ := hL.nonempty_adjunction
    rw [isCategoricalEquivalence_iff_categoricalEquivalences,
      ← BicartesianDualClassification.categoricalEquivalences_left_iff_right hL,
      ← isCategoricalEquivalence_iff_categoricalEquivalences]
    refine (isGeometricEquivalence_iff L).2 ⟨ff, ⟨fun z ↦ ?_⟩⟩
    induction z using HomotopyCategory.rec with | mk z => ?_
    -- The right triangle makes the image of the counit inverse to the unit.
    have unit := (hL.isFullyFaithful_iff_isIso_unit a).1 ff ((mapHomotopyCategory U).obj (mk z))
    have hc : IsIso ((mapHomotopyCategory U).map (a.counit.app (mk z))) :=
      @isIso_of_hom_comp_eq_id _ _ _ _ _ unit _ (a.right_triangle_components (mk z))
    obtain ⟨e, he⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (a.counit.app (mk z))
    erw [← he, mapHomotopyCategory_map_homMk] at hc
    have heq := (isEquivalenceEdge_comp_iff_map U e).2 hc
    have hi : IsIso (homMk e) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) e
        (Equiv.apply_symm_apply _ _) ((h _).2 heq)
    have : IsIso (a.counit.app (mk z)) := he ▸ hi
    exact ⟨(mapHomotopyCategory U).obj (mk z), ⟨asIso (a.counit.app (mk z))⟩⟩

end HigherAlgebra.Adjunction
