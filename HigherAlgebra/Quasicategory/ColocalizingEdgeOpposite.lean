module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal

/-!
# Colocalizing edges and the opposite quasicategory

An edge `e : d ⟶ x` is colocalizing for a property `P` if composition with `e` is an equivalence on
the mapping spaces from the objects with `P`. This file gives two other forms of the condition.
The first uses the composition maps of the enriched homotopy category. The second says that the
representable functors of the objects with `P` in the opposite quasicategory invert the reversed
edge. So statements on precomposition apply to colocalizing edges.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

/-- Composition with an edge is an equivalence on the mapping spaces from `z` if and only if the
composition map in the enriched homotopy category is an isomorphism. -/
private theorem isIso_map_postcompose_iff_homotopyHomPostcompose (z : X _⦋0⦌) {d x : X _⦋0⦌}
    (e : Edge d x) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e)) ↔
      IsIso (homotopyHomPostcompose (homotopyEnrichmentVertex X z) (homotopyEnrichmentEdge e)) := by
  -- The two models of the homotopy category of spaces are localizations at the same maps.
  let L₁ := toSimplicialGeometricHomotopyCategory.{u}
  let L₂ := toKanHomotopyCategory.{u}
  let W := simplicialGeometricWeakEquivalences.{u}
  refine (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ W) _).symm.trans ?_
  refine (isIso_iff_of_reflects_iso (L₁.map (rightMappingSpacePostcompose z e))
    (Localization.uniq L₁ L₂ W).functor).trans ?_
  refine (isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso z x).hom).symm.trans ?_
  refine (iff_of_eq (congrArg IsIso (rightMappingSpaceHomotopyIso_postcompose z e))).trans ?_
  exact isIso_comp_left_iff _ _

/-- An edge `e` is colocalizing for `P` if and only if composition with `e` in the enriched homotopy
category is an isomorphism on the mapping spaces from the objects with `P`. -/
theorem isColocalizing_iff_isIso_homotopyHomPostcompose {d x : X _⦋0⦌} {e : Edge d x} :
    IsColocalizing P e ↔ ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
      IsIso (homotopyHomPostcompose (homotopyEnrichmentVertex X z) (homotopyEnrichmentEdge e)) :=
  isColocalizing_iff.trans (forall₂_congr fun z _ ↦
    isIso_map_postcompose_iff_homotopyHomPostcompose z e)

/-- Composition with a colocalizing edge is an isomorphism in the homotopy category of spaces. Here
the edge is given as a map from the interval. -/
theorem IsColocalizing.isIso_homotopyHomPostcompose {d x : X _⦋0⦌} {e : Edge d x}
    (h : IsColocalizing P e) {k : (Δ[1] : SSet.{u}) ⟶ X} (hk : k = SSet.yonedaEquiv.symm e.edge)
    {z : X _⦋0⦌} (hz : P (HomotopyCategory.mk z)) :
    IsIso (homotopyHomPostcompose (homotopyEnrichmentVertex X z)
      (homotopyEnrichmentEdge (Edge.mk' (SSet.yonedaEquiv k)))) := by
  obtain ⟨e, h₀, h₁⟩ := e
  obtain rfl : SSet.yonedaEquiv k = e :=
    (congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _)
  subst h₀ h₁
  exact isColocalizing_iff_isIso_homotopyHomPostcompose.1 h z hz

/-- An edge is colocalizing for `P` if and only if the representable functors of the objects with
`P` in the opposite quasicategory invert the reversed edge. -/
theorem isColocalizing_iff_opEdge_mem_arrowsInvertedBy [X.op.Quasicategory] {d x : X _⦋0⦌}
    {e : Edge d x} :
    IsColocalizing P e ↔
      SSet.yonedaEquiv.symm (opEdge e).edge ∈ arrowsInvertedBy (oppositeObjectProperty P) := by
  have : X.op.op.Quasicategory := quasicategory_op
  rw [isColocalizing_iff]
  refine Iff.trans (forall_congr' fun z ↦ ?_) opObjEquiv.symm.surjective.forall.symm
  rw [oppositeObjectProperty_mk, isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose,
    isIso_map_postcompose_opEdge_iff]

end HigherAlgebra.Quasicategory
