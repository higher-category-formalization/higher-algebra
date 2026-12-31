module

public import HASpec.AppB.S00.I021

import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherAlgebra HigherAlgebra.Quasicategory
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HABook

private abbrev allEdges (S : SSet.{u}) : Set ((Δ[1] : SSet.{u}) ⟶ S) := Set.univ

private theorem canonicalMarking_iff {S : SSet.{u}} (X : MarkedSSetOver S) :
    HasCocartesianMarking (allEdges S) Set.univ X ↔
      IsCocartesianFibration X.hom.hom ∧
        ∀ e, e ∈ X.left.marked ↔ IsCocartesianEdge X.hom.hom e := by
  constructor
  · intro h
    have := h.1
    have hf := isCocartesianFibration_of_triangles X.hom.hom (fun e ↦ h.2.1 e trivial)
      (fun e σ he w ↦ h.2.2.2 e ((h.2.2.1 e).2
        ⟨trivial, (isCocartesianEdgeOver_id_iff _ _).2 he⟩) σ trivial w)
    refine ⟨hf, fun e ↦ (h.2.2.1 e).trans ?_⟩
    rw [and_iff_right (Set.mem_univ _), isCocartesianEdgeOver_id_iff]
    exact ⟨isCocartesianEdge_of_isLocallyCocartesianEdge hf,
      IsCocartesianEdge.isLocallyCocartesianEdge⟩
  · rintro ⟨hf, hm⟩
    have baseChange {B : SSet.{u}} (b : B ⟶ S) :
        IsCocartesianFibration (pullback.snd X.hom.hom b) :=
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback X.hom.hom b) hf
    refine ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hf).1, fun b _ ↦ baseChange b, fun e ↦ ?_,
      fun e he σ _ w ↦ IsCocartesianEdgeOver.of_isLocallyCocartesianEdge (baseChange σ) w
        ((hm e).1 he).isLocallyCocartesianEdge⟩
    rw [and_iff_right (Set.mem_univ _), isCocartesianEdgeOver_id_iff, hm]
    exact ⟨IsCocartesianEdge.isLocallyCocartesianEdge,
      isCocartesianEdge_of_isLocallyCocartesianEdge hf⟩

private theorem canonicalMarking_iff_opposite_lifts {S : SSet.{u}} (X : MarkedSSetOver S) :
    HasCocartesianMarking (allEdges S) Set.univ X ↔
      markedAnodyne.rlp (oppositeFunctor.map X.hom) := by
  rw [canonicalMarking_iff, ← leftMarkedAnodyne_rlp_iff_oppositeFunctor,
    leftMarkedAnodyne_rlp_iff, isCocartesianFibration_iff_exists_isCocartesianEdge]
  constructor
  · rintro ⟨⟨hi, hl⟩, hm⟩
    refine ⟨hi, fun e ↦ (hm e).trans (and_iff_right (Set.mem_univ _)).symm, ?_⟩
    intro x e _ h
    obtain ⟨a, ha, hw, hc⟩ := hl e x h.symm
    exact ⟨a, (hm a).2 hc, ha, hw⟩
  · rintro ⟨hi, hm, hl⟩
    refine ⟨⟨hi, ?_⟩, fun e ↦ (hm e).trans (and_iff_right (Set.mem_univ _))⟩
    intro e x h
    obtain ⟨a, ha, hs, hw⟩ := hl x e trivial h.symm
    exact ⟨a, hs, hw, ((hm a).1 ha).2⟩

end HABook
