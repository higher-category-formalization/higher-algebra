module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreKan

/-!
# Marked edges over equivalences

A coCartesian marking restricts over the equivalence core of the base
to a coCartesian fibration whenever the pattern contains the required
edges and triangles. The core is Kan, so a marked edge above an
equivalence is invertible. This also applies when the pattern marks
additional edges, as in Higher Algebra B.2.7.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory (IsCocartesianEdgeOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.HasCocartesianMarking

variable {S : SSet.{u}} [S.Quasicategory] {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {X : MarkedSSetOver S}

/-- Over an equivalence in the base, a marked edge is exactly an equivalence.
The marking of the base may contain other edges. -/
theorem mem_iff_isEquivalenceEdge_of_image (h : HasCocartesianMarking MS T X)
    (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
    (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
    (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj) (he : IsEquivalenceEdge (e ≫ X.hom.hom)) :
    e ∈ X.left.marked ↔ IsEquivalenceEdge e := by
  let p := X.hom.hom
  have : InnerFibration p := h.1
  have : X.left.obj.Quasicategory := quasicategory_of_innerFibration p
  rw [h.marked_eq, Set.mem_ofPred_eq, and_iff_right (hM _ he)]
  constructor
  · intro hl
    -- Every triangle in the core has its first edge over an equivalence.
    let b := (equivalenceCore S).ι
    have hb (k : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore S : SSet.{u})) :
        IsEquivalenceEdge (k ≫ b) := by
      apply (isEquivalenceEdge_iff_nonempty_invStruct _).2
      rw [SSet.yonedaEquiv_comp]
      exact edge_mem_equivalenceCore_iff.1 (SSet.yonedaEquiv k).property
    have hq := h.isCocartesianFibration_pullback_snd b (fun k ↦ hM _ (hb k))
      (fun σ ↦ hT _ (by rw [← Category.assoc]; exact hb _))
    have hmem : SSet.yonedaEquiv (e ≫ p) ∈ (equivalenceCore S).obj (op ⦋1⦌) :=
      edge_mem_equivalenceCore_iff.2 ((isEquivalenceEdge_iff_nonempty_invStruct _).1 he)
    let k : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore S : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨_, hmem⟩
    have w : e ≫ p = k ≫ b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp k]
      unfold k
      rw [Equiv.apply_symm_apply]
      rfl
    obtain ⟨w', hc⟩ := IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hq w hl
    have := LeanFormalizations.Quasicategories.kanComplex_equivalenceCore S
    have : InnerFibration (pullback.snd p b) := inferInstance
    have : (pullback p b).Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
    have hi := (isCocartesianEdge_iff_invStruct_of_kanBase (pullback.snd p b)
      (pullback.lift e k w')).1 hc
    have hinv := (isEquivalenceEdge_iff_nonempty_invStruct _).2 hi
    have hmap : IsEquivalenceEdge (pullback.lift e k w' ≫ pullback.fst p b) :=
      (equivalenceMarkingMap (pullback.fst p b)).map_mem hinv
    rwa [pullback.lift_fst] at hmap
  · intro hi
    exact IsCocartesianEdge.isLocallyCocartesianEdge
      ((isCocartesianEdge_iff_shared p e).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p e
          ((isEquivalenceEdge_iff_nonempty_invStruct _).1 hi)))

/-- If the base marks exactly the equivalences, so does the total space.
The cone conditions of the pattern play no role. -/
theorem mem_iff_isEquivalenceEdge (h : HasCocartesianMarking MS T X)
    (hM : ∀ e, e ∈ MS ↔ IsEquivalenceEdge e)
    (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
    (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj) : e ∈ X.left.marked ↔ IsEquivalenceEdge e := by
  have := h.1
  have : X.left.obj.Quasicategory := quasicategory_of_innerFibration X.hom.hom
  by_cases he : IsEquivalenceEdge (e ≫ X.hom.hom)
  · exact h.mem_iff_isEquivalenceEdge_of_image (fun k ↦ (hM k).2) hT e he
  · exact iff_of_false (fun hm ↦ he ((hM _).1 ((h.2.2.1 e).1 hm).1))
      (fun hi ↦ he ((equivalenceMarkingMap X.hom.hom).map_mem hi))

end HigherAlgebra.HasCocartesianMarking
