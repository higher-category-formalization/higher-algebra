module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter5.TwoSidedSlices
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.InitialObjects
import all HigherToposTheory.Chapter5.TwoSidedSlices
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Lifting diagrams to two-sided slices

For the transformation in [HA Lemma 7.3.1.13](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1285),
use the edge joining the two copies of the zero object in the source cylinder.
Its two-sided slice projects by a trivial Kan fibration. A section, followed by
the uncurried transformation, gives both lifted functors and their comparison.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (IsInitial IsFinal IsZero
  isFinal_stdSimplexOne_one)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {B C : SSet.{u}}

private theorem trivialOver {p : (Δ[0] : SSet.{u}) ⟶ B} (h : IsFinal B (yonedaEquiv p)) :
    trivialKanFibrations (simplicialOvercategoryProjection p) := by
  have ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 h
  rwa [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply] at ht

private theorem trivialUnder {p : (Δ[0] : SSet.{u}) ⟶ B} (h : IsInitial B (yonedaEquiv p)) :
    trivialKanFibrations (simplicialUndercategoryProjection p) := by
  have ht := (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 h
  rwa [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply] at ht

/-- Factorizations of an edge from an initial to a final object project to their
middle objects by a trivial Kan fibration. -/
theorem trivialKanFibrations_twoSidedSliceProjection
    (e : simplicialJoin Δ[0] Δ[0] ⟶ B)
    (hi : IsInitial B (yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ e)))
    (hf : IsFinal B (yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ e))) :
    trivialKanFibrations (twoSidedSliceProjection e) := by
  have ht := trivialOver hf
  refine trivialKanFibrations.comp_mem _ _ (trivialUnder (p := twoSidedSliceDiagram e) ?_) ht
  apply (isInitial_iff_of_trivialKanFibrations ht _).2
  rwa [← yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv,
    twoSidedSliceDiagram_homEquiv]

/-- A diagram lifts to factorizations of the image of any edge from an initial
to a final object in its source. -/
theorem exists_twoSidedSliceLift (e : simplicialJoin Δ[0] Δ[0] ⟶ B)
    (hi : IsInitial B (yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ e)))
    (hf : IsFinal B (yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ e))) (F : B ⟶ C) :
    ∃ G : B ⟶ twoSidedSlice (e ≫ F), G ≫ twoSidedSliceProjection (e ≫ F) = F := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_twoSidedSliceProjection e hi hf)
  rw [comp_twoSidedSliceProjection] at hs
  let d := twoSidedSliceHomEquiv e B s
  refine ⟨(twoSidedSliceHomEquiv (e ≫ F) B).symm
    ⟨d.val ≫ F, by rw [← Category.assoc, d.property]⟩, ?_⟩
  rw [comp_twoSidedSliceProjection, Equiv.apply_symm_apply]
  change _ ≫ _ ≫ d.val ≫ F = F
  rw [← Category.assoc _ d.val F, ← Category.assoc _ _ F, hs, Category.id_comp]

private theorem initialZero :
    IsInitial (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) := by
  exact isFinal_stdSimplexOne_one.map_iso (stdSimplex.opIso ⦋1⦌).symm

/-- A transformation lifts to a transformation in the two-sided slice over its
component at a zero object. Restricting the projection identity to the two
vertices recovers the original source and target functors. -/
theorem exists_twoSidedSliceLift_transformation {z : B _⦋0⦌} (hz : IsZero B z)
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C) :
    let a := (simplicialJoinStdIso 0 0).hom ≫ α ≫ evalAtVertex z C
    ∃ β : Δ[1] ⟶ (ihom B).obj (twoSidedSlice a),
      β ≫ (ihom B).map (twoSidedSliceProjection a) = α := by
  let i := lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u}))
  have vertex (x : (Δ[1] : SSet.{u}) _⦋0⦌) : i.app (op ⦋0⦌) x = (z, x) := by
    refine Prod.ext ?_ rfl
    change (SSet.const z : Δ[1] ⟶ B).app (op ⦋0⦌) x = z
    exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ B.map f.op z)
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (by rw [op_id, B.map_id]; rfl)
  let e := (simplicialJoinStdIso 0 0).hom ≫ i
  have hi : IsInitial _ (yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ e)) := by
    have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (1 : Fin 2) :=
      (simplicialJoinStdIso_inl 0 0).trans (congrArg stdSimplex.map (by decide))
    rw [show e = _ ≫ i from rfl, ← Category.assoc, h, stdSimplex.δ_one_eq_const,
      SSet.const_comp, yonedaEquiv_const, vertex]
    exact (HigherToposTheory.isInitial_prod_iff z (stdSimplex.obj₀Equiv.symm 0)).2
      ⟨hz.1, initialZero⟩
  have hf : IsFinal _ (yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ e)) := by
    have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) :=
      (simplicialJoinStdIso_inr 0 0).trans (congrArg stdSimplex.map (by decide))
    rw [show e = _ ≫ i from rfl, ← Category.assoc, h, stdSimplex.δ_zero_eq_const,
      SSet.const_comp, yonedaEquiv_const, vertex]
    exact (HigherToposTheory.isFinal_prod_iff z (stdSimplex.obj₀Equiv.symm 1)).2
      ⟨hz.2, isFinal_stdSimplexOne_one⟩
  obtain ⟨G, hG⟩ := exists_twoSidedSliceLift e hi hf (uncurry α)
  dsimp only
  rw [comp_evalAtVertex, ← Category.assoc]
  refine ⟨curry G, ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, hG]

end HigherAlgebra.Quasicategories
