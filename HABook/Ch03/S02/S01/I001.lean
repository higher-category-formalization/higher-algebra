module

public import HASpec.Ch03.S02.S01.I001
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge edgeTarget nerveEdge)
open scoped Simplicial

universe u

namespace HABook

/-- The identity inert test at the actual target is the right degeneracy of the given edge. -/
private theorem unary_degenerate_inert_test {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = f ∧ stdSimplex.δ 1 ≫ σ = f ∧
      (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), (stdSimplex.δ 0 ≫ σ) ≫ s = nerveEdge g ∧
        ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), g.toFun x = some i) ∧
      IsCocartesianEdge s (stdSimplex.δ 0 ≫ σ) ∧
      s.app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 0 ≫ σ)) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) := by
  let σ := stdSimplex.σ (1 : Fin 2) ≫ f
  have hface : stdSimplex.δ 0 ≫ σ = SSet.const (edgeTarget f) := by
    rw [show stdSimplex.δ 0 ≫ σ = (stdSimplex.δ 0 ≫ stdSimplex.σ 1) ≫ f by
        rw [Category.assoc],
      show stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp]
  have hconst : SSet.const (X := Δ[1]) (edgeTarget f) ≫ s =
      nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) := by
    rw [SSet.const_comp, hf]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm).symm
  have : InnerFibration s :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 inferInstance
  refine ⟨σ, ?_, ?_, ⟨_, _, 𝟙 (FinitePointed.obj 1), hface ▸ hconst, ?_⟩, ?_, ?_⟩
  · change (stdSimplex.δ 2 ≫ stdSimplex.σ 1) ≫ f = f
    rw [show stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) by decide, Category.id_comp]
  · change (stdSimplex.δ 1 ≫ stdSimplex.σ 1) ≫ f = f
    rw [show stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) by decide, Category.id_comp]
  · intro i
    exact ⟨some i, rfl, fun _ hx ↦ hx⟩
  · rw [hface, HigherToposTheory.isCocartesianEdge_iff_shared]
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const s _
  · rw [hface]
    have ht : edgeTarget (SSet.const (X := Δ[1]) (edgeTarget f)) = edgeTarget f := by
      simp [edgeTarget, SSet.const_app, SimplexCategory.const_eq_id]
    rwa [ht]

end HABook
