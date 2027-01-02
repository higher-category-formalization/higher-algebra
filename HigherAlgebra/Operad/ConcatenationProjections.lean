module

public import HigherAlgebra.Operad.ConcatenationUniqueness
-- Reuse the private computations of the strict concatenation of finite pointed sets.
import all HigherAlgebra.Operad.StrictConcatenation

/-!
# Projection data of strict concatenation functors

The strict concatenation functors of an ∞-operad have coCartesian projections to their factors.
Projection data of this kind can be restricted along a map of parameters.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Operad.StrictConcatenation (IsConcat actSub finConcatNerve finProjNerve)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.ConcatenationUniqueness

variable {D E X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

/-- Projection data can be restricted along a map of parameters. -/
theorem HasProjectionData.precomp {J : Type} {W : E ⟶ X} {b : E ⟶ FinitePointed.nerve.{u}}
    {a : J → (E ⟶ (actSub p : SSet.{u}))} {β : J → (E ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData p W b a β) (g : D ⟶ E) :
    HasProjectionData p (g ≫ W) (g ≫ b) (fun i ↦ g ≫ a i) (fun i ↦ (g ▷ Δ[1]) ≫ β i) := by
  have slice {Z : SSet.{u}} (k : E ⊗ Δ[1] ⟶ Z) (d : D _⦋0⦌) :
      lift (SSet.const d) (𝟙 Δ[1]) ≫ (g ▷ Δ[1]) ≫ k =
        lift (SSet.const (g.app _ d)) (𝟙 Δ[1]) ≫ k := by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  refine ⟨by rw [Category.assoc, h.1], fun d ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨M, N, f, hM, hf, hβ⟩ := h.2.1 (g.app _ d)
    exact ⟨M, N, f, hM, hf, fun i ↦ (slice _ _).trans (hβ i)⟩
  · obtain ⟨H, h₀, h₁, hH, hc⟩ := h.2.2 i
    refine ⟨(g ▷ Δ[1]) ≫ H, ?_, ?_, by rw [Category.assoc, hH], fun d ↦ ?_⟩
    · rw [ι₀_comp_assoc, h₀]
    · rw [ι₁_comp_assoc, h₁, Category.assoc]
    · rw [slice]
      exact hc _

/-- A strict concatenation functor has coCartesian projections to its factors. -/
theorem hasProjectionData_of_isConcat {n : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) :
    HasProjectionData p (F ≫ (actSub p).ι)
      (Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ≫ finConcatNerve n)
      (fun i ↦ Pi.π _ i)
      (fun i ↦ (Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ▷ Δ[1]) ≫ finProjNerve n i) := by
  refine ⟨by rw [Category.assoc]; exact hF.1, fun d ↦ ?_, hF.2⟩
  exact ⟨_, _, _, StrictConcatenation.finConcatNerve_vertex _,
    StrictConcatenation.orderedBlockDecomposition _, fun i ↦ by
      rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      exact StrictConcatenation.finProjNerve_slice _ i⟩

end HigherAlgebra.Operad.ConcatenationUniqueness
