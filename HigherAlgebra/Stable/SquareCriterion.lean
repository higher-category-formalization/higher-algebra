module

public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Pointed.FiberUniqueness

/-!
# A criterion for stability

A pointed quasicategory is stable if every arrow is the top edge of some square, and the right edge
of some square, that is a fiber sequence and a cofiber sequence. This uses that a cofiber sequence
is determined up to homotopy by its top edge, and a fiber sequence by its right edge.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

private theorem areHomotopic_oppositeSquare {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) (hτ : IsFiberSequence τ)
    (h : squareRightEdge σ = squareRightEdge τ) :
    AreHomotopic (oppositeSquare σ) (oppositeSquare τ) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  refine ((isCofiberSequence_oppositeSquare_iff σ).2 hσ).areHomotopic
    ((isCofiberSequence_oppositeSquare_iff τ).2 hτ) ?_
  rw [squareTopEdge_oppositeSquare, squareTopEdge_oppositeSquare, h]

/-- A pointed quasicategory is stable if every arrow is the top edge, and also the right edge, of a
square that is both a fiber sequence and a cofiber sequence. -/
theorem isStable_of_exists_square (hC : IsPointed C)
    (h₁ : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsFiberSequence σ ∧ IsCofiberSequence σ ∧ squareTopEdge σ = f)
    (h₂ : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsFiberSequence σ ∧ IsCofiberSequence σ ∧ squareRightEdge σ = f) : IsStable C := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  refine ⟨hC, fun f => ⟨?_, ?_⟩, fun σ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨σ, h, -, hf⟩ := h₂ f
    exact ⟨σ, h, hf⟩
  · obtain ⟨σ, -, h, hf⟩ := h₁ f
    exact ⟨σ, h, hf⟩
  · obtain ⟨τ, hτ, hτ', hf⟩ := h₂ (squareRightEdge σ)
    rw [← isFiberSequence_oppositeSquare_iff,
      isFiberSequence_iff_of_areHomotopic (areHomotopic_oppositeSquare h hτ hf.symm),
      isFiberSequence_oppositeSquare_iff]
    exact hτ'
  · obtain ⟨τ, hτ, hτ', hf⟩ := h₁ (squareTopEdge σ)
    exact (isFiberSequence_iff_of_areHomotopic (h.areHomotopic hτ' hf.symm)).2 hτ

end HigherAlgebra.Stable
