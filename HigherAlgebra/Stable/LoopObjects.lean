module

public import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.FiberPasting
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Stable.SuspensionObjects
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Loop objects and stable full subcategories

A loop object of `c` is the first object of a fiber sequence `w ⟶ 0 ⟶ c`. We prove that loop
objects are unique up to isomorphism in the homotopy category.

Let `P` be a property of the objects of a stable quasicategory. Suppose that it holds for a zero
object, for one cofiber of each edge between objects with the property, and for one loop object of
each object with the property. Then the full subcategory on `P` is stable. Here `P` need not be
closed under isomorphisms. The fiber of an edge is a loop object of its cofiber, so it is isomorphic
to an object with the property, and the fiber sequence can be moved along this isomorphism.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

/-- Two loop objects of the same object are isomorphic in the homotopy category. -/
theorem IsFiberSequence.nonempty_loops_iso (hσ : IsFiberSequence σ) (hτ : IsFiberSequence τ)
    (hσ' : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (hτ' : IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :
    Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
      SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  obtain ⟨xa, xb, ac, bc, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨ya, yb, ac', bc', ht⟩ := exists_isSquareWithSides τ
  obtain ⟨i⟩ := nonempty_iso_of_isZero hσ' hτ'
  exact Stable.nonempty_iso_of_isFiberSequence hσ hτ hs ht i (eqToIso (congrArg _ h))
    (Stable.hom_ext_of_isZero_left hσ' _ _)

private noncomputable abbrev rightEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

private instance : Mono rightEdge.{u} :=
  (SplitMono.mk (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.lift_snd _ _)).mono

/-- The first object of a fiber sequence can be replaced by any isomorphic object. The new fiber
sequence has the same right edge. -/
theorem IsFiberSequence.exists_replace_fiber (hσ : IsFiberSequence σ) {w : C _⦋0⦌}
    (h : Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
      SSet.HomotopyCategory.mk w)) :
    ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence ρ ∧
      squareRightEdge ρ = squareRightEdge σ ∧ ρ.app (op ⦋0⦌) (squareShapeVertex 0 0) = w := by
  obtain ⟨ρ, h₁, h₂, h₃⟩ := exists_areHomotopic_replace_vertex rightEdge
    (v := squareShapeVertex 0 0) (fun x h => by
      have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.1 0) h
      exact (show (1 : Fin 2) ≠ 0 by decide) h') σ h
  exact ⟨ρ, (isFiberSequence_iff_of_areHomotopic h₃).1 hσ, h₂, h₁⟩

end HigherAlgebra.Pointed

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

/-- A full subcategory of a stable quasicategory is stable if it contains a zero object, one cofiber
of each of its edges, and one loop object of each of its objects. -/
theorem IsStable.fullSubcategory_of_loops (hC : IsStable C)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z))
    (hc : ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ HigherToposTheory.fullSubcategory C P →
      ∃ σ, IsCofiberSequence σ ∧ squareTopEdge σ = f ∧
        P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))))
    (hl : ∀ c : C _⦋0⦌, P (SSet.HomotopyCategory.mk c) →
      ∃ σ, IsFiberSequence σ ∧ IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = c ∧
        P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))) :
    IsStable (HigherToposTheory.fullSubcategory C P : SSet.{u}) := by
  refine hC.fullSubcategory hz (fun f hf => ?_) hc
  obtain ⟨σ, hσ, e⟩ := hC.hasFiber f
  obtain ⟨τ, hτ, e', hP⟩ := hc f hf
  obtain ⟨ρ, hρ, h₀, h₁, h₂⟩ :=
    hσ.exists_paste ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ) (e'.trans e.symm)
  obtain ⟨ω, hω, k₁, k₂, hP'⟩ := hl _ hP
  obtain ⟨σ', hσ', e'', h⟩ := hσ.exists_replace_fiber
    (h₀ ▸ hρ.nonempty_loops_iso hω (h₁ ▸ hσ.1) k₁ (h₂.trans k₂.symm))
  exact ⟨σ', hσ', e''.trans e, h ▸ hP'⟩

end HigherAlgebra.Stable
