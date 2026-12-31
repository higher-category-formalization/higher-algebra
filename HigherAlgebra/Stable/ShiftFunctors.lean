module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Quasicategories.FunctorPowers
public import HigherAlgebra.Stable.StableQuasicategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Shift functors of a stable quasicategory

In a stable quasicategory the suspension squares are the same as the loop squares. So the
evaluations of these squares at the vertices 00 and 11 are both trivial Kan fibrations. It follows
that the suspension functor and the loop functor are inverse to one another. The shift functors are
the integer powers of the suspension functor, with the loop functor as inverse. Up to homotopy they
do not depend on the choices of squares, and they add up.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- The shift functors of a functorial choice `σ` of suspension squares and a functorial choice `τ`
of loop squares: powers of the suspension functor for `0 ≤ n` and powers of the loop functor for
`n < 0`. -/
@[expose] noncomputable def shiftFunctor (σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (n : ℤ) : C ⟶ C :=
  functorZPow (suspension σ) (loopFunctor τ) n

namespace IsStable

/-- In a stable quasicategory, suspension squares are the same as loop squares. -/
theorem isSuspensionSquare_iff_isLoopSquare (hC : IsStable C) {X Y : C _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} :
    IsSuspensionSquare X Y q ↔ IsLoopSquare X Y q := by
  have key (h : IsZeroSquare X Y q) :
      IsPullbackSquare ((SSet.functionSpaceVertexEquiv _ C).symm q) ↔
        IsPushoutSquare ((SSet.functionSpaceVertexEquiv _ C).symm q) := by
    have h₀₁ := h.zero_one
    obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
    rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₀₁
    rw [Equiv.symm_apply_apply]
    exact and_congr_right_iff.1 (hC.isFiberSequence_iff_isCofiberSequence σ) h₀₁
  exact ⟨fun h => ⟨h.toIsZeroSquare, (key h.toIsZeroSquare).2 h.isPushoutSquare⟩,
    fun h => ⟨h.toIsZeroSquare, (key h.toIsZeroSquare).1 h.isPullbackSquare⟩⟩

variable [C.Quasicategory]

/-- In a stable quasicategory, evaluation of suspension squares at the vertex 11 is a trivial Kan
fibration. -/
theorem trivialKanFibrations_suspensionSquares_one_one (hC : IsStable C) :
    trivialKanFibrations ((suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 1 1) C) := by
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_extension_isLoopSquare hC.1 hC.hasFiber i
    (f ≫ (suspensionSquares C).ι)
    (fun x => ⟨_, _, hC.isSuspensionSquare_iff_isLoopSquare.1
      (isSuspensionSquare_of_mem (f.app _ x))⟩)
    b ((Category.assoc _ _ _).trans sq.w)
  refine ⟨⟨SSet.Subcomplex.lift c (range_le_suspensionSquares c fun x => ?_), ?_, h₃⟩⟩
  · obtain ⟨X, Y, h⟩ := h₁ x
    exact ⟨X, Y, hC.isSuspensionSquare_iff_isLoopSquare.2 h⟩
  · exact (cancel_mono (suspensionSquares C).ι).1 h₂

/-- Two families of suspension squares are homotopic if they agree at the vertex 00. -/
private theorem areHomotopic_of_zero_zero (hC : IsStable C) {B : SSet.{u}}
    {a b : B ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (ha : ∀ x : B _⦋0⦌, ∃ X S, IsSuspensionSquare X S (a.app _ x))
    (hb : ∀ x : B _⦋0⦌, ∃ X S, IsSuspensionSquare X S (b.app _ x))
    (h : a ≫ evalAtVertex (squareShapeVertex 0 0) C = b ≫ evalAtVertex (squareShapeVertex 0 0) C) :
    AreHomotopic a b :=
  (areHomotopic_of_comp_trivialKanFibration
    (trivialKanFibrations_suspensionSquares hC.1 hC.hasCofiber)
    (f := SSet.Subcomplex.lift a (range_le_suspensionSquares a ha))
    (g := SSet.Subcomplex.lift b (range_le_suspensionSquares b hb)) h).comp_right
      (suspensionSquares C).ι

/-- Two families of suspension squares are homotopic if they agree at the vertex 11. -/
private theorem areHomotopic_of_one_one (hC : IsStable C) {B : SSet.{u}}
    {a b : B ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (ha : ∀ x : B _⦋0⦌, ∃ X S, IsSuspensionSquare X S (a.app _ x))
    (hb : ∀ x : B _⦋0⦌, ∃ X S, IsSuspensionSquare X S (b.app _ x))
    (h : a ≫ evalAtVertex (squareShapeVertex 1 1) C = b ≫ evalAtVertex (squareShapeVertex 1 1) C) :
    AreHomotopic a b :=
  (areHomotopic_of_comp_trivialKanFibration hC.trivialKanFibrations_suspensionSquares_one_one
    (f := SSet.Subcomplex.lift a (range_le_suspensionSquares a ha))
    (g := SSet.Subcomplex.lift b (range_le_suspensionSquares b hb)) h).comp_right
      (suspensionSquares C).ι

variable {σ σ' τ τ' : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- In a stable quasicategory, suspension followed by loops is homotopic to the identity. -/
theorem areHomotopic_suspension_comp_loopFunctor (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) : AreHomotopic (suspension σ ≫ loopFunctor τ) (𝟙 C) := by
  have h := (hC.areHomotopic_of_one_one (a := suspension σ ≫ τ) (b := σ)
    (fun x => ⟨_, _, hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare _)⟩)
    (fun x => ⟨_, _, hσ.isSuspensionSquare x⟩) (by
      rw [Category.assoc, hτ.comp_evalAtVertex_one_one, Category.comp_id, suspension])).comp_right
        (evalAtVertex (squareShapeVertex 0 0) C)
  rwa [hσ.comp_evalAtVertex_zero_zero, Category.assoc] at h

/-- In a stable quasicategory, loops followed by suspension is homotopic to the identity. -/
theorem areHomotopic_loopFunctor_comp_suspension (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) : AreHomotopic (loopFunctor τ ≫ suspension σ) (𝟙 C) := by
  have h := (hC.areHomotopic_of_zero_zero (a := loopFunctor τ ≫ σ) (b := τ)
    (fun x => ⟨_, _, hσ.isSuspensionSquare _⟩)
    (fun x => ⟨_, _, hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare x)⟩) (by
      rw [Category.assoc, hσ.comp_evalAtVertex_zero_zero, Category.comp_id, loopFunctor]
    )).comp_right (evalAtVertex (squareShapeVertex 1 1) C)
  rwa [hτ.comp_evalAtVertex_one_one, Category.assoc] at h

/-- Up to homotopy, the shift functors do not depend on the choices of squares. -/
theorem areHomotopic_shiftFunctor (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (hσ' : IsSuspensionSection σ') (hτ : IsLoopSection τ) (hτ' : IsLoopSection τ') (n : ℤ) :
    AreHomotopic (shiftFunctor σ τ n) (shiftFunctor σ' τ' n) := by
  refine areHomotopic_functorZPow ?_ ?_ n
  · exact (hσ.areHomotopic hC.1 hC.hasCofiber hσ').comp_right _
  · exact (hC.areHomotopic_of_one_one
      (fun x => ⟨_, _, hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare x)⟩)
      (fun x => ⟨_, _, hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ'.isLoopSquare x)⟩)
      (hτ.comp_evalAtVertex_one_one.trans hτ'.comp_evalAtVertex_one_one.symm)).comp_right _

/-- The shift functors add up. -/
theorem areHomotopic_shiftFunctor_add (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) (m n : ℤ) :
    AreHomotopic (shiftFunctor σ τ m ≫ shiftFunctor σ τ n) (shiftFunctor σ τ (m + n)) :=
  areHomotopic_functorZPow_add (hC.areHomotopic_suspension_comp_loopFunctor hσ hτ)
    (hC.areHomotopic_loopFunctor_comp_suspension hσ hτ) m n

/-- The shift functors on the homotopy category add up. -/
theorem nonempty_mapHomotopyCategory_shiftFunctor_iso (hC : IsStable C)
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ) (m n : ℤ) :
    Nonempty (mapHomotopyCategory (shiftFunctor σ τ m) ⋙ mapHomotopyCategory (shiftFunctor σ τ n) ≅
      mapHomotopyCategory (shiftFunctor σ τ (m + n))) :=
  nonempty_mapHomotopyCategory_functorZPow_iso (hC.areHomotopic_suspension_comp_loopFunctor hσ hτ)
    (hC.areHomotopic_loopFunctor_comp_suspension hσ hτ) m n

/-- The shift functors induce equivalences on the homotopy category. -/
theorem isEquivalence_mapHomotopyCategory_shiftFunctor (hC : IsStable C)
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ) (n : ℤ) :
    (mapHomotopyCategory (shiftFunctor σ τ n)).IsEquivalence :=
  isEquivalence_mapHomotopyCategory_functorZPow (hC.areHomotopic_suspension_comp_loopFunctor hσ hτ)
    (hC.areHomotopic_loopFunctor_comp_suspension hσ hτ) n

end IsStable

end HigherAlgebra.Stable
