module

public import HigherAlgebra.Pointed.FiberSequences
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import HigherAlgebra.Limits.PullbackCancellation

/-!
# Extension closure and distinguished triangles

Suppose the pairs of consecutive morphisms in distinguished triangles are
exactly those represented by fiber sequences. Then the two tests for extension
closure agree on the nose, even for a class of objects that is not replete.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- Read the path 00 → 10 → 11 in the coordinates of the fiber sequence. -/
private theorem sides (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ (a : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
          (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (b : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
          (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))),
      SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
      SSet.yonedaEquiv (squareRightEdge σ) = b.edge := by
  obtain ⟨a, _, b, _, h⟩ := HigherAlgebra.Limits.exists_isSquareWithSides σ
  exact ⟨a, b, SSet.yonedaEquiv.eq_symm_apply.mp h.left.symm,
    SSet.yonedaEquiv.eq_symm_apply.mp h.bottom.symm⟩

variable [Preadditive C.HomotopyCategory]
  [CategoryTheory.Limits.HasZeroObject C.HomotopyCategory] [HasShift C.HomotopyCategory ℤ]
  [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive] [Pretriangulated C.HomotopyCategory]

/-- A property of objects is closed under extensions along fiber sequences
exactly when it holds at the middle object of each distinguished triangle
whose outer objects have the property. -/
theorem closedUnderExtensions_iff_distinguished (P : ObjectProperty C.HomotopyCategory)
    (compat : ∀ (x y z : C _⦋0⦌) (f : mk x ⟶ mk y) (g : mk y ⟶ mk z),
      (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
        ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Edge x y) (b : Edge y z),
          Pointed.IsFiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
            SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧ homMk a = f ∧ homMk b = g) :
    (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, Pointed.IsFiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))) ↔
    ∀ T ∈ distTriang C.HomotopyCategory, P T.obj₁ → P T.obj₃ → P T.obj₂ := by
  constructor
  · intro h T hT hx hz
    obtain ⟨σ, a, b, hσ, ha, hb, _, _⟩ :=
      (compat (objEquiv T.obj₁) (objEquiv T.obj₂) (objEquiv T.obj₃) T.mor₁ T.mor₂).mp
        ⟨T.mor₃, hT⟩
    obtain ⟨a', b', ha', hb'⟩ := sides σ
    -- Equality of the edges identifies the actual vertices, including the middle one.
    have hx' := a'.src_eq.symm.trans ((congrArg _ (ha'.symm.trans ha)).trans a.src_eq)
    have hy' := a'.tgt_eq.symm.trans ((congrArg _ (ha'.symm.trans ha)).trans a.tgt_eq)
    have hz' := b'.tgt_eq.symm.trans ((congrArg _ (hb'.symm.trans hb)).trans b.tgt_eq)
    have test := h σ hσ
    rw [hx', hy', hz'] at test
    exact test hx hz
  · intro h σ hσ hx hz
    obtain ⟨a, b, ha, hb⟩ := sides σ
    obtain ⟨k, hk⟩ := (compat _ _ _ (homMk a) (homMk b)).mpr
      ⟨σ, a, b, hσ, ha, hb, rfl, rfl⟩
    exact h (Triangle.mk (homMk a) (homMk b) k) hk hx hz

end HigherAlgebra.Stable
