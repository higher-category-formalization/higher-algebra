module

public import HigherAlgebra.Stable.SuspensionObjects
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Triangulated.TStructureOfPair

/-!
# t-structures on a stable quasicategory

`IsTStructure P Q` states the conditions for two classes `P` and `Q` of objects of a stable
quasicategory `C` to be the two halves of a t-structure, in terms of suspensions and fiber
sequences in `C`. They are compared with the t-structures on the homotopy category, for any
triangulated structure on it in which the shift is given by suspensions and in which two maps are
the first two maps of a distinguished triangle exactly when a fiber sequence represents them.

The comparison has two steps. The shift `P[n]` defined by suspension families is the essential
image of `P` under the `n`-th shift functor. After this translation the conditions are those of
`HigherAlgebra.Triangulated.exists_tStructure_iff`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Triangulated
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- The classes `P` and `Q` are the two halves `C≥0` and `C≤0` of a t-structure on `C`. They are
closed under isomorphism, there is only one map in the homotopy category from an object of `P` to
an object of `Q[-1]`, the class `P[1]` is contained in `P` and `Q[-1]` in `Q`, and every object is
the middle term of a fiber sequence with first term in `P` and last term in `Q[-1]`. -/
@[expose] def IsTStructure (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
  P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x ∧
        P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) ∧
          shift Q (-1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))

section Shift

variable [HasShift C.HomotopyCategory ℤ]

/-- If suspensions represent the shift by one, then a suspension family represents all shifts of
its terms. -/
theorem IsSuspensionFamily.nonempty_iso_shift
    (hS : ∀ x y : C _⦋0⦌, IsSuspension x y → Nonempty (mk y ≅ (mk x)⟦(1 : ℤ)⟧))
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) (m n : ℤ) :
    Nonempty (mk (s (m + n)) ≅ (mk (s m))⟦n⟧) := by
  induction n using Int.induction_on with
  | zero => exact ⟨eqToIso (by rw [add_zero]; rfl) ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩
  | succ i ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := hS _ _ (hs (m + i))
    exact ⟨eqToIso (by rw [add_assoc]) ≪≫ b ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso a ≪≫
      ((shiftFunctorAdd _ (i : ℤ) (1 : ℤ)).app _).symm⟩
  | pred i ih =>
    obtain ⟨a⟩ := ih
    have h := hs (m + (-(i : ℤ) - 1))
    rw [show m + (-(i : ℤ) - 1) + 1 = m + -(i : ℤ) by lia] at h
    obtain ⟨b⟩ := hS _ _ h
    exact ⟨(shiftFunctor C.HomotopyCategory (1 : ℤ)).preimageIso (b.symm ≪≫ a ≪≫
      (shiftFunctorAdd' _ (-(i : ℤ) - 1) (1 : ℤ) (-(i : ℤ)) (by lia)).app _)⟩

/-- If suspensions represent the shift by one, then the class `P[n]` is the essential image of `P`
under the `n`-th shift functor of the homotopy category. -/
theorem shift_eq_map [C.Quasicategory] (hC : IsStable C)
    (hS : ∀ x y : C _⦋0⦌, IsSuspension x y → Nonempty (mk y ≅ (mk x)⟦(1 : ℤ)⟧))
    {P : ObjectProperty C.HomotopyCategory} (hP : P.IsClosedUnderIsomorphisms) (n : ℤ) :
    shift P n = P.map (shiftFunctor C.HomotopyCategory n) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + n)
  rw [hs.shift_iff hC hP]
  obtain ⟨i⟩ := hs.nonempty_iso_shift hS 0 n
  constructor
  · intro h
    exact ⟨_, h, ⟨i.symm⟩⟩
  · rintro ⟨Z, hZ, ⟨j⟩⟩
    exact hP.of_iso ((shiftFunctor C.HomotopyCategory n).preimageIso (j ≪≫ i)) hZ

end Shift

variable [C.Quasicategory] [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory]

/-- Let the homotopy category of a stable quasicategory `C` have a triangulated structure in which
suspensions represent the shift and fiber sequences represent the distinguished triangles. Then `P`
and `Q` are the two halves of a t-structure on `C` exactly when they are the two halves of a
t-structure on the homotopy category. Mathlib uses cohomological indexing, so `P` is `le 0` and `Q`
is `ge 0`. -/
theorem isTStructure_iff_exists_tStructure (hC : IsStable C)
    (hS : ∀ x y : C _⦋0⦌, IsSuspension x y → Nonempty (mk y ≅ (mk x)⟦(1 : ℤ)⟧))
    (hT : ∀ (x y z : C _⦋0⦌) (f : mk x ⟶ mk y) (g : mk y ⟶ mk z),
      (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
        ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Edge x y) (b : Edge y z),
          IsFiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = a.edge ∧
            SSet.yonedaEquiv (squareRightEdge σ) = b.edge ∧ homMk a = f ∧ homMk b = g)
    (P Q : ObjectProperty C.HomotopyCategory) :
    IsTStructure P Q ↔
      ∃ t : Triangulated.TStructure C.HomotopyCategory, t.le 0 = P ∧ t.ge 0 = Q := by
  rw [exists_tStructure_iff]
  refine and_congr_right fun hP ↦ and_congr_right fun hQ ↦ ?_
  rw [← shift_eq_map hC hS hP 1, ← shift_eq_map hC hS hQ (-1)]
  refine and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · rw [shift_eq_map hC hS hQ (-1)]
    constructor
    · intro h X Y hX hY f
      have := h X (Y⟦(-1 : ℤ)⟧) hX ⟨Y, hY, ⟨Iso.refl _⟩⟩
      exact Subsingleton.elim _ _
    · rintro h X Y hX ⟨Z, hZ, ⟨i⟩⟩
      refine ⟨fun f g ↦ (cancel_mono i.inv).1 ?_⟩
      rw [h X Z hX hZ (f ≫ i.inv), h X Z hX hZ (g ≫ i.inv)]
  · constructor
    · intro h X
      induction X using SSet.HomotopyCategory.rec with | mk x => ?_
      obtain ⟨σ, hσ, rfl, h₁, h₂⟩ := h x
      obtain ⟨a, _, b, _, hs⟩ := exists_isSquareWithSides σ
      obtain ⟨k, hk⟩ := (hT _ _ _ _ _).2 ⟨σ, a, b, hσ,
        ((Equiv.symm_apply_eq _).1 hs.left).symm, ((Equiv.symm_apply_eq _).1 hs.bottom).symm,
        rfl, rfl⟩
      exact ⟨_, _, _, _, k, h₁, h₂, hk⟩
    · intro h x
      obtain ⟨X, Y, f, g, k, h₁, h₂, hk⟩ := h (mk x)
      induction X using SSet.HomotopyCategory.rec with | mk y => ?_
      induction Y using SSet.HomotopyCategory.rec with | mk z => ?_
      obtain ⟨σ, a, b, hσ, ha, hb, -, -⟩ := (hT _ _ _ _ _).1 ⟨k, hk⟩
      obtain ⟨a', _, b', _, hs⟩ := exists_isSquareWithSides σ
      have ha' : a'.edge = a.edge := ((Equiv.symm_apply_eq _).1 hs.left).trans ha
      have hb' : b'.edge = b.edge := ((Equiv.symm_apply_eq _).1 hs.bottom).trans hb
      refine ⟨σ, hσ, ?_, ?_, ?_⟩
      · rw [← a'.tgt_eq, ha', a.tgt_eq]
      · rwa [← a'.src_eq, ha', a.src_eq]
      · rwa [← b'.tgt_eq, hb', b.tgt_eq]

end HigherAlgebra.Stable
