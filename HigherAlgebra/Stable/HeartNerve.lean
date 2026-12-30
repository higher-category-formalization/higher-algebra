module

public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Quasicategories.TruncatedKanComplexes
import HigherAlgebra.Stable.TruncatedObjects
import HigherAlgebra.Stable.TruncationPair

/-!
# The heart of a t-structure is an ordinary category

Let `P` and `Q` be the two halves `C≥0` and `C≤0` of a t-structure on a stable quasicategory `C`.
For `x` in `P` and `y` in `Q` there is only one map from `x[n]` to `y` in the homotopy category if
`n > 0`. So the mapping space from `x` to `y` is `0`-truncated. It follows that the heart is
equivalent to the nerve of its homotopy category.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (cylinderMappingFiber)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `s n` be the shifts of an object `s 0` in `C≥0`, and let `y` be in `C≤0`. For `n > 0` there
is at most one map from `s n` to `y` in the homotopy category. -/
theorem IsTStructure.subsingleton_hom_of_pos (hC : IsStable C) (h : IsTStructure P Q)
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) {y : C _⦋0⦌} (hx : P (mk (s 0))) (hy : Q (mk y))
    {n : ℤ} (hn : 0 < n) : Subsingleton (mk (s n) ⟶ mk y) := by
  have hp := h.isTruncationPair_add_one hC 0
  rw [shift_zero hC h.2.1, zero_add] at hp
  refine hp.subsingleton_hom ?_ hy
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by lia⟩
  clear hn
  induction m with
  | zero => simpa using ((hs 0).shift_one_iff hC h.1).2 hx
  | succ m ih => exact hp.left_of_isSuspension (hs _) (by push_cast; exact ih)

/-- The mapping spaces from objects of `C≥0` to objects of `C≤0` are `0`-truncated. -/
theorem IsTStructure.isHomotopyTruncated_zero (hC : IsStable C) (h : IsTStructure P Q)
    {x y : C _⦋0⦌} (hx : P (mk x)) (hy : Q (mk y)) :
    IsHomotopyTruncated 0 (cylinderMappingFiber x y) :=
  (h.shift_right_iff_isHomotopyTruncated hC (by norm_num)).1
    (by rwa [shift_zero hC h.2.1]) x hx

/-- The heart of a t-structure is equivalent to the nerve of its homotopy category. The equivalence
is the unit of the adjunction between the homotopy category and the nerve. -/
theorem IsTStructure.categoricalEquivalences_nerveAdjunction_unit (hC : IsStable C)
    (h : IsTStructure P Q) : SSet.categoricalEquivalences
      (nerveAdjunction.unit.app (fullSubcategory C (P ⊓ Q) : SSet.{u})) := by
  have := fullSubcategory_quasicategory (P ⊓ Q)
  refine Quasicategories.categoricalEquivalences_nerveAdjunction_unit fun x y =>
    (isHomotopyTruncated_fullSubcategory_iff x y 0).2 ?_
  exact h.isHomotopyTruncated_zero hC ((mem_fullSubcategory_obj_zero _ _).1 x.2).1
    ((mem_fullSubcategory_obj_zero _ _).1 y.2).2

end HigherAlgebra.Stable
