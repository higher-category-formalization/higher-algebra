module

public import HigherAlgebra.Stable.RightCompletion
import HigherAlgebra.Limits.OppositeProducts
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.CompleteTStructure
import HigherAlgebra.Stable.TStructureOpposite

/-!
# Right complete t-structures

Let `C` be a stable quasicategory with a t-structure, and suppose that `C` has countable coproducts
and that `C≤0` is closed under them. We prove that `C` is right complete if and only if every object
that lies in `C≤n` for all `n` is zero. This is the criterion for left completeness, applied to the
opposite of `C`.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- **Criterion for right completeness.** Let `C` be a stable quasicategory with a t-structure such
that `C` has countable coproducts and `C≤0` is closed under them. Then `C` is right complete if and
only if every object that lies in `C≤n` for all `n` is zero. -/
theorem IsTStructure.isRightComplete_iff (hC : IsStable C) (h : IsTStructure P Q)
    (hp : ∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
      ∃ p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C,
        IsColimitDiagram p ∧ simplicialJoinInl _ _ ≫ p = q)
    (hQ : ∀ (J : Type u) [Countable J]
      (p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C),
      IsColimitDiagram p → SSet.Subcomplex.range (simplicialJoinInl _ _ ≫ p) ≤ fullSubcategory C Q →
        SSet.Subcomplex.range p ≤ fullSubcategory C Q) :
    IsRightComplete P ↔ ∀ x : C _⦋0⦌, (∀ n, shift Q n (mk x)) → IsZero C x := by
  have : C.op.Quasicategory := quasicategory_op
  rw [isRightComplete_iff_isLeftComplete_op hC h.1,
    (h.op hC).isLeftComplete_iff (isStable_op_iff.2 hC)
      (fun J _ ↦ Limits.exists_isLimitDiagram_const_op (hp J))
      fun J _ p ↦ Limits.range_le_fullSubcategory_of_isLimitDiagram_const_op (hQ J),
    SSet.opObjEquiv.symm.surjective.forall]
  refine forall_congr' fun x ↦ imp_congr ?_ (Pointed.isZero_op_iff x)
  simp only [shift_oppositeObjectProperty hC h.2.1, oppositeObjectProperty_mk]
  exact ⟨fun h n ↦ neg_neg n ▸ h (-n), fun h n ↦ h (-n)⟩

end HigherAlgebra.Stable
