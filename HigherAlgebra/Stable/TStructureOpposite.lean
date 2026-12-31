module

public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.TruncationPair

/-!
# t-structures on the opposite of a stable quasicategory

A class `R` of objects of a quasicategory `C` is also a class of objects of the opposite
quasicategory. If `C` is stable, then the shift `R[n]`, formed in the opposite of `C`, is the shift
`R[-n]`, formed in `C` (`shift_oppositeObjectProperty`). So the two halves of a t-structure change
places: if `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`, then `Q` and `P` are
the classes `≥0` and `≤0` of a t-structure on the opposite of `C` (`IsTStructure.op`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- A class of objects is closed under isomorphism exactly when it is closed under isomorphism as a
class of objects of the opposite quasicategory. -/
theorem isClosedUnderIsomorphisms_oppositeObjectProperty_iff
    {R : ObjectProperty C.HomotopyCategory} :
    (oppositeObjectProperty R).IsClosedUnderIsomorphisms ↔ R.IsClosedUnderIsomorphisms := by
  constructor <;> refine fun h ↦ ⟨fun {X Y} i hX ↦ ?_⟩ <;>
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_ <;>
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  · obtain ⟨j⟩ := nonempty_iso_op_iff.2 ⟨i⟩
    exact (oppositeObjectProperty_mk R y).1 (h.of_iso j ((oppositeObjectProperty_mk R x).2 hX))
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hX ⊢
    obtain ⟨j⟩ := nonempty_iso_op_iff.1 ⟨i⟩
    exact h.of_iso j hX

/-- Inclusions between classes of objects can be tested in the opposite quasicategory. -/
theorem oppositeObjectProperty_le_iff {R S : ObjectProperty C.HomotopyCategory} :
    oppositeObjectProperty R ≤ oppositeObjectProperty S ↔ R ≤ S := by
  constructor <;> intro h X hX <;>
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  · exact (oppositeObjectProperty_mk S x).1 (h _ ((oppositeObjectProperty_mk R x).2 hX))
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    rw [oppositeObjectProperty_mk] at hX ⊢
    exact h _ hX

variable [C.Quasicategory]

/-- A suspension family in a stable quasicategory gives one in the opposite quasicategory, in which
the terms appear in the reversed order. -/
theorem IsSuspensionFamily.op (hC : IsStable C) {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) :
    IsSuspensionFamily (C := C.op) fun k ↦ SSet.opObjEquiv.symm (s (-k)) := by
  intro k
  have := hs (-(k + 1))
  rw [show -(k + 1) + 1 = -k by lia] at this
  exact (isSuspension_op_iff hC).2 this

/-- The shift by `n` in the opposite of a stable quasicategory is the shift by `-n`. -/
theorem shift_oppositeObjectProperty (hC : IsStable C) {R : ObjectProperty C.HomotopyCategory}
    (hR : R.IsClosedUnderIsomorphisms) (n : ℤ) :
    shift (oppositeObjectProperty R) n = oppositeObjectProperty (shift R (-n)) := by
  have : C.op.Quasicategory := quasicategory_op
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + -n)
  rw [oppositeObjectProperty_mk, hs.shift_iff hC hR 0 (-n)]
  have := (hs.op hC).shift_iff (isStable_op_iff.2 hC)
    (isClosedUnderIsomorphisms_oppositeObjectProperty_iff.2 hR) 0 n
  simp only [zero_add, neg_zero, oppositeObjectProperty_mk] at this ⊢
  exact this

/-- The two halves of a t-structure change places in the opposite quasicategory. -/
theorem IsTStructure.op (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) :
    IsTStructure (oppositeObjectProperty Q) (oppositeObjectProperty P) := by
  have e : shift (oppositeObjectProperty P) (-1) = oppositeObjectProperty (shift P 1) :=
    shift_oppositeObjectProperty hC h.1 (-1)
  have hp := (h.isTruncationPair_add_one hC 0).opposite hC
  rw [shift_zero hC h.2.1, zero_add] at hp
  rw [IsTStructure, e, shift_oppositeObjectProperty hC h.2.1 1, oppositeObjectProperty_le_iff,
    oppositeObjectProperty_le_iff]
  refine ⟨hp.isClosedUnderIsomorphisms_left,
    isClosedUnderIsomorphisms_oppositeObjectProperty_iff.2 h.1, fun X Y hX hY ↦ ?_,
    h.2.2.2.1.symm, fun x ↦ ?_⟩
  · induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact hp.subsingleton_hom hX hY
  · obtain ⟨a, b, f, g, ⟨σ, z, p, q, hσ, hs⟩, ha, hb⟩ := hp.exists_hasFiberSequence x
    obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
    exact ⟨σ, hσ, rfl, ha, hb⟩

end HigherAlgebra.Stable
