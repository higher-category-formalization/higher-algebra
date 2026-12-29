module

public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# Pairs of classes of objects that truncate a stable quasicategory

Let `A` and `B` be two classes of objects of a stable quasicategory `C`. They form a truncation pair
if `A` is closed under suspensions and `B` under loop objects, if there is only one map in the
homotopy category from an object of `A` to an object of `B`, and if every object `x` is the middle
term of a fiber sequence `a ⟶ x ⟶ b` with `a` in `A` and `b` in `B`. The objects of a t-structure in
degrees `≥ n` and those in degrees `≤ n - 1` are an example.

The class `B` consists of the objects `x` with only one map `a ⟶ x` for each `a` in `A`
(`IsTruncationPair.right_iff`). For the proof let `a ⟶ x ⟶ b` be the fiber sequence of `x`. The
sequence starts one step earlier with a loop object of `b`. So there is only one map `a ⟶ a`, and
`a` is a zero object. It follows that `B` is closed under extensions and under finite limits. Then
the mapping spaces from `A` to `B` are contractible
(`IsTruncationPair.isWeaklyContractible_leftMappingSpace`). The statements about `A` follow by
passing to the opposite quasicategory.

The shifts of a truncation pair are truncation pairs. So a t-structure gives a truncation pair for
each integer (`IsTStructure.isTruncationPair`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  leftMappingSpace)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- Two classes `A` and `B` of objects form a truncation pair if they are closed under isomorphism,
`A` is closed under suspensions and `B` under loop objects, there is at most one map in the homotopy
category from an object of `A` to an object of `B`, and every object is the middle term of a fiber
sequence that starts in `A` and ends in `B`. -/
structure IsTruncationPair (A B : ObjectProperty C.HomotopyCategory) : Prop where
  intro ::
  /-- The first class is closed under isomorphism. -/
  isClosedUnderIsomorphisms_left : A.IsClosedUnderIsomorphisms
  /-- The second class is closed under isomorphism. -/
  isClosedUnderIsomorphisms_right : B.IsClosedUnderIsomorphisms
  /-- The first class contains the suspensions of its objects. -/
  left_of_isSuspension {x y : C _⦋0⦌} : IsSuspension x y → A (mk x) → A (mk y)
  /-- The second class contains the loop objects of its objects. -/
  right_of_isSuspension {x y : C _⦋0⦌} : IsSuspension x y → B (mk y) → B (mk x)
  /-- There is at most one map from the first class to the second class. -/
  subsingleton_hom {x y : C _⦋0⦌} : A (mk x) → B (mk y) → Subsingleton (mk x ⟶ mk y)
  /-- Every object is the middle term of a fiber sequence from the first to the second class. -/
  exists_hasFiberSequence (x : C _⦋0⦌) : ∃ (a b : C _⦋0⦌) (f : Edge a x) (g : Edge x b),
    HasFiberSequence f g ∧ A (mk a) ∧ B (mk b)

variable {A B : ObjectProperty C.HomotopyCategory}

private theorem isClosedUnderIsomorphisms_oppositeObjectProperty
    (hA : A.IsClosedUnderIsomorphisms) : (oppositeObjectProperty A).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := by
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hX ⊢
    obtain ⟨j⟩ := nonempty_iso_op_iff.1 ⟨i⟩
    exact hA.of_iso j hX

variable [C.Quasicategory]

namespace IsTruncationPair

variable {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- A truncation pair gives a truncation pair on the opposite quasicategory, with the two classes
interchanged. -/
theorem opposite (hC : IsStable C) (h : IsTruncationPair A B) :
    IsTruncationPair (C := C.op) (oppositeObjectProperty B) (oppositeObjectProperty A) where
  isClosedUnderIsomorphisms_left :=
    isClosedUnderIsomorphisms_oppositeObjectProperty h.isClosedUnderIsomorphisms_right
  isClosedUnderIsomorphisms_right :=
    isClosedUnderIsomorphisms_oppositeObjectProperty h.isClosedUnderIsomorphisms_left
  left_of_isSuspension {x y} hs := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    simp only [oppositeObjectProperty_mk]
    exact h.right_of_isSuspension ((isSuspension_op_iff hC).1 hs)
  right_of_isSuspension {x y} hs := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    simp only [oppositeObjectProperty_mk]
    exact h.left_of_isSuspension ((isSuspension_op_iff hC).1 hs)
  subsingleton_hom {x y} hx hy := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hx hy
    exact subsingleton_hom_op_iff.2 (h.subsingleton_hom hy hx)
  exists_hasFiberSequence x := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨a, b, f, g, ⟨σ, z, p, q, hσ, hs⟩, ha, hb⟩ := h.exists_hasFiberSequence x
    obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
    obtain ⟨f', g', h'⟩ := ((isFiberSequence_oppositeSquare_iff σ).2
      ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ)).exists_hasFiberSequence
    exact ⟨_, _, f', g', h', (oppositeObjectProperty_mk _ _).2 hb,
      (oppositeObjectProperty_mk _ _).2 ha⟩

/-- An object `x` is in the second class of a truncation pair exactly when there is at most one map
`a ⟶ x` for each object `a` of the first class. -/
theorem right_iff (hC : IsStable C) (h : IsTruncationPair A B) :
    B (mk x) ↔ ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ mk x) := by
  refine ⟨fun hx a ha ↦ h.subsingleton_hom ha hx, fun hx ↦ ?_⟩
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x
  obtain ⟨d, k, hk, hd⟩ := hfg.exists_rotate_back hC
  have haa := hk.subsingleton_hom (h.subsingleton_hom ha (h.right_of_isSuspension hd hb)) (hx a ha)
  obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left hC (hC.isZero_of_subsingleton haa)
  exact h.isClosedUnderIsomorphisms_right.of_iso i.symm hb

/-- An object `x` is in the first class of a truncation pair exactly when there is at most one map
`x ⟶ b` for each object `b` of the second class. -/
theorem left_iff (hC : IsStable C) (h : IsTruncationPair A B) :
    A (mk x) ↔ ∀ b : C _⦋0⦌, B (mk b) → Subsingleton (mk x ⟶ mk b) := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have := (h.opposite hC).right_iff (isStable_op_iff.2 hC) (x := SSet.opObjEquiv.symm x)
  simp only [SSet.opObjEquiv.symm.surjective.forall, oppositeObjectProperty_mk] at this
  exact this.trans (forall₂_congr fun b _ ↦ subsingleton_hom_op_iff)

/-- The second class of a truncation pair is closed under extensions. -/
theorem right_of_hasFiberSequence (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : B (mk a)) (hb : B (mk b)) : B (mk x) :=
  (h.right_iff hC).2 fun _ ht ↦
    hfg.subsingleton_hom (h.subsingleton_hom ht ha) (h.subsingleton_hom ht hb)

/-- The second class of a truncation pair is closed under fibers. -/
theorem right_of_hasFiberSequence_left (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (hx : B (mk x)) (hb : B (mk b)) : B (mk a) := by
  obtain ⟨d, k, hk, hd⟩ := hfg.exists_rotate_back hC
  exact h.right_of_hasFiberSequence hC hk (h.right_of_isSuspension hd hb) hx

/-- The second class of a truncation pair contains the final objects. -/
theorem right_of_isFinal (hC : IsStable C) (h : IsTruncationPair A B) (hx : IsFinal C x) :
    B (mk x) := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  exact (h.right_iff hC).2 fun _ _ ↦ ⟨t.hom_ext⟩

/-- The second class of a truncation pair is stable under finite limits. -/
theorem isStableUnderFiniteLimits (hC : IsStable C) (h : IsTruncationPair A B) :
    IsStableUnderFiniteLimits B := by
  have := h.isClosedUnderIsomorphisms_right
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  refine isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject
    (isStable_op_iff.2 hC).admitsFiniteColimits (fun _ ↦ h.right_of_isFinal hC) ?_
  rintro a b c x _ _ ⟨s, xa, xb, ac, bc, hs, hsides, rfl, rfl⟩ ha hb hc
  -- The fiber of `x ⟶ b` is also the fiber of `a ⟶ c`.
  obtain ⟨k, i, hi⟩ := hC.exists_hasFiberSequence_left xb
  obtain ⟨τ, z, p, q, hτ, hτs⟩ := id hi
  obtain ⟨ρ, j, hρ, hρs⟩ := ((isPullbackSquare_swap τ).2 hτ.2).exists_paste
    ((isPullbackSquare_swap s).2 hs) hτs.swap hsides.swap
      (exists_edge_of_homotopyCategory_hom (homMk q ≫ homMk bc)).choose_spec.symm
  have hj : HasFiberSequence j ac := by
    refine ⟨_, z, p, _, ⟨?_, (isPullbackSquare_swap ρ).2 hρ⟩, hρs.swap⟩
    rw [hρs.swap.corners.2.2.1, ← hτs.corners.2.2.1]
    exact hτ.1
  exact h.right_of_hasFiberSequence hC hi (h.right_of_hasFiberSequence_left hC hj ha hc) hb

/-- The mapping spaces from the first class to the second class of a truncation pair are
contractible. -/
theorem isWeaklyContractible_leftMappingSpace (hC : IsStable C) (h : IsTruncationPair A B)
    (ha : A (mk a)) (hb : B (mk b)) : IsWeaklyContractible (leftMappingSpace a b) := by
  refine isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits
    hC.exists_isInfinityLimit (h.isStableUnderFiniteLimits hC) (fun w hw ↦ ?_) hb
  have := h.subsingleton_hom ha hw
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz a
  obtain ⟨e'⟩ := nonempty_edge_of_isZero_left hz w
  exact ⟨⟨⟨homMk e ≫ homMk e'⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

end IsTruncationPair

/-- The middle term of a fiber sequence can be replaced by an isomorphic object. -/
private theorem HasFiberSequence.exists_replace_middle (hC : IsStable C) {a b x y : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (h : HasFiberSequence f g) (i : mk x ≅ mk y) :
    ∃ (a' : C _⦋0⦌) (f' : Edge a' y) (g' : Edge y b), HasFiberSequence f' g' ∧
      Nonempty (mk a ≅ mk a') := by
  obtain ⟨g', hg'⟩ : ∃ g' : Edge y b, homMk g' = i.inv ≫ homMk g :=
    exists_edge_of_homotopyCategory_hom (i.inv ≫ homMk g)
  obtain ⟨a', f', h'⟩ := hC.exists_hasFiberSequence_left g'
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  obtain ⟨τ, z', p', q', hτ, ht⟩ := id h'
  exact ⟨a', f', g', h', nonempty_iso_of_isFiberSequence hσ hτ hs ht i (Iso.refl _)
    (by rw [hg', Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])⟩

section Shift

variable {A' B' : ObjectProperty C.HomotopyCategory}

private theorem isTruncationPair_of_suspensions (hC : IsStable C)
    (hA' : A'.IsClosedUnderIsomorphisms) (hB' : B'.IsClosedUnderIsomorphisms)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (A' (mk y) ↔ A (mk x)))
    (hB : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (B' (mk y) ↔ B (mk x)))
    (h : IsTruncationPair A B) : IsTruncationPair A' B' where
  isClosedUnderIsomorphisms_left := hA'
  isClosedUnderIsomorphisms_right := hB'
  left_of_isSuspension {y z} hs hy := by
    obtain ⟨x, hx⟩ := hC.exists_isSuspension_left y
    exact (hA hs).2 (h.left_of_isSuspension hx ((hA hx).1 hy))
  right_of_isSuspension {y z} hs hz := by
    obtain ⟨x, hx⟩ := hC.exists_isSuspension_left y
    exact (hB hx).2 (h.right_of_isSuspension hx ((hB hs).1 hz))
  subsingleton_hom {x y} hx hy := by
    obtain ⟨x₀, hx₀⟩ := hC.exists_isSuspension_left x
    obtain ⟨y₀, hy₀⟩ := hC.exists_isSuspension_left y
    exact (hx₀.subsingleton_hom_iff hC hy₀).2 (h.subsingleton_hom ((hA hx₀).1 hx) ((hB hy₀).1 hy))
  exists_hasFiberSequence x := by
    obtain ⟨x₀, hx₀⟩ := hC.exists_isSuspension_left x
    obtain ⟨a, b, f, g, h₀, ha, hb⟩ := h.exists_hasFiberSequence x₀
    -- Three rotations give the suspended sequence.
    obtain ⟨a', k, h₁, ha'⟩ := h₀.exists_rotate hC
    obtain ⟨x', l, h₂, hx'⟩ := h₁.exists_rotate hC
    obtain ⟨b', m, h₃, hb'⟩ := h₂.exists_rotate hC
    obtain ⟨i⟩ := hx'.nonempty_iso_right hC hx₀ (Iso.refl _)
    obtain ⟨a'', f', g', h₄, ⟨j⟩⟩ := h₃.exists_replace_middle hC i
    exact ⟨a'', b', f', g', h₄, hA'.of_iso j ((hA ha').2 ha), (hB hb').2 hb⟩

private theorem isTruncationPair_of_loops (hC : IsStable C)
    (hA' : A'.IsClosedUnderIsomorphisms) (hB' : B'.IsClosedUnderIsomorphisms)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (A (mk y) ↔ A' (mk x)))
    (hB : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (B (mk y) ↔ B' (mk x)))
    (h : IsTruncationPair A B) : IsTruncationPair A' B' where
  isClosedUnderIsomorphisms_left := hA'
  isClosedUnderIsomorphisms_right := hB'
  left_of_isSuspension {x y} hs hx := by
    obtain ⟨z, hz⟩ := hC.exists_isSuspension y
    exact (hA hz).1 (h.left_of_isSuspension hz ((hA hs).2 hx))
  right_of_isSuspension {x y} hs hy := by
    obtain ⟨z, hz⟩ := hC.exists_isSuspension y
    exact (hB hs).1 (h.right_of_isSuspension hz ((hB hz).2 hy))
  subsingleton_hom {x y} hx hy := by
    obtain ⟨x₁, hx₁⟩ := hC.exists_isSuspension x
    obtain ⟨y₁, hy₁⟩ := hC.exists_isSuspension y
    exact (hx₁.subsingleton_hom_iff hC hy₁).1 (h.subsingleton_hom ((hA hx₁).2 hx) ((hB hy₁).2 hy))
  exists_hasFiberSequence x := by
    obtain ⟨x₁, hx₁⟩ := hC.exists_isSuspension x
    obtain ⟨a, b, f, g, h₀, ha, hb⟩ := h.exists_hasFiberSequence x₁
    obtain ⟨b', k, h₁, hb'⟩ := h₀.exists_rotate_back hC
    obtain ⟨x', l, h₂, hx'⟩ := h₁.exists_rotate_back hC
    obtain ⟨a', m, h₃, ha'⟩ := h₂.exists_rotate_back hC
    obtain ⟨i⟩ := hx'.nonempty_iso_left hC hx₁ (Iso.refl _)
    obtain ⟨a'', f', g', h₄, ⟨j⟩⟩ := h₃.exists_replace_middle hC i
    exact ⟨a'', b', f', g', h₄, hA'.of_iso j ((hA ha').1 ha), (hB hb').1 hb⟩

/-- The shifts of a truncation pair by the same integer form a truncation pair. -/
theorem IsTruncationPair.shift (hC : IsStable C) (h : IsTruncationPair A B) (n : ℤ) :
    IsTruncationPair (shift A n) (shift B n) := by
  have hA := h.isClosedUnderIsomorphisms_left
  have hB := h.isClosedUnderIsomorphisms_right
  have hA' := isClosedUnderIsomorphisms_shift hC hA
  have hB' := isClosedUnderIsomorphisms_shift hC hB
  induction n using Int.induction_on with
  | zero => rwa [shift_zero hC hA, shift_zero hC hB]
  | succ i ih =>
    refine isTruncationPair_of_suspensions hC (hA' _) (hB' _) (fun hs ↦ ?_) (fun hs ↦ ?_) ih
    · rw [← shift_shift hC hA, hs.shift_one_iff hC (hA' _)]
    · rw [← shift_shift hC hB, hs.shift_one_iff hC (hB' _)]
  | pred i ih =>
    refine isTruncationPair_of_loops hC (hA' _) (hB' _) (fun hs ↦ ?_) (fun hs ↦ ?_) ih
    · rw [← hs.shift_one_iff hC (hA' _), shift_shift hC hA, sub_add_cancel]
    · rw [← hs.shift_one_iff hC (hB' _), shift_shift hC hB, sub_add_cancel]

/-- For a t-structure the objects in degrees `≥ n` and those in degrees `≤ n - 1` form a truncation
pair. -/
theorem IsTStructure.isTruncationPair (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) (n : ℤ) : IsTruncationPair (shift P n) (shift Q (n - 1)) := by
  obtain ⟨hP, hQ, hPQ, ⟨hP₁, hQ₁⟩, hx⟩ := h
  have hQ' := isClosedUnderIsomorphisms_shift hC hQ
  have key : IsTruncationPair P (shift Q (-1)) :=
    { isClosedUnderIsomorphisms_left := hP
      isClosedUnderIsomorphisms_right := hQ' _
      left_of_isSuspension := fun hs hx ↦ hP₁ _ ((hs.shift_one_iff hC hP).2 hx)
      right_of_isSuspension := fun hs hy ↦ by
        refine shift_mono hQ₁ (-1) _ ?_
        rwa [← hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC (hQ' _) _),
          shift_shift hC (hQ' _), neg_add_cancel, shift_zero hC (hQ' _)]
      subsingleton_hom := hPQ _ _
      exists_hasFiberSequence := fun x ↦ by
        obtain ⟨σ, hσ, rfl, ha, hb⟩ := hx x
        obtain ⟨f, g, h⟩ := hσ.exists_hasFiberSequence
        exact ⟨_, _, f, g, h, ha, hb⟩ }
  have := key.shift hC n
  rwa [shift_shift hC hQ, neg_add_eq_sub] at this

/-- For a t-structure the objects in degrees `≥ n + 1` and those in degrees `≤ n` form a truncation
pair. -/
theorem IsTStructure.isTruncationPair_add_one (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) (n : ℤ) :
    IsTruncationPair (shift P (n + 1)) (shift Q n) := by
  have := h.isTruncationPair hC (n + 1)
  rwa [add_sub_cancel_right] at this

end Shift

end HigherAlgebra.Stable
