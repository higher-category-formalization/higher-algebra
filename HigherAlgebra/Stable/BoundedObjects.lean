module

public import HigherAlgebra.Stable.ClosedUnderFiberSequences
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.Towers
import HigherAlgebra.Stable.TruncationSequence

/-!
# Bounded objects of a t-structure

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`.
An object is left bounded if it lies in `C≤n` for some `n`, and right bounded if it lies in `C≥n`
for some `n`. Both conditions are instances of `bounded R`, the union of the shifts of a class `R`.

We prove that `bounded P` and `bounded Q` are closed under fiber sequences. So the left bounded, the
right bounded and the bounded objects form stable full subcategories. The t-structure restricts to
the left bounded and to the right bounded objects. In the first case every object is left bounded
for the restricted t-structure, and in the second case every object is right bounded.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- The objects that lie in some shift of the class `R`. For the classes `C≤0` and `C≥0` of a
t-structure these are the left bounded and the right bounded objects. -/
@[expose] def bounded {C : SSet.{u}} (R : ObjectProperty C.HomotopyCategory) :
    ObjectProperty C.HomotopyCategory :=
  fun X ↦ ∃ n : ℤ, shift R n X

variable {C : SSet.{u}} [C.Quasicategory] {P Q R : ObjectProperty C.HomotopyCategory}

/-- The union of the shifts of a class closed under isomorphisms is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_bounded (hC : IsStable C) (hR : R.IsClosedUnderIsomorphisms) :
    (bounded R).IsClosedUnderIsomorphisms :=
  ⟨fun i ⟨n, hn⟩ ↦ ⟨n, (isClosedUnderIsomorphisms_shift hC hR n).of_iso i hn⟩⟩

/-- The left bounded objects are closed under fiber sequences. -/
theorem IsTStructure.isClosedUnderFiberSequences_bounded_right (hC : IsStable C)
    (h : IsTStructure P Q) : IsClosedUnderFiberSequences (bounded Q) := by
  obtain ⟨z, hz⟩ := hC.1
  refine ⟨⟨z, hz, 0, ((h.isTruncationPair_add_one hC 0).right_iff hC).2 fun a _ ↦
    ⟨hom_ext_of_isZero_right hz⟩⟩, fun σ hσ ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨max m n + 1, h.shift_right_last hC hfg (h.shift_right_mono hC (le_max_left _ _) _ hm)
      (h.shift_right_mono hC (by omega) _ hn)⟩
  · exact ⟨max m n, h.shift_right_first hC hfg (h.shift_right_mono hC (le_max_right _ _) _ hn)
      (h.shift_right_mono hC (by omega) _ hm)⟩

/-- The right bounded objects are closed under fiber sequences. -/
theorem IsTStructure.isClosedUnderFiberSequences_bounded_left (hC : IsStable C)
    (h : IsTStructure P Q) : IsClosedUnderFiberSequences (bounded P) := by
  obtain ⟨z, hz⟩ := hC.1
  refine ⟨⟨z, hz, 0, ((h.isTruncationPair hC 0).left_iff hC).2 fun a _ ↦
    ⟨hom_ext_of_isZero_left hz⟩⟩, fun σ hσ ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨min m n - 1 + 1, h.shift_last hC hfg (h.shift_le_shift hC (by omega) _ hm)
      (h.shift_le_shift hC (by omega) _ hn)⟩
  · exact ⟨min m n - 1, h.shift_first hC hfg (h.shift_le_shift hC (by omega) _ hn)
      (h.shift_le_shift hC (by omega) _ hm)⟩

/-- The t-structure on the left bounded objects. If the middle term of a truncation sequence is in
`C≤n`, then so is the first term. -/
theorem IsTStructure.isTStructure_bounded_right (hC : IsStable C) (h : IsTStructure P Q) :
    IsTStructure (restrictClass (bounded Q) P) (restrictClass (bounded Q) Q) := by
  refine h.restrict hC (h.isClosedUnderFiberSequences_bounded_right hC)
    fun σ hσ ⟨n, hn⟩ ha hb ↦ ⟨n, ?_⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  rw [← shift_zero hC h.1] at ha
  exact ((h.isTruncationPair hC 0).right_of_hasFiberSequence_of_le hC
    (h.isTruncationPair_add_one hC n) ((le_total (0 - 1) n).imp (fun H ↦ h.shift_right_mono hC H)
      fun H ↦ h.shift_right_mono hC H) hfg ha hb hn).1

/-- The t-structure on the right bounded objects. The first term of a truncation sequence is in
`C≥0`. -/
theorem IsTStructure.isTStructure_bounded_left (hC : IsStable C) (h : IsTStructure P Q) :
    IsTStructure (restrictClass (bounded P) P) (restrictClass (bounded P) Q) := by
  refine h.restrict hC (h.isClosedUnderFiberSequences_bounded_left hC)
    fun σ hσ _ ha _ ↦ ⟨0, ?_⟩
  rwa [shift_zero hC h.1]

/-- Let the class `S` be closed under fiber sequences. If all objects of `S` lie in some shift of
`R`, then this also holds in the full subcategory on `S`. -/
theorem IsClosedUnderFiberSequences.bounded_inverseImage {S : ObjectProperty C.HomotopyCategory}
    (hC : IsStable C) (hS : IsClosedUnderFiberSequences S) (hR : R.IsClosedUnderIsomorphisms)
    (h : S ≤ bounded R) (X : (fullSubcategory C S : SSet.{u}).HomotopyCategory) :
    bounded (restrictClass S R) X := by
  have : (fullSubcategory C S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨n, hn⟩ := h _ ((mem_fullSubcategory_obj_zero _ _).1 x.2)
  refine ⟨n, ?_⟩
  rw [shift_inverseImage (hS.isStable_fullSubcategory hC) hC (hS.isExact_ι hC) hR]
  exact hn

end HigherAlgebra.Stable
