module

public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.TruncatedObjects
import HigherAlgebra.Quasicategories.TruncatedHomotopyGroups
import HigherAlgebra.Quasicategories.TruncatedKanComplexes
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.MappingSpaceHomotopyGroups
import HigherAlgebra.Stable.TruncatedMappingSpaces
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter5.PresheafColimitAdjunction

/-!
# Truncated objects of a stable quasicategory

An object `y` of a quasicategory is `k`-truncated if all mapping spaces to `y` are `k`-truncated. In
a stable quasicategory the mapping space from `x` to `y` is `k`-truncated if and only if there is at
most one map from `x[n]` to `y` in the homotopy category for each `n > k`. Taking `x[n]` equal to
`y` we see that only the zero objects are `k`-truncated.

For a t-structure the picture is different if only the objects of `C≥0` are used as sources. The
objects of `C≤k` are those which receive `k`-truncated mapping spaces from all objects of `C≥0`. So
the `k`-truncated objects of the full subcategory `C≥0` are its objects in `C≤k`, and the truncation
functor `τ≤k` restricts to a left adjoint of the inclusion of these objects in `C≥0`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber
  cylinderMappingFiber_kanComplex)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

attribute [local instance] cylinderMappingFiber_kanComplex

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `s n` be the shifts of an object `s 0` of a stable quasicategory, and let `k ≥ -1`. The
mapping space from `s 0` to `y` is `k`-truncated if and only if there is at most one map from `s n`
to `y` in the homotopy category for all `n > k`. -/
theorem IsSuspensionFamily.isHomotopyTruncated_iff (hC : IsStable C) {s : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) {y : C _⦋0⦌} {k : ℤ} (hk : -1 ≤ k) :
    IsHomotopyTruncated k (cylinderMappingFiber (s 0) y) ↔
      ∀ n : ℤ, k < n → Subsingleton (mk (s n) ⟶ mk y) := by
  have e (n : ℕ) (o : (cylinderMappingFiber (s 0) y) _⦋0⦌) : Nonempty ((mk (s n) ⟶ mk y) ≃
      SimplicialHomotopyGroup (cylinderMappingFiber (s 0) y) n o) := by
    cases n with
    | zero => exact ⟨(homotopyGroupZeroEquiv (s 0) y o).symm⟩
    | succ n => exact_mod_cast hs.nonempty_equiv_homotopyGroup hC y n o
  rw [isHomotopyTruncated_iff_subsingleton hk]
  refine ⟨fun h n hn => ?_, fun h n hn o => ?_⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by lia)
    obtain ⟨o, -⟩ := exists_isNullMap hC (s 0) y
    have := h n hn o
    exact (e n o).some.subsingleton
  · have := h n hn
    exact (e n o).some.symm.subsingleton

/-- The `k`-truncated objects of a stable quasicategory are its zero objects. -/
theorem IsStable.isTruncatedObject_iff_isZero (hC : IsStable C) (x : C _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k x ↔ IsZero C x := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := hC.exists_isSuspensionFamily x (max k 0 + 1)
    have h₁ := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber _ _ _).1
      (h.mono (le_max_left k 0) (s 0))
    have := (hs.isHomotopyTruncated_iff hC (by lia)).1 h₁ (max k 0 + 1) (by lia)
    rw [hx] at this
    exact hC.isZero_of_subsingleton this
  · intro h
    have h₂ := (isTruncatedObject_neg_two_iff_isFinal x).2 h.2
    obtain hk | hk := le_total (-2) k
    · exact h₂.mono hk
    · intro d
      have := h₂ d
      rw [IsHomotopyTruncated, ite_eq_left (by lia)] at this ⊢
      exact this

/-- An object `x` of the full subcategory on `P` is `k`-truncated if and only if the mapping spaces
of the quasicategory from objects of `P` to `x` are `k`-truncated. -/
theorem isTruncatedObject_fullSubcategory_iff {P : ObjectProperty C.HomotopyCategory} {k : ℤ}
    (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsTruncatedObject k x ↔
      ∀ y : C _⦋0⦌, P (mk y) → IsHomotopyTruncated k (cylinderMappingFiber y x.1) := by
  have := fullSubcategory_quasicategory P
  refine (forall_congr' fun y => (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber
    k y x).trans (isHomotopyTruncated_fullSubcategory_iff y x k)).trans ?_
  exact ⟨fun h y hy => h ⟨y, (mem_fullSubcategory_obj_zero P y).2 hy⟩,
    fun h y => h y.1 ((mem_fullSubcategory_obj_zero P y.1).1 y.2)⟩

/-- A truncation functor restricts to the first class of a truncation pair. Let `(A, B)` be a
truncation pair and let `L` be a left adjoint of the inclusion of the full subcategory on `B'`. Let
`V` be the class of the objects of the full subcategory on `A` that lie in `B'`. Then `L` restricts
to a left adjoint of the inclusion of the full subcategory on `V`. -/
theorem IsTruncationPair.exists_isQuasicategoryLeftAdjoint_restrict (hC : IsStable C)
    {A B B' : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B)
    (hB : B ≤ B' ∨ B' ≤ B) {L : C ⟶ (fullSubcategory C B' : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B').ι)
    {V : ObjectProperty (fullSubcategory C A : SSet.{u}).HomotopyCategory}
    (hV : ∀ x : (fullSubcategory C A : SSet.{u}) _⦋0⦌, V (mk x) ↔ B' (mk x.1)) :
    ∃ L' : (fullSubcategory C A : SSet.{u}) ⟶
        (fullSubcategory (fullSubcategory C A : SSet.{u}) V : SSet.{u}),
      (L' ≫ (fullSubcategory (fullSubcategory C A : SSet.{u}) V).ι) ≫ (fullSubcategory C A).ι =
          (fullSubcategory C A).ι ≫ L ≫ (fullSubcategory C B').ι ∧
        IsQuasicategoryLeftAdjoint L' (fullSubcategory (fullSubcategory C A : SSet.{u}) V).ι := by
  have := fullSubcategory_quasicategory A
  have := fullSubcategory_quasicategory B'
  have := fullSubcategory_quasicategory V
  let i := (fullSubcategory C A).ι
  let v := (fullSubcategory (fullSubcategory C A : SSet.{u}) V).ι
  have hr : SSet.Subcomplex.range (i ≫ L ≫ (fullSubcategory C B').ι) ≤ fullSubcategory C A :=
    range_le_fullSubcategory_of_vertices _ _ fun x =>
      h.left_app_leftAdjoint hC hB hL ((mem_fullSubcategory_obj_zero A _).1 x.2)
  have hr' : SSet.Subcomplex.range (SSet.Subcomplex.lift _ hr) ≤ fullSubcategory _ V :=
    range_le_fullSubcategory_of_vertices _ _ fun x =>
      (hV _).2 ((mem_fullSubcategory_obj_zero B' _).1 (L.app _ _).2)
  have hj : SSet.Subcomplex.range (v ≫ i) ≤ fullSubcategory C B' :=
    range_le_fullSubcategory_of_vertices _ _ fun x =>
      (hV _).1 ((mem_fullSubcategory_obj_zero V _).1 x.2)
  have hj' : SSet.Subcomplex.lift _ hj ≫ (fullSubcategory C B').ι = v ≫ i :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨SSet.Subcomplex.lift _ hr', rfl, isQuasicategoryLeftAdjoint_of_fullyFaithful
    (j := SSet.Subcomplex.lift _ hj) (isFullyFaithful_fullSubcategory_ι A)
    (isFullyFaithful_restrict_fullSubcategories (isFullyFaithful_fullSubcategory_ι A) hj')
    hL ?_ ?_⟩
  · have : i ≫ L = SSet.Subcomplex.lift _ hr' ≫ SSet.Subcomplex.lift _ hj := rfl
    rw [this]
    exact AreHomotopic.refl _
  · rw [hj']
    exact AreHomotopic.refl _

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- For `k ≥ -1` an object `x` lies in `C≤k` if and only if the mapping spaces from all objects of
`C≥0` to `x` are `k`-truncated. -/
theorem shift_right_iff_isHomotopyTruncated (hC : IsStable C) (h : IsTStructure P Q) {x : C _⦋0⦌}
    {k : ℤ} (hk : -1 ≤ k) : shift Q k (mk x) ↔
      ∀ y : C _⦋0⦌, P (mk y) → IsHomotopyTruncated k (cylinderMappingFiber y x) := by
  have hp := h.isTruncationPair_add_one hC k
  constructor
  · intro hx y hy
    obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily y 0
    refine (hs.isHomotopyTruncated_iff hC hk).2 fun n hn => hp.subsingleton_hom ?_ hx
    refine h.shift_left_antitone hC (show k + 1 ≤ n by lia) _ ?_
    simpa using (hs.shift_iff hC h.1 0 n).2 hy
  · refine fun hx => (hp.right_iff hC).2 fun a ⟨s, hs, h₀, ha⟩ => ?_
    rw [← ha]
    exact (hs.isHomotopyTruncated_iff hC hk).1 (hx _ h₀) _ (by lia)

/-- For `k ≥ -2` an object of the full subcategory `C≥0` is `k`-truncated if and only if it lies in
`C≤k`. -/
theorem isTruncatedObject_iff (hC : IsStable C) (h : IsTStructure P Q) {k : ℤ} (hk : -2 ≤ k)
    (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) : IsTruncatedObject k x ↔ shift Q k (mk x.1) := by
  rw [isTruncatedObject_fullSubcategory_iff]
  obtain rfl | hk := hk.eq_or_lt
  · have hx := (mem_fullSubcategory_obj_zero P x.1).1 x.2
    have key : IsZero C x.1 ↔ shift Q (-2) (mk x.1) := by
      refine ⟨fun hz => ((h.isTruncationPair_add_one hC _).right_iff hC).2 fun _ _ =>
        ⟨hom_ext_of_isZero_right hz⟩, fun hx' => hC.isZero_of_subsingleton ?_⟩
      refine (h.isTruncationPair_add_one hC (-1)).subsingleton_hom ?_
        (h.shift_right_mono hC (by norm_num) _ hx')
      rwa [neg_add_cancel, shift_zero hC h.1]
    rw [← key]
    refine ⟨fun h' => hC.isZero_of_subsingleton ?_, fun hz y _ => ?_⟩
    · obtain ⟨s, hs, h₀⟩ := hC.exists_isSuspensionFamily x.1 0
      have := (h' _ hx).mono (show (-2 : ℤ) ≤ -1 by norm_num)
      rw [← h₀] at this ⊢
      exact (hs.isHomotopyTruncated_iff hC le_rfl).1 this 0 (by norm_num)
    · exact (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber _ _ _).1
        ((hC.isTruncatedObject_iff_isZero _ _).2 hz y)
  · exact (h.shift_right_iff_isHomotopyTruncated hC (by lia)).symm

/-- For `k ≥ -2` the truncation functor `τ≤k` restricts to a functor from `C≥0` to the full
subcategory of the `k`-truncated objects of `C≥0`. The restriction is a left adjoint of the
inclusion. -/
theorem exists_isQuasicategoryLeftAdjoint_truncatedObjects (hC : IsStable C) (h : IsTStructure P Q)
    {k : ℤ} (hk : -2 ≤ k) {τ : C ⟶ (fullSubcategory C (shift Q k) : SSet.{u})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C (shift Q k)).ι) :
    ∃ τ' : (fullSubcategory C P : SSet.{u}) ⟶
        (truncatedObjects k (fullSubcategory C P : SSet.{u}) : SSet.{u}),
      (τ' ≫ (truncatedObjects k (fullSubcategory C P : SSet.{u})).ι) ≫ (fullSubcategory C P).ι =
          (fullSubcategory C P).ι ≫ τ ≫ (fullSubcategory C (shift Q k)).ι ∧
        IsQuasicategoryLeftAdjoint τ' (truncatedObjects k (fullSubcategory C P : SSet.{u})).ι := by
  have hp := h.isTruncationPair hC 0
  rw [shift_zero hC h.1] at hp
  exact hp.exists_isQuasicategoryLeftAdjoint_restrict hC
    ((le_total _ _).imp (h.shift_right_mono hC ·) (h.shift_right_mono hC ·)) hτ
    fun x => h.isTruncatedObject_iff hC hk x

end IsTStructure

end HigherAlgebra.Stable
