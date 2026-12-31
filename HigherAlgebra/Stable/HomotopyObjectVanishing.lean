module

public import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.EssentialImageClosure

/-!
# Detecting zero objects by homotopy objects

Suppose that the two intersections of the shifts of the halves of a t-structure consist of zero
objects. If all the homotopy objects of `x` vanish, each truncation of `x` in degrees `≥ n` lies
in degrees `≥ n + 1`. The same fiber sequence then gives a truncation at the next degree.
Iteration shows that the first term is zero, so `x` lies in degrees `≤ n - 1` for every `n`.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Pointed
open SSet (Edge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.IsTStructure

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- If the double truncation of `x` vanishes, its connective cover lies in degrees `≥ 1`. -/
private theorem shift_one_of_isZero_doubleTruncation (hC : IsStable C) (h : IsTStructure P Q)
    (hfg : HasFiberSequence f g) (ha : P (mk a)) (hb : shift Q (-1) (mk b))
    {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})} (hπ : IsDoubleTruncation P Q π)
    (hx : IsZero C (π.app (op ⦋0⦌) x).val) : shift P 1 (mk a) := by
  obtain ⟨L, R, hL, hR, e⟩ := hπ
  obtain ⟨i⟩ := (h.isTruncationPair_left hC).nonempty_iso_rightAdjoint hC hfg ha hb hR
  let y := (R.app (op ⦋0⦌) x).val
  have he : (π.app (op ⦋0⦌) x).val = (L.app (op ⦋0⦌) y).val :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) x) e
  rw [he] at hx
  have t := h.isTruncationPair_right hC
  obtain ⟨c, d, u, v, huv, hc, hd⟩ := t.exists_hasFiberSequence y
  obtain ⟨j⟩ := t.nonempty_iso_leftAdjoint hC huv hc hd hL
  obtain ⟨k⟩ := huv.nonempty_iso_of_isZero_right (isZero_of_nonempty_iso hx ⟨j.symm⟩)
  exact t.isClosedUnderIsomorphisms_left.of_iso (k ≪≫ i.symm) hc

/-- If the `n`th homotopy object of `x` vanishes, its truncation in degrees `≥ n` lies in
degrees `≥ n + 1`. -/
private theorem shift_succ_of_isZero_homotopyObject (hC : IsStable C) (h : IsTStructure P Q)
    {n : ℤ} (hfg : HasFiberSequence f g) (ha : shift P n (mk a)) (hb : shift Q (n - 1) (mk b))
    {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})} (hπ : IsHomotopyObjectFunctor P Q n π)
    (hx : IsZero C (π.app (op ⦋0⦌) x).val) : shift P (n + 1) (mk a) := by
  obtain ⟨σ, τ, π₀, hσ, hτ, h₀, rfl⟩ := hπ
  have h₁ := hC.areHomotopic_shiftFunctor_add hσ hτ (-n) n
  have h₂ := hC.areHomotopic_shiftFunctor_add hσ hτ n (-n)
  rw [neg_add_cancel] at h₁
  rw [add_neg_cancel] at h₂
  have hF : SSet.categoricalEquivalences (shiftFunctor σ τ (-n)) :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨shiftFunctor σ τ n, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂⟩
  have ha' := hC.shift_shiftFunctor_app h.1 hσ hτ ha (-n)
  have hb' := hC.shift_shiftFunctor_app h.2.1 hσ hτ hb (-n)
  rw [add_neg_cancel, shift_zero hC h.1] at ha'
  rw [show n - 1 + -n = -1 by omega] at hb'
  have h₃ := h.shift_one_of_isZero_doubleTruncation hC
    (hfg.map (IsExact.of_categoricalEquivalences hF)) ha' hb' h₀ hx
  have h₄ := hC.shift_shiftFunctor_app h.1 hσ hτ h₃ n
  rw [add_comm] at h₄
  obtain ⟨i⟩ := h₁.iso_app_zero a
  exact (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso i h₄

/-- If only zero objects lie in every shift of either half of a t-structure, an object whose
homotopy objects all vanish is zero. -/
theorem isZero_of_isZero_homotopyObjects (hC : IsStable C) (h : IsTStructure P Q)
    (hP : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    (hQ : ∀ x : C _⦋0⦌, (∀ n, shift Q n (mk x)) → IsZero C x)
    {π : ℤ → (C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u}))}
    (hπ : ∀ n, IsHomotopyObjectFunctor P Q n (π n)) {x : C _⦋0⦌}
    (hx : ∀ n, IsZero C ((π n).app (op ⦋0⦌) x).val) : IsZero C x := by
  refine hQ x fun m ↦ ?_
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := (h.isTruncationPair_add_one hC m).exists_hasFiberSequence x
  have hz : IsZero C a := by
    refine hP a fun k ↦ Int.inductionOn' k (m + 1) ha ?_ ?_
    · intro n hn ih
      exact h.shift_succ_of_isZero_homotopyObject hC hfg ih
        (h.shift_right_mono hC (show m ≤ n - 1 by omega) _ hb) (hπ n) (hx n)
    · intro n _ ih
      exact h.shift_left_antitone hC (show n - 1 ≤ n by omega) _ ih
  obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left hC hz
  exact (isClosedUnderIsomorphisms_shift hC h.2.1 m).of_iso i.symm hb

end HigherAlgebra.Stable.IsTStructure
