module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.NToposKernelPairTruncation
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization

/-!
# A criterion for ∞-connective edges

An edge `f` of an ∞-topos is ∞-connective if the truncated part of each of its factorizations has a
section that is compatible with `f`. The proof shows by induction that `f` is `n`-connective: the
section is both connective and truncated, and hence an equivalence.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- An edge `f` of an ∞-topos is ∞-connective if, for each factorization of `f` into an edge `l` and
a truncated edge `p`, the edge `p` has a section `s` such that `f` followed by `s` is `l`. -/
theorem isNConnective_top_of_exists_section (hX : IsInfinityTopos.{u, u + 1} X) {z v : X _⦋0⦌}
    (f : Edge z v)
    (h : ∀ (n : ℤ) (x : X _⦋0⦌) (l : Edge z x) (p : Edge x v), -1 ≤ n →
      homMk l ≫ homMk p = homMk f → IsNConnective (connectivityDegreeOfInt (n + 1)) l →
        IsTruncatedMorphism n p → ∃ s : mk v ⟶ mk x, s ≫ homMk p = 𝟙 _ ∧ homMk f ≫ s = homMk l) :
    IsNConnective ⊤ f := by
  have hC := hX.connectivityAmbient
  have key (n : ℤ) (hn : -1 ≤ n) (hf : n = -1 ∨ IsNConnective (connectivityDegreeOfInt n) f) :
      IsNConnective (connectivityDegreeOfInt (n + 1)) f := by
    obtain ⟨x, l, p, hlp, hl, hp⟩ :=
      hX.exists_connective_truncated_factorization (n := n) (by omega) f
    obtain ⟨s, hs, hfs⟩ := h n x l p hn hlp hl hp
    obtain ⟨s, rfl⟩ : ∃ s' : Edge v x, homMk s' = s := exists_edge_of_homotopyCategory_hom s
    have hst := isTruncatedMorphism_sub_one_of_section hC.isCartesianFibration hn hp hs
    have hsi : IsIso (homMk s) := by
      rcases hf with rfl | hf
      · exact (isTruncatedMorphism_neg_two_iff_isIso s).1 hst
      · refine hC.isIso_homMk_of_isNConnective_of_isTruncatedMorphism (n := n - 1) ?_ hst
        rw [sub_add_cancel]
        refine (hC.isNConnective_iff_comp hfs hf).2 (hl.mono ?_)
        obtain rfl | hn := hn.eq_or_lt
        · exact bot_le
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.add_one_le_of_lt hn)
          rw [← Nat.cast_succ, connectivityDegreeOfInt_natCast, connectivityDegreeOfInt_natCast]
          exact_mod_cast m.le_succ
    have hpi : IsIso (homMk p) := by
      rw [← IsIso.inv_eq_of_hom_inv_id hs]
      infer_instance
    exact hC.isNConnective_comp hlp hl (isNConnective_of_isIso p hpi _)
  have hn (n : ℕ) : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
    rw [← connectivityDegreeOfInt_natCast]
    induction n with
    | zero => exact key (-1) le_rfl (.inl rfl)
    | succ n ih => exact key n (by omega) (.inr ih)
  exact (isNConnective_coe_iff f ⊤).2 ⟨((isNConnective_coe_iff f _).1 (hn 0)).1, fun k _ ↦
    ((isNConnective_coe_iff f _).1 (hn (k + 1))).2 k (WithTop.coe_lt_coe.2 k.lt_succ_self)⟩

end HigherAlgebra.Limits
