module

public import HigherAlgebra.Combinatorics.PermutationSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Signed sums over flags of finite sets

Let `A` be a finite set and let `e` list `m` elements. The flag `flag A e` is the increasing chain
of the `m + 1` sets `A ∪ {e 0, …, e (r - 1)}`. If the elements are distinct and not in `A`, then the
strictly increasing chains of length `m` from `A` to `A ∪ {e 0, …, e (m - 1)}` are the flags of the
`m!` rearrangements of `e`. They are the simplices of highest dimension in the nerve of a cube.

For a function `g` on chains with values in an abelian group, `signedFlagSum g A e` is the sum of
the values of `g` at these flags, with the signs of the permutations. It is the value of `g` at the
fundamental chain of the cube. For a function `g` on chains of length `m`, `faceSum g` is the
function on chains of length `m + 1` that takes the alternating sum over the faces. The main result
`signedFlagSum_faceSum` computes the signed sum of `faceSum g`. The faces of the cube contribute, on
which one element is always absent or always present.
-/

@[expose] public section

open Finset Equiv

namespace HigherAlgebra

variable {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M] {m : ℕ}

section Flag

/-- The chain of the sets `A ∪ {e 0, …, e (r - 1)}`. -/
def flag (A : Finset ι) (e : Fin m → ι) (r : Fin (m + 1)) : Finset ι :=
  A ∪ image e {l : Fin m | l.castSucc < r}

variable {A : Finset ι} {e : Fin m → ι}

/-- The elements of the sets of a flag. -/
theorem mem_flag {r : Fin (m + 1)} {x : ι} :
    x ∈ flag A e r ↔ x ∈ A ∨ ∃ l : Fin m, l.castSucc < r ∧ e l = x := by
  simp [flag]

variable (A e) in
/-- A flag is increasing. -/
theorem monotone_flag : Monotone (flag A e) := by
  intro r s h x hx
  rw [mem_flag] at hx ⊢
  exact hx.imp_right fun ⟨l, h1, h2⟩ => ⟨l, h1.trans_le h, h2⟩

variable (A e) in
/-- The first set of a flag. -/
@[simp] theorem flag_zero : flag A e 0 = A := by
  ext; simp [mem_flag]

variable (A e) in
/-- The last set of a flag. -/
@[simp] theorem flag_last : flag A e (Fin.last m) = A ∪ univ.image e := by
  ext; simp [mem_flag, Fin.castSucc_lt_last]

variable (A e) in
/-- Rearrangements do not change the last set of a flag. -/
theorem flag_perm_last (σ : Perm (Fin m)) :
    flag A (fun l => e (σ l)) (Fin.last m) = A ∪ univ.image e := by
  rw [flag_last]
  congr 1
  ext x
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨l, h⟩ => ⟨_, h⟩, fun ⟨l, h⟩ => ⟨σ.symm l, by simpa using h⟩⟩

/-- The flag of distinct elements that are not in `A` is strictly increasing. -/
theorem strictMono_flag (he : Function.Injective e) (hA : ∀ l, e l ∉ A) :
    StrictMono (flag A e) := by
  refine Fin.strictMono_iff_lt_succ.2 fun j =>
    lt_of_le_of_ne (monotone_flag A e (Fin.castSucc_le_succ j)) fun h => ?_
  have h1 : e j ∈ flag A e j.succ := mem_flag.2 (Or.inr ⟨j, Fin.castSucc_lt_succ, rfl⟩)
  rw [← h, mem_flag] at h1
  obtain ⟨l, h2, h3⟩ := h1.resolve_left (hA j)
  exact h2.ne (congrArg _ (he h3))

/-- A flag has two equal sets if one of the elements lies in `A`. -/
theorem not_injective_flag {l : Fin m} (h : e l ∈ A) : ¬ Function.Injective (flag A e) := by
  refine fun hi => (Fin.castSucc_lt_succ (i := l)).ne (hi ?_)
  ext x
  simp only [mem_flag, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
  grind

/-- The image of a flag is the flag of the images. -/
theorem image_flag {κ : Type*} [DecidableEq κ] (α : ι → κ) (A : Finset ι) (e : Fin m → ι) :
    (fun r => (flag A e r).image α) = flag (A.image α) (fun l => α (e l)) := by
  funext r
  rw [flag, image_union, image_image]
  rfl

/-- Different rearrangements of distinct elements outside of `A` have different flags. -/
theorem injective_flag_perm (he : Function.Injective e) (hA : ∀ l, e l ∉ A) :
    Function.Injective fun σ : Perm (Fin m) => flag A fun l => e (σ l) := by
  intro σ σ' h
  have mem (σ : Perm (Fin m)) (l : Fin m) (r : Fin (m + 1)) :
      e l ∈ flag A (fun l => e (σ l)) r ↔ (σ.symm l).castSucc < r := by
    rw [mem_flag, or_iff_right (hA l)]
    exact ⟨fun ⟨j, h, h'⟩ => by rwa [← he h', symm_apply_apply], fun h => ⟨_, h, by simp⟩⟩
  refine Equiv.symm_bijective.1 (Equiv.ext fun l => ?_)
  have h1 (r : Fin (m + 1)) : (σ.symm l).castSucc < r ↔ (σ'.symm l).castSucc < r := by
    rw [← mem σ, ← mem σ']
    exact iff_of_eq (congrArg (e l ∈ ·) (congrFun h r))
  have h2 := (h1 (σ'.symm l).succ).2 Fin.castSucc_lt_succ
  have h3 := (h1 (σ.symm l).succ).1 Fin.castSucc_lt_succ
  rw [Fin.castSucc_lt_succ_iff] at h2 h3
  exact le_antisymm h2 h3

/-- A strictly increasing chain of length `m` from `A` to `A ∪ {e 0, …, e (m - 1)}` is the flag of a
rearrangement of `e`. -/
theorem exists_flag_perm_eq {S : Fin (m + 1) → Finset ι} (hS : StrictMono S) (h0 : S 0 = A)
    (h1 : S (Fin.last m) = A ∪ univ.image e) :
    ∃ σ : Perm (Fin m), flag A (fun l => e (σ l)) = S := by
  have hc : StrictMono fun r => #(S r) := fun r s h => card_lt_card (hS h)
  have hlo (r : Fin (m + 1)) : #A + r ≤ #(S r) := by
    induction r using Fin.induction with
    | zero => simp [h0]
    | succ r ih =>
      have := hc (Fin.castSucc_lt_succ (i := r))
      simp only [Fin.val_castSucc, Fin.val_succ] at this ih ⊢
      lia
  have hhi (r : Fin (m + 1)) : #(S r) ≤ #A + r := by
    induction r using Fin.reverseInduction with
    | last =>
      rw [h1]
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
      simp
    | cast r ih =>
      have := hc (Fin.castSucc_lt_succ (i := r))
      simp only [Fin.val_castSucc, Fin.val_succ] at this ih ⊢
      lia
  have step (j : Fin m) : ∃ l, e l ∉ S j.castSucc ∧ S j.succ = insert (e l) (S j.castSucc) := by
    have hle := hS.monotone (Fin.castSucc_le_succ j)
    obtain ⟨x, hx⟩ := card_eq_one.1 (show #(S j.succ \ S j.castSucc) = 1 by
      have h2 := hlo j.succ; have h3 := hhi j.succ
      have h4 := hlo j.castSucc; have h5 := hhi j.castSucc
      simp only [Fin.val_castSucc, Fin.val_succ] at h2 h3 h4 h5
      rw [card_sdiff_of_subset hle]
      lia)
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 (hx ▸ mem_singleton_self x)
    have hx3 : x ∈ A ∪ univ.image e := h1 ▸ hS.monotone (Fin.le_last _) hx1
    obtain ⟨l, -, rfl⟩ := mem_image.1 ((mem_union.1 hx3).resolve_left fun h =>
      hx2 (hS.monotone (Fin.zero_le _) (h0 ▸ h)))
    exact ⟨l, hx2, by rw [insert_eq, ← hx, sdiff_union_of_subset hle]⟩
  choose f hf hf' using step
  have hlt (j j' : Fin m) (h : j < j') : f j ≠ f j' := fun h' => hf j' <| by
    rw [← h']
    exact hS.monotone (Fin.succ_le_castSucc_iff.2 h) (by rw [hf']; exact mem_insert_self _ _)
  have hinj : Function.Injective f := fun j j' h => by
    rcases lt_trichotomy j j' with h' | h' | h'
    exacts [(hlt _ _ h' h).elim, h', (hlt _ _ h' h.symm).elim]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext fun r => ?_⟩
  induction r using Fin.induction with
  | zero => rw [flag_zero, h0]
  | succ r ih =>
    rw [hf', ← ih]
    ext x
    simp only [mem_insert, mem_flag, Equiv.ofBijective_apply, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_lt_succ_iff, le_iff_lt_or_eq]
    grind

end Flag

section Faces

variable (A : Finset ι) (e : Fin (m + 1) → ι)

/-- The last face of a flag omits the last element of the list. -/
theorem flag_comp_last_succAbove :
    flag A e ∘ (Fin.last (m + 1)).succAbove = flag A fun l => e l.castSucc := by
  funext r
  ext x
  simp only [Function.comp, mem_flag, Fin.succAbove_last, Fin.castSucc_lt_castSucc_iff]
  exact or_congr_right ⟨fun ⟨l, h, h'⟩ => ⟨⟨l, by grind⟩, by grind, h'⟩,
    fun ⟨l, h, h'⟩ => ⟨_, h, h'⟩⟩

/-- The first face of a flag has the first element of the list in all its sets. -/
theorem flag_comp_zero_succAbove :
    flag A e ∘ (0 : Fin (m + 2)).succAbove = flag (insert (e 0) A) fun l => e l.succ := by
  funext r
  ext x
  simp only [Function.comp, mem_flag, Fin.succAbove_zero, mem_insert, Fin.exists_fin_succ,
    Fin.castSucc_zero, Fin.succ_pos, true_and, Fin.castSucc_succ, Fin.succ_lt_succ_iff]
  grind

/-- An inner face of a flag does not change if two adjacent elements are exchanged. -/
theorem flag_swap_comp_succAbove (t : Fin m) :
    flag A (fun l => e (swap t.castSucc t.succ l)) ∘ t.castSucc.succ.succAbove =
      flag A e ∘ t.castSucc.succ.succAbove := by
  funext r
  ext x
  have hr : (t.castSucc.succ.succAbove r : ℕ) ≠ t + 1 := fun h =>
    Fin.succAbove_ne t.castSucc.succ r (Fin.ext (by simpa using h))
  have key (l : Fin (m + 1)) (h : l.castSucc < t.castSucc.succ.succAbove r) :
      (swap t.castSucc t.succ l).castSucc < t.castSucc.succ.succAbove r := by
    rw [Fin.lt_def] at h ⊢
    simp only [swap_apply_def, Fin.val_castSucc]
    split_ifs <;> simp_all <;> lia
  simp only [Function.comp, mem_flag]
  exact or_congr_right ⟨fun ⟨l, h, h'⟩ => ⟨_, key l h, h'⟩,
    fun ⟨l, h, h'⟩ => ⟨_, key l h, by simpa using h'⟩⟩

end Faces

section FaceSum

variable {α : Type*}

/-- The alternating sum of the values of `g` at the faces of a chain. -/
def faceSum (g : (Fin (m + 1) → α) → M) (x : Fin (m + 2) → α) : M :=
  ∑ t : Fin (m + 2), (-1 : ℤ) ^ (t : ℕ) • g (x ∘ t.succAbove)

/-- Homomorphisms commute with alternating sums over the faces. -/
theorem map_faceSum {N : Type*} [AddCommGroup N] (φ : M →+ N) (g : (Fin (m + 1) → α) → M)
    (x : Fin (m + 2) → α) : φ (faceSum g x) = faceSum (fun y => φ (g y)) x := by
  simp only [faceSum, map_sum, map_zsmul]

/-- The iterated alternating sum over the faces is zero. -/
theorem faceSum_faceSum (g : (Fin (m + 1) → α) → M) : faceSum (faceSum g) = 0 := by
  funext x
  simp only [faceSum, smul_sum, ← Fintype.sum_prod_type', Pi.zero_apply]
  refine sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) (fun p _ => ?_)
    (fun p _ _ h => Fin.succAbove_ne _ _ (congrArg Prod.fst h)) (fun _ _ => mem_univ _)
    fun p _ => ?_
  · have h1 : x ∘ (p.1.succAbove p.2).succAbove ∘ (p.2.predAbove p.1).succAbove =
        x ∘ p.1.succAbove ∘ p.2.succAbove :=
      funext fun r => congrArg x (Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 r)
    rw [Function.comp_assoc, Function.comp_assoc, h1, ← mul_smul, ← mul_smul, ← add_smul,
      ← pow_add, ← pow_add]
    have h2 : ((p.1.succAbove p.2 : Fin (m + 3)) + (p.2.predAbove p.1 : Fin (m + 2)) + 1 : ℕ) =
        p.1 + p.2 ∨ ((p.1.succAbove p.2 : Fin (m + 3)) + (p.2.predAbove p.1 : Fin (m + 2)) : ℕ) =
        p.1 + p.2 + 1 := by
      rcases lt_or_ge p.2.castSucc p.1 with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc, Fin.val_pred] at h ⊢
        lia
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp only [Fin.val_succ, Fin.coe_castPred]
        lia
    rcases h2 with h2 | h2
    · rw [← h2, pow_succ]; simp
    · rw [h2, pow_succ]; simp
  · refine Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)

end FaceSum

section SignedFlagSum

/-- The sum of the values of `g` at the flags of the rearrangements of `e`, with the signs of the
permutations. -/
def signedFlagSum (g : (Fin (m + 1) → Finset ι) → M) (A : Finset ι) (e : Fin m → ι) : M :=
  ∑ σ : Perm (Fin m), (Perm.sign σ : ℤ) • g (flag A fun l => e (σ l))

/-- Homomorphisms commute with signed sums. -/
theorem map_signedFlagSum {N : Type*} [AddCommGroup N] (φ : M →+ N)
    (g : (Fin (m + 1) → Finset ι) → M) (A : Finset ι) (e : Fin m → ι) :
    φ (signedFlagSum g A e) = signedFlagSum (fun x => φ (g x)) A e := by
  simp only [signedFlagSum, map_sum, map_zsmul]

variable (A : Finset ι)

/-- The signed sum for the empty list. -/
theorem signedFlagSum_zero (g : (Fin 1 → Finset ι) → M) (e : Fin 0 → ι) :
    signedFlagSum g A e = g fun _ => A := by
  rw [signedFlagSum, Fintype.sum_eq_single 1 fun σ hσ => (hσ (Subsingleton.elim _ _)).elim,
    Perm.sign_one, Units.val_one, one_smul]
  exact congrArg g (funext fun r => by rw [Subsingleton.elim (α := Fin 1) r 0, flag_zero])

/-- The signed sum for a list with one element. -/
theorem signedFlagSum_one (g : (Fin 2 → Finset ι) → M) (e : Fin 1 → ι) :
    signedFlagSum g A e = g (flag A e) := by
  rw [signedFlagSum, Fintype.sum_eq_single 1 fun σ hσ => (hσ (Subsingleton.elim _ _)).elim,
    Perm.sign_one, Units.val_one, one_smul]
  rfl

/-- The signed sum depends only on the values at the flags. -/
theorem signedFlagSum_congr {g g' : (Fin (m + 1) → Finset ι) → M} {e : Fin m → ι}
    (h : ∀ σ : Perm (Fin m), g (flag A fun l => e (σ l)) = g' (flag A fun l => e (σ l))) :
    signedFlagSum g A e = signedFlagSum g' A e :=
  sum_congr rfl fun σ _ => by rw [h]

/-- The signed sum is zero if `g` is zero on chains with two equal sets, and if an element of the
list is repeated or lies in `A`. -/
theorem signedFlagSum_eq_zero {g : (Fin (m + 1) → Finset ι) → M}
    (hg : ∀ x, ¬ Function.Injective x → g x = 0) {e : Fin m → ι}
    (h : (∃ l, e l ∈ A) ∨ ¬ Function.Injective e) : signedFlagSum g A e = 0 := by
  rcases h with ⟨l, h⟩ | h
  · refine Fintype.sum_eq_zero _ fun σ => ?_
    rw [hg _ (not_injective_flag (l := σ.symm l) (by simpa using h)), smul_zero]
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h1, h2⟩ := h
    refine PermutationSum.sum_eq_zero_of_mul_left (fun σ => g (flag A fun l => e (σ l))) h2
      fun σ => congrArg (fun e => g (flag A e)) (funext fun l => ?_)
    rw [Perm.mul_apply, swap_apply_def]
    split_ifs with h3 h4
    exacts [by rw [h3, h1], by rw [h4, h1], rfl]

variable (g : (Fin (m + 1) → Finset ι) → M) (e : Fin (m + 1) → ι)

private theorem sum_inner_face (t : Fin m) : ∑ σ : Perm (Fin (m + 1)), (Perm.sign σ : ℤ) •
    g (flag A (fun l => e (σ l)) ∘ t.castSucc.succ.succAbove) = 0 :=
  PermutationSum.sum_eq_zero_of_mul_right
    (fun σ => g (flag A (fun l => e (σ l)) ∘ t.castSucc.succ.succAbove))
    (Fin.castSucc_lt_succ (i := t)).ne
    fun σ => congrArg g (flag_swap_comp_succAbove A (fun l => e (σ l)) t)

/-- The signed sum of `faceSum g` is the sum of the signed sums of `g` over the faces of the
cube. -/
theorem signedFlagSum_faceSum : signedFlagSum (faceSum g) A e =
    ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
      (signedFlagSum g A (fun l => e (j.succAbove l)) -
        signedFlagSum g (insert (e j) A) (fun l => e (j.succAbove l))) := by
  have h1 : signedFlagSum (faceSum g) A e = ∑ t : Fin (m + 2), (-1 : ℤ) ^ (t : ℕ) •
      ∑ σ : Perm (Fin (m + 1)), (Perm.sign σ : ℤ) •
        g (flag A (fun l => e (σ l)) ∘ t.succAbove) := by
    simp only [signedFlagSum, faceSum, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun σ _ => smul_comm _ _ _
  have h2 : ∑ t : Fin m, (-1 : ℤ) ^ (t.castSucc.succ : ℕ) • ∑ σ : Perm (Fin (m + 1)),
      (Perm.sign σ : ℤ) • g (flag A (fun l => e (σ l)) ∘ t.castSucc.succ.succAbove) = 0 :=
    Fintype.sum_eq_zero _ fun t => by rw [sum_inner_face, smul_zero]
  have h3 := PermutationSum.sum_first fun j f => g (flag (insert (e j) A) fun l => e (f l))
  have h4 := PermutationSum.sum_last fun f => g (flag A fun l => e (f l))
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_castSucc, h2, zero_add, Fin.succ_last]
  simp only [flag_comp_zero_succAbove, flag_comp_last_succAbove]
  rw [h3, h4, smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change _ • _ • signedFlagSum g (insert (e j) A) (fun l => e (j.succAbove l)) +
    _ • _ • signedFlagSum g A (fun l => e (j.succAbove l)) = _
  have h5 : (-1 : ℤ) ^ (m + 1) * (-1) ^ ((j : ℕ) + m) = (-1) ^ ((j : ℕ) + 1) := by
    rw [← pow_add, show m + 1 + ((j : ℕ) + m) = (j : ℕ) + 1 + 2 * m by lia, pow_add _ _ (2 * m),
      pow_mul]
    simp
  rw [← mul_smul, ← mul_smul, Fin.val_last, h5, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
  simp [pow_succ]

end SignedFlagSum

end HigherAlgebra
