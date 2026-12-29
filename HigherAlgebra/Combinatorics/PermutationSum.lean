module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Signed sums over the permutations of a finite ordinal

A sum over the permutations `σ` of `Fin (m + 1)` with the signs of `σ` can be ordered by the value
of `σ` at one place. We prove the formulas for the first place, for the last place and for the place
at which `σ` has the value `0`. In each case the other values form a permutation of `Fin m`, and the
sign changes by a power of `-1`.

A signed sum is zero if a transposition does not change its terms. If only the permutations that
preserve the first `p` of `p + q` elements contribute, then the sum is a double sum over the
permutations of `Fin p` and of `Fin q`.
-/

@[expose] public section

open Finset Equiv

namespace HigherAlgebra.PermutationSum

variable {M : Type*} [AddCommGroup M] {m : ℕ}

/-- `Equiv.Perm.decomposeFin'Symm`, also for `m = 0`. -/
private noncomputable def insertZero : ∀ {m : ℕ}, Fin (m + 1) → Perm (Fin m) → Perm (Fin (m + 1))
  | 0, _, _ => 1
  | _ + 1, j, σ => Perm.decomposeFin'Symm j σ

private theorem insertZero_zero (j : Fin (m + 1)) (σ : Perm (Fin m)) : insertZero j σ 0 = j := by
  cases m with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ m => rfl

private theorem insertZero_succ (j : Fin (m + 1)) (σ : Perm (Fin m)) (l : Fin m) :
    insertZero j σ l.succ = j.succAbove (σ l) := by
  cases m with
  | zero => exact l.elim0
  | succ m => rfl

private theorem sum_eq_sum_insertZero (g : Perm (Fin (m + 1)) → M) :
    ∑ σ, (Perm.sign σ : ℤ) • g σ =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • ∑ σ, (Perm.sign σ : ℤ) • g (insertZero j σ) := by
  cases m with
  | zero =>
    have : Subsingleton (Perm (Fin (0 + 1))) := inferInstanceAs (Subsingleton (Perm (Fin 1)))
    rw [Fintype.sum_eq_single 1 fun σ hσ => (hσ (Subsingleton.elim _ _)).elim]
    simp [insertZero]
  | succ m =>
    rw [← (Perm.decomposeFin'Symm_uncurry_bijective m).sum_comp, Fintype.sum_prod_type]
    simp [insertZero, mul_smul, smul_sum]

/-- A signed sum, ordered by the value at the first place. -/
theorem sum_first (g : Fin (m + 1) → (Fin m → Fin (m + 1)) → M) :
    ∑ σ : Perm (Fin (m + 1)), (Perm.sign σ : ℤ) • g (σ 0) (fun l => σ l.succ) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ σ : Perm (Fin m), (Perm.sign σ : ℤ) • g j (fun l => j.succAbove (σ l)) := by
  rw [sum_eq_sum_insertZero fun σ => g (σ 0) fun l => σ l.succ]
  simp only [insertZero_zero, insertZero_succ]

/-- A signed sum of terms that do not depend on the last value, ordered by this value. -/
theorem sum_last (g : (Fin m → Fin (m + 1)) → M) :
    ∑ σ : Perm (Fin (m + 1)), (Perm.sign σ : ℤ) • g (fun l => σ l.castSucc) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + m) •
        ∑ σ : Perm (Fin m), (Perm.sign σ : ℤ) • g (fun l => j.succAbove (σ l)) := by
  rw [← (Group.mulRight_bijective (finRotate (m + 1))).sum_comp]
  have h (σ : Perm (Fin (m + 1))) : (Perm.sign (σ * finRotate (m + 1)) : ℤ) •
      g (fun l => (σ * finRotate (m + 1)) l.castSucc) =
      (-1 : ℤ) ^ m • ((Perm.sign σ : ℤ) • g (fun l => σ l.succ)) := by
    rw [Perm.sign_mul, sign_finRotate, ← mul_smul, mul_comm]
    congr 1
    simp
  simp only [h]
  rw [← smul_sum, sum_first fun _ => g, smul_sum]
  simp only [← mul_smul, pow_add, mul_comm]

/-- The permutation that sends `i` to `0` and is `σ`, followed by the successor map, on the other
elements. -/
@[no_expose] noncomputable def insertAt (i : Fin (m + 1)) (σ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  (insertZero i σ⁻¹)⁻¹

/-- The value of `insertAt i σ` at `i`. -/
@[simp] theorem insertAt_self (i : Fin (m + 1)) (σ : Perm (Fin m)) : insertAt i σ i = 0 := by
  rw [insertAt, Perm.inv_eq_iff_eq, insertZero_zero]

/-- The value of `insertAt i σ` at the other elements. -/
@[simp] theorem insertAt_succAbove (i : Fin (m + 1)) (σ : Perm (Fin m)) (l : Fin m) :
    insertAt i σ (i.succAbove l) = (σ l).succ := by
  rw [insertAt, Perm.inv_eq_iff_eq, insertZero_succ]
  simp

/-- A signed sum, ordered by the place at which the value is `0`. -/
theorem sum_insertAt (g : Perm (Fin (m + 1)) → M) :
    ∑ σ, (Perm.sign σ : ℤ) • g σ =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • ∑ σ, (Perm.sign σ : ℤ) • g (insertAt i σ) := by
  have h {l : ℕ} (f : Perm (Fin l) → M) :
      ∑ σ, (Perm.sign σ : ℤ) • f σ = ∑ σ, (Perm.sign σ : ℤ) • f σ⁻¹ := by
    rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin l)))]
    simp
  rw [h, sum_eq_sum_insertZero]
  refine sum_congr rfl fun i _ => ?_
  rw [h]
  rfl

/-- A signed sum is zero if its terms do not change after multiplication with a transposition on the
right. -/
theorem sum_eq_zero_of_mul_right (g : Perm (Fin m) → M) {i j : Fin m} (hij : i ≠ j)
    (h : ∀ σ, g (σ * swap i j) = g σ) : ∑ σ, (Perm.sign σ : ℤ) • g σ = 0 := by
  refine sum_involution (fun σ _ => σ * swap i j) (fun σ _ => ?_) (fun σ _ _ e => ?_)
    (fun σ _ => mem_univ _) (fun σ _ => by simp [mul_assoc])
  · rw [h, Perm.sign_mul, Perm.sign_swap hij]
    simp
  · exact hij (swap_eq_one_iff.1 (mul_left_cancel (e.trans (mul_one σ).symm)))

/-- A signed sum is zero if its terms do not change after multiplication with a transposition on the
left. -/
theorem sum_eq_zero_of_mul_left (g : Perm (Fin m) → M) {i j : Fin m} (hij : i ≠ j)
    (h : ∀ σ, g (swap i j * σ) = g σ) : ∑ σ, (Perm.sign σ : ℤ) • g σ = 0 := by
  refine sum_involution (fun σ _ => swap i j * σ) (fun σ _ => ?_) (fun σ _ _ e => ?_)
    (fun σ _ => mem_univ _) (fun σ _ => by simp [← mul_assoc])
  · rw [h, Perm.sign_mul, Perm.sign_swap hij]
    simp
  · exact hij (swap_eq_one_iff.1 (mul_right_cancel (e.trans (one_mul σ).symm)))

section Block

variable {p q : ℕ}

/-- The permutation of `Fin (p + q)` that is `σ` on the first `p` elements and `ρ` on the last `q`
elements. -/
def block (σ : Perm (Fin p)) (ρ : Perm (Fin q)) : Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr σ ρ)

/-- The values of `block σ ρ` at the first elements. -/
@[simp] theorem block_castAdd (σ : Perm (Fin p)) (ρ : Perm (Fin q)) (l : Fin p) :
    block σ ρ (Fin.castAdd q l) = Fin.castAdd q (σ l) := by
  simp [block, Equiv.permCongr_apply]

/-- The values of `block σ ρ` at the last elements. -/
@[simp] theorem block_natAdd (σ : Perm (Fin p)) (ρ : Perm (Fin q)) (l : Fin q) :
    block σ ρ (Fin.natAdd p l) = Fin.natAdd p (ρ l) := by
  simp [block, Equiv.permCongr_apply]

private theorem exists_block (σ : Perm (Fin (p + q)))
    (h : ∀ l : Fin p, (σ (Fin.castAdd q l) : ℕ) < p) : ∃ a b, block a b = σ := by
  have h1 : finSumFinEquiv.symm.permCongr σ ∈ (Perm.sumCongrHom (Fin p) (Fin q)).range := by
    apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨l, rfl⟩
    refine ⟨⟨_, h l⟩, ?_⟩
    rw [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, Equiv.eq_symm_apply]
    rfl
  obtain ⟨⟨a, b⟩, e⟩ := h1
  refine ⟨a, b, ?_⟩
  rw [block, show Perm.sumCongr a b = finSumFinEquiv.symm.permCongr σ from e]
  ext l
  simp [Equiv.permCongr_apply]

/-- If only the permutations that preserve the first `p` elements contribute to a signed sum, then
it is a sum over pairs of permutations. -/
theorem sum_block (g : Perm (Fin (p + q)) → M)
    (h : ∀ σ : Perm (Fin (p + q)), (¬ ∀ l : Fin p, (σ (Fin.castAdd q l) : ℕ) < p) → g σ = 0) :
    ∑ σ : Perm (Fin (p + q)), (Perm.sign σ : ℤ) • g σ =
      ∑ σ : Perm (Fin p), ∑ ρ : Perm (Fin q),
        ((Perm.sign σ : ℤ) * (Perm.sign ρ : ℤ)) • g (block σ ρ) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun x : Perm (Fin p) × Perm (Fin q) => block x.1 x.2)
    ?_ _ _ (fun σ hσ => ?_) fun ⟨σ, ρ⟩ => by simp [block]).symm
  · rintro ⟨σ, ρ⟩ ⟨σ', ρ'⟩ e
    refine Prod.ext (Equiv.ext fun l => ?_) (Equiv.ext fun l => ?_)
    · simpa using Equiv.congr_fun e (Fin.castAdd q l)
    · simpa using Equiv.congr_fun e (Fin.natAdd p l)
  · rw [h σ fun hl => hσ ?_, smul_zero]
    obtain ⟨a, b, e⟩ := exists_block σ hl
    exact ⟨(a, b), e⟩

end Block

end HigherAlgebra.PermutationSum
