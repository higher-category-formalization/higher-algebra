module

public import HigherAlgebra.DoldKan.Normalization

/-!
# The differential of a normalization and the last face

Let `L` be a normalization of a simplicial object `X` of a preadditive category. The inclusion
`i : L.X (n + 1) ⟶ X _⦋n + 1⦌` is a common kernel of the faces `d_1, …, d_{n + 1}`, and the
differential of `L` is the restriction of `d_0`. We change `i` by degenerate simplices to a map `t`
which is killed by the faces `d_0, …, d_n`. The remaining face `d_{n + 1}` then gives the
differential up to the sign `(-1) ^ (n + 1)` (`Normalization.exists_lastFace`).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : SimplicialObject C}

/-- There is an endomorphism of `X _⦋n + 1⦌` which is killed by the first `k` faces, where
`k ≤ n + 1`, and which is the identity modulo the images of the degeneracies. -/
private theorem exists_lowFaces (X : SimplicialObject C) (n k : ℕ) (hk : k ≤ n + 1) :
    ∃ p : X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌, (∀ i : Fin (n + 2), i.val < k → p ≫ X.δ i = 0) ∧
      ∀ {Z : C} (g : X _⦋n + 1⦌ ⟶ Z), (∀ j : Fin (n + 1), X.σ j ≫ g = 0) → p ≫ g = g := by
  induction k with
  | zero => exact ⟨𝟙 _, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun g _ ↦ Category.id_comp _⟩
  | succ k ih =>
    obtain ⟨p, h₁, h₂⟩ := ih (by omega)
    let c : Fin (n + 1) := ⟨k, by omega⟩
    refine ⟨p ≫ (𝟙 _ - X.δ c.castSucc ≫ X.σ c), fun i hi ↦ ?_, fun g hg ↦ ?_⟩
    · obtain hik | hik := (Nat.lt_succ_iff.1 hi).eq_or_lt
      · obtain rfl : i = c.castSucc := Fin.ext hik
        rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc,
          SimplicialObject.δ_comp_σ_self, Category.comp_id, sub_self, comp_zero]
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let j : Fin (n + 1) := ⟨k - 1, by omega⟩
        obtain hj : c = j.succ := Fin.ext (by dsimp [c, j]; omega)
        obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.castSucc := ⟨⟨i.val, by omega⟩, rfl⟩
        have hij : i ≤ j.castSucc := by
          change i.val ≤ k - 1
          exact Nat.le_sub_one_of_lt hik
        have e : X.δ j.succ.castSucc ≫ X.δ i = X.δ i.castSucc ≫ X.δ j.castSucc := by
          rw [← Fin.succ_castSucc]
          exact SimplicialObject.δ_comp_δ X hij
        rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, h₁ _ hik,
          zero_sub, neg_eq_zero, Category.assoc, hj, SimplicialObject.δ_comp_σ_of_le X hij,
          reassoc_of% e, reassoc_of% h₁ _ hik, zero_comp]
    · rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hg, comp_zero,
        sub_zero, h₂ g hg]

/-- On a map which is killed by all faces except the last one, the differential of the alternating
face map complex is the last face, up to a sign. -/
theorem comp_d_eq_comp_δ_last {n : ℕ} {Z : C} (φ : Z ⟶ X _⦋n + 1⦌)
    (h : ∀ i, i ≠ Fin.last _ → φ ≫ X.δ i = 0) :
    φ ≫ K[X].d (n + 1) n = (-1 : ℤ) ^ (n + 1) • φ ≫ X.δ (Fin.last _) := by
  rw [AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum,
    Finset.sum_eq_single (Fin.last _), Preadditive.comp_zsmul, Fin.val_last]
  · exact fun i _ hi ↦ by rw [Preadditive.comp_zsmul, h i hi, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The projection `r` of a normalization has a right inverse in degree `n + 1` which is killed by
all faces except the last one. The last face of it gives the differential up to a sign. -/
theorem Normalization.exists_lastFace {L : ChainComplex C ℕ} (s : Normalization X L) (n : ℕ) :
    ∃ t : L.X (n + 1) ⟶ X _⦋n + 1⦌, t ≫ s.r.f (n + 1) = 𝟙 _ ∧
      (∀ i, i ≠ Fin.last _ → t ≫ X.δ i = 0) ∧
      t ≫ X.δ (Fin.last _) ≫ s.r.f n = (-1 : ℤ) ^ (n + 1) • L.d (n + 1) n := by
  obtain ⟨p, h₁, h₂⟩ := exists_lowFaces X n (n + 1) le_rfl
  have hr : (s.i.f (n + 1) ≫ p) ≫ s.r.f (n + 1) = 𝟙 _ := by
    rw [Category.assoc, h₂ _ (s.σ_r_f n)]
    exact s.i_f_r_f _
  have hδ (i : Fin (n + 2)) (hi : i ≠ Fin.last _) : (s.i.f (n + 1) ≫ p) ≫ X.δ i = 0 := by
    rw [Category.assoc, h₁ i (Fin.val_lt_last hi), comp_zero]
  refine ⟨s.i.f (n + 1) ≫ p, hr, hδ, ?_⟩
  have h : (s.i.f (n + 1) ≫ p) ≫ K[X].d (n + 1) n ≫ s.r.f n = L.d (n + 1) n := by
    rw [← s.r.comm, ← Category.assoc, hr, Category.id_comp]
  rw [← h, ← Category.assoc _ (K[X].d (n + 1) n), comp_d_eq_comp_δ_last _ hδ,
    Preadditive.zsmul_comp, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp only [Category.assoc]

end HigherAlgebra.DoldKan
