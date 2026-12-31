module

public import HigherAlgebra.DoldKan.ProductSimplexChains
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition

/-!
# Eilenberg–Zilber chains

The Eilenberg–Zilber chain of `p` and `k` is a chain of degree `p + k` on the product of `⦋p⦌` and
`⦋k⦌`. We define chains `ezChain s p k` of degree `s` by recursion on `s`: each one is the cone of
the total boundary of the previous ones. Only the chains with `s = p + k` have a meaning. We prove
the following statements for them.

* The boundary of an Eilenberg–Zilber chain is the total boundary (`boundary_ezChain`).
* If one of the two factors is mapped by a map that is not injective, then the image of the chain is
  degenerate (`map_ezChain_mem_left`, `map_ezChain_mem_right`).
* The path that goes first along `⦋p⦌` and then along `⦋k⦌` has coefficient `1`
  (`eval_ezChain`).

The Alexander–Whitney map followed by the Eilenberg–Zilber map gives the chain `cutChain m` in the
product of `⦋m⦌` with itself. We construct chains `diagonalHomotopy m` that connect it with the
diagonal simplex (`boundary_diagonalHomotopy_succ`), and we show that they are compatible with
degeneracies.
-/

@[expose] public section

open CategoryTheory Finset
open SSet.Augmented.StandardSimplex (shift)
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial

namespace HigherAlgebra.DoldKan.ProductChains

variable {p k p' k' m : ℕ}

private theorem hom_ext {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ j, (f.toOrderHom j : ℕ) = g.toOrderHom j) : f = g := by
  ext j : 3
  exact Fin.ext (h j)

section EZ

/-- The Eilenberg–Zilber chains. The chain `ezChain s p k` is only meaningful for `s = p + k`. -/
noncomputable def ezChain : ∀ s p k : ℕ, ProductChains p k s
  | 0, _, _ => Finsupp.single (SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0) 1
  | s + 1, p, k => cone (totalBoundary (ezChain s) p k)

private theorem boundary_ezChain_zero (h : p + k = 1) :
    boundary 0 (ezChain 1 p k) = totalBoundary (ezChain 0) p k := by
  have h₁ {p : ℕ} (φ : ⦋0⦌ ⟶ ⦋p⦌) :
      SimplexCategory.δ (1 : Fin 2) ≫ shift φ = SimplexCategory.const _ _ 0 := by
    ext l : 3
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have h₀ {p : ℕ} (φ : ⦋0⦌ ⟶ ⦋p⦌) : SimplexCategory.δ (0 : Fin 2) ≫ shift φ = φ := δ_zero_shift φ
  have key {p k : ℕ} (φ : ⦋0⦌ ⟶ ⦋p⦌) (ψ : ⦋0⦌ ⟶ ⦋k⦌) :
      boundary 0 (cone (Finsupp.single (φ, ψ) 1)) = Finsupp.single (φ, ψ) 1 -
        Finsupp.single (SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0) 1 := by
    rw [cone_single, boundary_single, Fin.sum_univ_two, h₀, h₀, h₁, h₁]
    simp [sub_eq_add_neg]
  have hs {B : Type} [AddCommGroup B] (f : Fin (0 + 2) → B) : ∑ i, f i = f 0 + f 1 :=
    Fin.sum_univ_two f
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ k = 1) ∨ (p = 1 ∧ k = 0) := by lia
  all_goals
    rw [ezChain, totalBoundary]
    simp only [leftBoundary, rightBoundary, ezChain, map_single, hs, _root_.map_add, map_zsmul,
      map_zero]
    rw [key, key]
    simp
    exact sub_eq_add_neg _ _

/-- The boundary of an Eilenberg–Zilber chain. -/
theorem boundary_ezChain (s : ℕ) (h : p + k = s + 1) :
    boundary s (ezChain (s + 1) p k) = totalBoundary (ezChain s) p k := by
  induction s generalizing p k with
  | zero => exact boundary_ezChain_zero h
  | succ s ih =>
    rw [ezChain, boundary_cone, boundary_totalBoundary, totalBoundary_congr
      (G' := totalBoundary (ezChain s)) fun p' k' h' => ih (by lia),
      totalBoundary_totalBoundary, map_zero, sub_zero]

private theorem σ_zero (i : Fin (p + 1)) : (SimplexCategory.σ i).toOrderHom 0 = 0 :=
  Fin.predAbove_right_zero (i := i)

private theorem exists_eq_succ {a b : ℕ} {γ : ⦋a⦌ ⟶ ⦋b⦌} (h : ¬ Function.Injective γ.toOrderHom) :
    ∃ a', a = a' + 1 := by
  cases a with
  | zero => exact (h fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
  | succ a => exact ⟨a, rfl⟩

private theorem map_ezChain_mem_left_of {s : ℕ}
    (H : ∀ {p k : ℕ}, p + 1 + k = s → ∀ i : Fin (p + 1),
      map (SimplexCategory.σ i) (𝟙 _) s (ezChain s (p + 1) k) ∈ degenerate p k s)
    (h : p + k = s) (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (ha : ¬ Function.Injective a.toOrderHom) :
    map a b s (ezChain s p k) ∈ degenerate p' k' s := by
  obtain ⟨p, rfl⟩ := exists_eq_succ ha
  obtain ⟨j, γ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective a ha
  have := map_mem_degenerate γ b (H h j)
  rwa [map_map, Category.id_comp] at this

private theorem map_ezChain_mem_right_of {s : ℕ}
    (H : ∀ {p k : ℕ}, p + (k + 1) = s → ∀ i : Fin (k + 1),
      map (𝟙 _) (SimplexCategory.σ i) s (ezChain s p (k + 1)) ∈ degenerate p k s)
    (h : p + k = s) (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (hb : ¬ Function.Injective b.toOrderHom) :
    map a b s (ezChain s p k) ∈ degenerate p' k' s := by
  obtain ⟨k, rfl⟩ := exists_eq_succ hb
  obtain ⟨j, γ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective b hb
  have := map_mem_degenerate a γ (H h j)
  rwa [map_map, Category.id_comp] at this

private theorem map_σ_ezChain_mem_left (s : ℕ) : ∀ {p k : ℕ}, p + 1 + k = s →
    ∀ i : Fin (p + 1), map (SimplexCategory.σ i) (𝟙 _) s (ezChain s (p + 1) k) ∈
      degenerate p k s := by
  induction s with
  | zero => intro p k h; lia
  | succ s ih =>
    intro p k h i
    rw [ezChain, map_cone _ _ (σ_zero i) rfl, totalBoundary, _root_.map_add, map_zsmul]
    refine cone_mem_degenerate (add_mem ?_ (zsmul_mem ?_ _))
    · simp only [leftBoundary, map_sum, map_zsmul, map_map]
      exact sum_δ_σ_mem i (fun γ => map γ (𝟙 _ ≫ 𝟙 _) s (ezChain s p k)) _ fun γ hγ =>
        map_ezChain_mem_left_of ih (by lia) _ _ hγ
    · match k with
      | 0 => simp only [rightBoundary, map_zero]; exact zero_mem _
      | k + 1 =>
        simp only [rightBoundary, map_sum, map_zsmul, map_map, Category.id_comp, Category.comp_id]
        refine sum_mem fun j _ => zsmul_mem ?_ _
        have := map_mem_degenerate (𝟙 _) (SimplexCategory.δ j) (ih (p := p) (k := k) (by lia) i)
        rwa [map_map, Category.id_comp, Category.comp_id] at this

private theorem map_σ_ezChain_mem_right (s : ℕ) : ∀ {p k : ℕ}, p + (k + 1) = s →
    ∀ i : Fin (k + 1), map (𝟙 _) (SimplexCategory.σ i) s (ezChain s p (k + 1)) ∈
      degenerate p k s := by
  induction s with
  | zero => intro p k h; lia
  | succ s ih =>
    intro p k h i
    rw [ezChain, map_cone _ _ rfl (σ_zero i), totalBoundary, _root_.map_add, map_zsmul]
    refine cone_mem_degenerate (add_mem ?_ (zsmul_mem ?_ _))
    · match p with
      | 0 => simp only [leftBoundary, map_zero]; exact zero_mem _
      | p + 1 =>
        simp only [leftBoundary, map_sum, map_zsmul, map_map, Category.id_comp, Category.comp_id]
        refine sum_mem fun j _ => zsmul_mem ?_ _
        have := map_mem_degenerate (SimplexCategory.δ j) (𝟙 _) (ih (p := p) (k := k) (by lia) i)
        rwa [map_map, Category.id_comp, Category.comp_id] at this
    · simp only [rightBoundary, map_sum, map_zsmul, map_map]
      exact sum_δ_σ_mem i (fun γ => map (𝟙 _ ≫ 𝟙 _) γ s (ezChain s p k)) _ fun γ hγ =>
        map_ezChain_mem_right_of ih (by lia) _ _ hγ

/-- The image of an Eilenberg–Zilber chain is degenerate if the map on the first factor is not
injective. -/
theorem map_ezChain_mem_left {s : ℕ} (h : p + k = s) (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌)
    (ha : ¬ Function.Injective a.toOrderHom) :
    map a b s (ezChain s p k) ∈ degenerate p' k' s :=
  map_ezChain_mem_left_of (map_σ_ezChain_mem_left s) h a b ha

/-- The image of an Eilenberg–Zilber chain is degenerate if the map on the second factor is not
injective. -/
theorem map_ezChain_mem_right {s : ℕ} (h : p + k = s) (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌)
    (hb : ¬ Function.Injective b.toOrderHom) :
    map a b s (ezChain s p k) ∈ degenerate p' k' s :=
  map_ezChain_mem_right_of (map_σ_ezChain_mem_right s) h a b hb

end EZ

section Staircase

/-- A simplex that goes first along `⦋p⦌` and then along `⦋k⦌`: the first component is the identity
on `0, …, p`, and the second component is `j ↦ j - p` on `p, …, s`. -/
def IsStaircase {s : ℕ} (x : ProductSimplex p k s) : Prop :=
  (∀ j : Fin (s + 1), (j : ℕ) ≤ p → (x.1.toOrderHom j : ℕ) = j) ∧
    ∀ j : Fin (s + 1), p ≤ (j : ℕ) → (x.2.toOrderHom j : ℕ) + p = j

private theorem shift_δ_succ_ne {s q : ℕ} (φ : ⦋s⦌ ⟶ ⦋q⦌) (i : Fin (q + 2)) (l : Fin (s + 1)) :
    ((shift (φ ≫ SimplexCategory.δ i)).toOrderHom l.succ : ℕ) ≠ i := fun h =>
  Fin.succAbove_ne i _ (Fin.ext h)

private theorem shift_δ_zero_succ {s q : ℕ} (φ : ⦋s⦌ ⟶ ⦋q⦌) (l : Fin (s + 1)) :
    ((shift (φ ≫ SimplexCategory.δ 0)).toOrderHom l.succ : ℕ) = φ.toOrderHom l + 1 := by
  change (Fin.succAbove 0 (φ.toOrderHom l) : ℕ) = _
  rw [Fin.succAbove_zero, Fin.val_succ]

private theorem isStaircase_shift_zero {s : ℕ} (x : ProductSimplex 0 k s) :
    IsStaircase (shift x.1, shift (x.2 ≫ SimplexCategory.δ 0)) ↔ IsStaircase x := by
  have h₁ {y : ProductSimplex 0 k s} (j : Fin (s + 1)) : (y.1.toOrderHom j : ℕ) = 0 := by
    have := (y.1.toOrderHom j).isLt; lia
  refine ⟨fun H => ⟨fun j hj => ?_, fun j _ => ?_⟩, fun H => ⟨fun j hj => ?_, fun j _ => ?_⟩⟩
  · rw [h₁]; lia
  · have := H.2 j.succ (Nat.zero_le _)
    rw [shift_δ_zero_succ, Fin.val_succ] at this
    lia
  · obtain rfl : j = 0 := Fin.ext (by simpa using hj)
    rfl
  · induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      have := H.2 j (Nat.zero_le _)
      rw [shift_δ_zero_succ, Fin.val_succ]
      lia

private theorem isStaircase_shift_succ {s : ℕ} (x : ProductSimplex p k s) :
    IsStaircase (shift (x.1 ≫ SimplexCategory.δ 0), shift x.2) ↔ IsStaircase x := by
  refine ⟨fun H => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun H => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have := H.1 j.succ (by rw [Fin.val_succ]; lia)
    rw [shift_δ_zero_succ, Fin.val_succ] at this
    lia
  · have : (x.2.toOrderHom j : ℕ) + (p + 1) = j + 1 := H.2 j.succ (by rw [Fin.val_succ]; lia)
    lia
  · induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      have := H.1 j (by rw [Fin.val_succ] at hj; lia)
      rw [shift_δ_zero_succ, Fin.val_succ, this]
  · induction j using Fin.cases with
    | zero => simp at hj
    | succ j =>
      have := H.2 j (by rw [Fin.val_succ] at hj; lia)
      change (x.2.toOrderHom j : ℕ) + (p + 1) = j + 1
      lia

/-- If `G` is `g` on the staircase and `0` on all other simplices, then the value of `G` at the
Eilenberg–Zilber chain is `g`. -/
theorem eval_ezChain {B : Type*} [AddCommGroup B] {s : ℕ} (h : p + k = s)
    (G : ProductSimplex p k s → B) (g : B) (h₁ : ∀ x, IsStaircase x → G x = g)
    (h₀ : ∀ x, ¬ IsStaircase x → G x = 0) : eval G (ezChain s p k) = g := by
  induction s generalizing p k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ k = 0 := by lia
    rw [ezChain, eval_single, one_smul]
    exact h₁ _ ⟨fun j _ => by have := j.isLt; exact (Nat.lt_one_iff.1 this).symm,
      fun j _ => by have := j.isLt; exact (Nat.lt_one_iff.1 this).symm⟩
  | succ s ih =>
    have hz {q r : ℕ} {G : ProductSimplex q r s → B} (hG : ∀ x, G x = 0) (z) : eval G z = 0 := by
      rw [show G = fun _ => 0 from funext hG, eval_zero]
    rw [ezChain, totalBoundary, eval_cone, _root_.map_add, map_zsmul]
    cases p with
    | zero =>
      obtain rfl : k = s + 1 := by lia
      simp only [leftBoundary, rightBoundary, pow_zero, one_smul, map_zero, zero_add, map_sum,
        map_zsmul, eval_map, Category.comp_id]
      rw [Fin.sum_univ_succ, sum_eq_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
      · exact ih (by lia) _ (fun x hx => h₁ _ ((isStaircase_shift_zero x).2 hx))
          fun x hx => h₀ _ fun H => hx ((isStaircase_shift_zero x).1 H)
      · intro i _
        rw [hz, smul_zero]
        exact fun y => h₀ _ fun H => shift_δ_succ_ne y.2 i.succ i (H.2 i.succ (Nat.zero_le _))
    | succ p =>
      have h₂ : eval (fun x => G (shift x.1, shift x.2)) (rightBoundary (ezChain s) (p + 1) k) =
          0 := by
        cases k with
        | zero => exact map_zero _
        | succ k =>
          simp only [rightBoundary, map_sum, map_zsmul, eval_map]
          refine sum_eq_zero fun i _ => ?_
          rw [hz, smul_zero]
          refine fun y => h₀ _ fun H => shift_δ_succ_ne y.2 i ⟨p + i, by lia⟩ ?_
          have := H.2 (Fin.succ ⟨p + i, by lia⟩) (by simp)
          dsimp only [Fin.val_succ] at this
          lia
      rw [h₂, smul_zero, add_zero]
      simp only [leftBoundary, map_sum, map_zsmul, eval_map, Category.comp_id]
      rw [Fin.sum_univ_succ, sum_eq_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
      · exact ih (by lia) _ (fun x hx => h₁ _ ((isStaircase_shift_succ x).2 hx))
          fun x hx => h₀ _ fun H => hx ((isStaircase_shift_succ x).1 H)
      · intro i _
        rw [hz, smul_zero]
        exact fun y => h₀ _ fun H => shift_δ_succ_ne y.1 i.succ ⟨i, by lia⟩
          (H.1 (Fin.succ ⟨i, by lia⟩) (by simp only [Fin.val_succ]; lia))

end Staircase

section Homotopy

/-- The chain of the Alexander–Whitney map followed by the Eilenberg–Zilber map. -/
noncomputable def cutChain (m : ℕ) : ProductChains m m m :=
  ∑ p : Fin (m + 1), map (front p) (back p) m (ezChain m p (m - p))

/-- The diagonal simplex. -/
noncomputable def diagonalChain (m : ℕ) : ProductChains m m m := Finsupp.single (𝟙 _, 𝟙 _) 1

/-- The alternating sum of the images under the diagonal faces. -/
noncomputable def diagonalBoundary (q m : ℕ) :
    ProductChains q q m →+ ProductChains (q + 1) (q + 1) m :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • map (SimplexCategory.δ i) (SimplexCategory.δ i) m

/-- The value of `diagonalBoundary`. -/
theorem diagonalBoundary_apply (q m : ℕ) (z : ProductChains q q m) :
    diagonalBoundary q m z = ∑ i : Fin (q + 2),
      (-1 : ℤ) ^ (i : ℕ) • map (SimplexCategory.δ i) (SimplexCategory.δ i) m z := by
  simp [diagonalBoundary]

private theorem diagonalBoundary_diagonalBoundary (q m : ℕ) (z : ProductChains q q m) :
    diagonalBoundary (q + 1) m (diagonalBoundary q m z) = 0 := by
  rw [diagonalBoundary_apply, diagonalBoundary_apply]
  simp only [map_sum, map_zsmul, map_map]
  exact sum_sum_eq_zero (fun i j => map (SimplexCategory.δ i ≫ SimplexCategory.δ j)
    (SimplexCategory.δ i ≫ SimplexCategory.δ j) m z) fun i j h => by rw [SimplexCategory.δ_comp_δ h]

private theorem boundary_diagonalBoundary (q m : ℕ) (z : ProductChains q q (m + 1)) :
    boundary m (diagonalBoundary q (m + 1) z) = diagonalBoundary q m (boundary m z) := by
  simp only [diagonalBoundary_apply, map_sum, map_zsmul, boundary_map]

private theorem boundary_diagonalChain (m : ℕ) :
    boundary m (diagonalChain (m + 1)) = diagonalBoundary m m (diagonalChain m) := by
  simp [diagonalChain, boundary_single, diagonalBoundary_apply]

private theorem map_congr {a a' b b' p q : ℕ} (ha : a = a') (hb : b = b') (α : ⦋a⦌ ⟶ ⦋p⦌)
    (α' : ⦋a'⦌ ⟶ ⦋p⦌) (β : ⦋b⦌ ⟶ ⦋q⦌) (β' : ⦋b'⦌ ⟶ ⦋q⦌)
    (h₁ : ∀ (j : ℕ) (h : j < a + 1) (h' : j < a' + 1),
      (α.toOrderHom ⟨j, h⟩ : ℕ) = α'.toOrderHom ⟨j, h'⟩)
    (h₂ : ∀ (j : ℕ) (h : j < b + 1) (h' : j < b' + 1),
      (β.toOrderHom ⟨j, h⟩ : ℕ) = β'.toOrderHom ⟨j, h'⟩) (G : ∀ p k, ProductChains p k m) :
    map α β m (G a b) = map α' β' m (G a' b') := by
  subst ha; subst hb
  obtain rfl : α = α' := hom_ext fun j => h₁ j j.isLt j.isLt
  obtain rfl : β = β' := hom_ext fun j => h₂ j j.isLt j.isLt
  rfl

private theorem map_rightBoundary {b b' p q q' : ℕ} (G : ∀ p k, ProductChains p k m)
    (hb : b = b' + 1) (α : ⦋p⦌ ⟶ ⦋q⦌) (β : ⦋b⦌ ⟶ ⦋q'⦌) (β' : ⦋b' + 1⦌ ⟶ ⦋q'⦌)
    (h : ∀ (j : ℕ) (h : j < b + 1) (h' : j < b' + 1 + 1),
      (β.toOrderHom ⟨j, h⟩ : ℕ) = β'.toOrderHom ⟨j, h'⟩) :
    (-1 : ℤ) ^ p • map α β m (rightBoundary G p b) = ∑ t : Fin (b' + 2),
      (-1 : ℤ) ^ (p + t : ℕ) • map α (SimplexCategory.δ t ≫ β') m (G p b') := by
  subst hb
  obtain rfl : β = β' := hom_ext fun j => h j j.isLt j.isLt
  simp only [rightBoundary, map_sum, map_zsmul, map_map, smul_sum, smul_smul, pow_add,
    Category.id_comp]

private theorem boundary_cutChain (m : ℕ) :
    boundary m (cutChain (m + 1)) = diagonalBoundary m m (cutChain m) := by
  let F (s : ℕ) : Pairing (m + 1) (ProductChains (m + 1) (m + 1) s) :=
    fun {a b} α β => map α β s (ezChain s a b)
  have key := boundary_chain_map (n := m + 1) (r := m) (𝟙 _) (F (m + 1)) (F m) (boundary m) (by
    intro i
    simp only [F]
    rw [Category.comp_id, Category.comp_id, boundary_map, boundary_ezChain _ (by lia),
      totalBoundary, _root_.map_add]
    congr 1
    · obtain rfl | ⟨p, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact map_zero _
      · rw [frontBoundary, Fin.cases_succ]
        change map _ _ _ (leftBoundary (ezChain m) (p + 1) _) = _
        simp only [leftBoundary, map_sum, map_zsmul, map_map]
        refine sum_congr rfl fun t _ => ?_
        unfold firstTerm
        refine congrArg _ (map_congr rfl (by simp) _ _ _ _ (fun j h h' => ?_)
          (fun j h h' => ?_) (ezChain m))
        · simp [front]
        · simp [back]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨p, rfl⟩ | rfl
      · rw [backBoundary, Fin.lastCases_castSucc, map_zsmul]
        exact map_rightBoundary (ezChain m) (b' := m - p)
          (by have := p.2; simp only [Fin.val_castSucc]; lia) _ _
          (seg p (m - p + 1) (by lia) ≫ 𝟙 _) (fun j h h' => by simp [back])
      · rw [backBoundary, Fin.lastCases_last, map_zsmul]
        have (k : ℕ) (hk : k = 0) (β : ⦋k⦌ ⟶ ⦋m + 1⦌) :
            map (front (Fin.last (m + 1))) β m
              (rightBoundary (ezChain m) (Fin.last (m + 1)) k) = 0 := by
          subst hk; exact map_zero _
        rw [this _ (by simp), smul_zero])
  refine (Eq.trans ?_ key).trans ?_
  · simp [cutChain, aw, F]
  · simp only [cutChain, aw, F, diagonalBoundary_apply, map_sum, map_map, smul_sum,
      Category.comp_id]
    exact sum_comm

/-- The chains that connect `cutChain` with the diagonal simplex. -/
noncomputable def diagonalHomotopy : ∀ m : ℕ, ProductChains m m (m + 1)
  | 0 => 0
  | m + 1 => cone (cutChain (m + 1) - diagonalChain (m + 1) -
      diagonalBoundary m (m + 1) (diagonalHomotopy m))

/-- In degree `0` the chain `cutChain` is the diagonal simplex. -/
theorem cutChain_zero : cutChain 0 = diagonalChain 0 := by
  have h (f : ⦋0⦌ ⟶ ⦋0⦌) : f = 𝟙 _ := hom_ext fun j => by
    have := (f.toOrderHom j).isLt; have := ((𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom j).isLt; lia
  rw [cutChain, diagonalChain, Fin.sum_univ_one, ezChain, map_single]
  exact congrArg (Finsupp.single · 1) (Prod.ext (h _) (h _))

/-- The boundary of `diagonalHomotopy`. -/
theorem boundary_diagonalHomotopy_succ (m : ℕ) : boundary (m + 1) (diagonalHomotopy (m + 1)) =
    cutChain (m + 1) - diagonalChain (m + 1) - diagonalBoundary m (m + 1) (diagonalHomotopy m) := by
  rw [diagonalHomotopy, boundary_cone, _root_.map_sub (boundary _), _root_.map_sub (boundary _),
    boundary_cutChain, boundary_diagonalChain, boundary_diagonalBoundary]
  cases m with
  | zero => rw [cutChain_zero]; simp [diagonalHomotopy]
  | succ m =>
    rw [boundary_diagonalHomotopy_succ m]
    simp [diagonalBoundary_diagonalBoundary]

private theorem map_σ_cutChain_mem (i : Fin (m + 1)) :
    map (SimplexCategory.σ i) (SimplexCategory.σ i) (m + 1) (cutChain (m + 1)) ∈
      degenerate m m (m + 1) := by
  rw [cutChain, map_sum]
  refine sum_mem fun p _ => ?_
  rw [map_map]
  have hs {f : Fin (m + 2)} {g : Fin (m + 2)} (hf : (f : ℕ) = i) (hg : (g : ℕ) = i + 1) :
      (SimplexCategory.σ i).toOrderHom f = (SimplexCategory.σ i).toOrderHom g := by
    obtain rfl : f = i.castSucc := Fin.ext hf
    obtain rfl : g = i.succ := Fin.ext hg
    change i.predAbove i.castSucc = i.predAbove i.succ
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  by_cases h : (i : ℕ) + 1 ≤ p
  · refine map_ezChain_mem_left (by lia) _ _ fun hinj => ?_
    have := hinj (a₁ := ⟨i, by lia⟩) (a₂ := ⟨i + 1, by lia⟩)
      (hs (front_val p _) (front_val p _))
    simp at this
  · refine map_ezChain_mem_right (by lia) _ _ fun hinj => ?_
    have := hinj (a₁ := ⟨i - p, by lia⟩) (a₂ := ⟨i + 1 - p, by lia⟩)
      (hs ((back_val p _).trans (by dsimp only; lia)) ((back_val p _).trans (by dsimp only; lia)))
    simp only [Fin.mk.injEq] at this
    lia

/-- The image of `diagonalHomotopy` under a diagonal degeneracy is degenerate. -/
theorem map_σ_diagonalHomotopy_mem (m : ℕ) (i : Fin (m + 1)) :
    map (SimplexCategory.σ i) (SimplexCategory.σ i) (m + 2) (diagonalHomotopy (m + 1)) ∈
      degenerate m m (m + 2) := by
  rw [diagonalHomotopy, map_cone _ _ (σ_zero i) (σ_zero i)]
  refine cone_mem_degenerate ?_
  rw [_root_.map_sub, _root_.map_sub]
  refine (sub_mem (sub_mem (map_σ_cutChain_mem i) ?_) ?_)
  · rw [diagonalChain, map_single, Category.id_comp]
    simpa using single_mem_degenerate i (𝟙 ⦋m⦌) (𝟙 ⦋m⦌)
  · simp only [diagonalBoundary_apply, map_sum, map_zsmul, map_map]
    refine sum_δ_σ_mem i (fun γ => map γ γ _ (diagonalHomotopy m)) _ fun γ hγ => ?_
    cases m with
    | zero => exact (hγ fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
    | succ m =>
      obtain ⟨j, γ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective γ hγ
      rw [← map_map]
      exact map_mem_degenerate _ _ (map_σ_diagonalHomotopy_mem m j)

end Homotopy

end HigherAlgebra.DoldKan.ProductChains
