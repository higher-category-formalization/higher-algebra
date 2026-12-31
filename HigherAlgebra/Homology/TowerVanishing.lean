module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Towers of complexes that vanish in more and more degrees

Let `R n`, for integers `n`, be chain complexes in a preadditive category with maps
`R n ⟶ R (n + 1)` in the homotopy category, and suppose that `R n` vanishes below degree `c - n`.
We consider the groups of homotopy classes of maps from a fixed complex `W` to the complexes `R n`.
We prove that the limit and the first derived limit of these groups for `n ⟶ -∞` vanish.

In a fixed degree the terms of `R n` vanish for all small `n`. Hence, in a fixed degree, an equation
`u (n + 1) = P n (u n) + D n` has exactly one solution. We solve the equations for chain maps and
for homotopies in each degree, and the uniqueness gives the compatibility with the differentials.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

section Recursion

variable {G : ℤ → Type*} [∀ n, AddCommGroup (G n)] (P : ∀ n, G n →+ G (n + 1))
  (D : ∀ n, G (n + 1)) (n₀ : ℤ)

/-- Two solutions of a recursion agree if the groups vanish for small indices. -/
private theorem recursion_unique (h : ∀ n ≤ n₀, Subsingleton (G n)) {u v : ∀ n, G n} {N : ℤ}
    (hu : ∀ n < N, u (n + 1) = P n (u n) + D n) (hv : ∀ n < N, v (n + 1) = P n (v n) + D n) :
    ∀ n ≤ N, u n = v n := by
  intro n hn
  rcases le_or_gt n n₀ with h₀ | h₀
  · have := h n h₀
    exact Subsingleton.elim _ _
  · induction n, h₀.le using Int.leInduction with
    | base => omega
    | succ n h₁ ih =>
      rw [hu n (by omega), hv n (by omega)]
      rcases h₁.eq_or_lt with rfl | h₁
      · have := h n₀ le_rfl
        rw [Subsingleton.elim (u n₀) (v n₀)]
      · rw [ih (by omega) h₁]

/-- A recursion has a solution if the groups vanish for small indices. -/
private theorem exists_recursion (h : ∀ n ≤ n₀, Subsingleton (G n)) :
    ∃ u : ∀ n, G n, ∀ n, u (n + 1) = P n (u n) + D n := by
  have key (m : ℕ) : ∃ u : ∀ n, G n, ∀ n < n₀ + m, u (n + 1) = P n (u n) + D n := by
    induction m with
    | zero =>
      refine ⟨0, fun n hn ↦ ?_⟩
      have := h (n + 1) (by simp at hn; omega)
      exact Subsingleton.elim _ _
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨Function.update u (n₀ + m + 1) (P (n₀ + m) (u (n₀ + m)) + D _), fun n hn ↦ ?_⟩
      push_cast at hn
      rcases eq_or_ne n (n₀ + m) with rfl | h₁
      · rw [Function.update_self, Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hu n (by omega)]
  choose u hu using key
  refine ⟨fun n ↦ u (n + 1 - n₀).toNat n, fun n ↦ ?_⟩
  rcases le_or_gt (n + 1) n₀ with h₁ | h₁
  · have := h _ h₁
    exact Subsingleton.elim _ _
  · beta_reduce
    rw [hu (n + 1 + 1 - n₀).toNat n (by omega)]
    congr 2
    exact recursion_unique P D n₀ h (N := n) (fun k hk ↦ hu _ k (by omega))
      (fun k hk ↦ hu _ k (by omega)) n le_rfl

end Recursion

section Complexes

variable {A : Type*} [Category* A] [Preadditive A] {W : ChainComplex A ℤ}
  {R : ℤ → ChainComplex A ℤ} {c : ℤ}

private theorem subsingleton_hom_X (hR : ∀ n, ∀ i < c - n, IsZero ((R n).X i)) {X : A}
    (i n : ℤ) (hn : n ≤ c - i - 1) : Subsingleton (X ⟶ (R n).X i) :=
  ⟨fun _ _ ↦ (hR n i (by omega)).eq_of_tgt _ _⟩

private theorem exists_chainMap (hR : ∀ n, ∀ i < c - n, IsZero ((R n).X i))
    (P : ∀ n, R n ⟶ R (n + 1)) (D : ∀ n, W ⟶ R (n + 1)) :
    ∃ u : ∀ n, W ⟶ R n, ∀ n, u (n + 1) = u n ≫ P n + D n := by
  have k (i : ℤ) := exists_recursion (G := fun n ↦ W.X i ⟶ (R n).X i)
    (fun n ↦ Preadditive.rightComp _ ((P n).f i)) (fun n ↦ (D n).f i) (c - i - 1)
    (subsingleton_hom_X hR i)
  choose u hu using k
  replace hu : ∀ i n, u i (n + 1) = u i n ≫ (P n).f i + (D n).f i := hu
  refine ⟨fun n ↦ ⟨fun i ↦ u i n, fun i j hij ↦ ?_⟩, fun n ↦ by ext i; exact hu i n⟩
  refine recursion_unique (G := fun n ↦ W.X i ⟶ (R n).X j)
    (fun n ↦ Preadditive.rightComp _ ((P n).f j)) (fun n ↦ W.d i j ≫ (D n).f j) (c - j - 1)
    (subsingleton_hom_X hR j) (u := fun n ↦ u i n ≫ (R n).d i j) (v := fun n ↦ W.d i j ≫ u j n)
    (N := n) (fun m _ ↦ ?_) (fun m _ ↦ ?_) n le_rfl
  · change u i (m + 1) ≫ _ = (u i m ≫ _) ≫ _ + _
    rw [hu, Preadditive.add_comp, Category.assoc, Category.assoc, (P m).comm, (D m).comm]
  · change _ ≫ u j (m + 1) = (_ ≫ u j m) ≫ _ + _
    rw [hu, Preadditive.comp_add, Category.assoc]

private theorem nonempty_homotopy_zero (hR : ∀ n, ∀ i < c - n, IsZero ((R n).X i))
    (P : ∀ n, R n ⟶ R (n + 1)) (a : ∀ n, W ⟶ R n)
    (h : ∀ n, Homotopy (a n ≫ P n) (a (n + 1))) (n : ℤ) : Nonempty (Homotopy (a n) 0) := by
  have k (i j : ℤ) := exists_recursion (G := fun n ↦ W.X i ⟶ (R n).X j)
    (fun n ↦ Preadditive.rightComp _ ((P n).f j)) (fun n ↦ -(h n).hom i j) (c - j - 1)
    (subsingleton_hom_X hR j)
  choose u hu using k
  replace hu : ∀ i j n, u i j (n + 1) = u i j n ≫ (P n).f j + -(h n).hom i j := hu
  let b (n) : W ⟶ R n := Homotopy.nullHomotopicMap' fun i j _ ↦ u i j n
  have hb (n i) : (b n).f i =
      W.d i (i - 1) ≫ u (i - 1) i n + u i (i + 1) n ≫ (R n).d (i + 1) i :=
    Homotopy.nullHomotopicMap'_f (c := ComplexShape.down ℤ) (k₂ := i + 1) (k₁ := i) (k₀ := i - 1)
      (by simp) (by simp) _
  have hh (n i) : (a n ≫ P n).f i = W.d i (i - 1) ≫ (h n).hom (i - 1) i +
      (h n).hom i (i + 1) ≫ (R (n + 1)).d (i + 1) i + (a (n + 1)).f i := by
    have := (h n).comm i
    rwa [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)] at this
  have e : a n = b n := by
    ext i
    refine recursion_unique (G := fun n ↦ W.X i ⟶ (R n).X i)
      (fun n ↦ Preadditive.rightComp _ ((P n).f i))
      (fun n ↦ -(W.d i (i - 1) ≫ (h n).hom (i - 1) i +
        (h n).hom i (i + 1) ≫ (R (n + 1)).d (i + 1) i))
      (c - i - 1) (subsingleton_hom_X hR i) (u := fun n ↦ (a n).f i) (v := fun n ↦ (b n).f i)
      (N := n) (fun m _ ↦ ?_) (fun m _ ↦ ?_) n le_rfl
    · change (a (m + 1)).f i = (a m).f i ≫ (P m).f i + _
      have := hh m i
      rw [HomologicalComplex.comp_f] at this
      rw [this]
      abel
    · change (b (m + 1)).f i = (b m).f i ≫ (P m).f i + _
      rw [hb, hb, hu, hu]
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Preadditive.comp_neg,
        Preadditive.neg_comp, (P m).comm]
      abel
  rw [e]
  exact ⟨Homotopy.nullHomotopy' _⟩

variable (s : ∀ n, (HomotopyCategory.quotient A (.down ℤ)).obj (R n) ⟶
  (HomotopyCategory.quotient A (.down ℤ)).obj (R (n + 1)))

/-- **Vanishing of the limit.** Let `R n` be complexes, for integers `n`, such that `R n` vanishes
below degree `c - n`, with maps `R n ⟶ R (n + 1)` in the homotopy category. Then a compatible family
of maps from a complex `W` to the complexes `R n` is zero. -/
theorem eq_zero_of_comp_eq_of_isZero_X (hR : ∀ n, ∀ i < c - n, IsZero ((R n).X i))
    (a : ∀ n, (HomotopyCategory.quotient A (.down ℤ)).obj W ⟶
      (HomotopyCategory.quotient A (.down ℤ)).obj (R n))
    (ha : ∀ n, a n ≫ s n = a (n + 1)) (n : ℤ) : a n = 0 := by
  choose P hP using fun n ↦ (HomotopyCategory.quotient A (.down ℤ)).map_surjective (s n)
  choose b hb using fun n ↦ (HomotopyCategory.quotient A (.down ℤ)).map_surjective (a n)
  obtain ⟨H⟩ := nonempty_homotopy_zero hR P b (fun n ↦ HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp, hP, hb, hb, ha])) n
  rw [← hb, HomotopyCategory.eq_of_homotopy _ _ H, Functor.map_zero]

/-- **Vanishing of the first derived limit.** Let `R n` be complexes, for integers `n`, such that
`R n` vanishes below degree `c - n`, with maps `R n ⟶ R (n + 1)` in the homotopy category. Then for
each family of maps `d n` from a complex `W` to the complexes `R (n + 1)` there are maps `a n` from
`W` to `R n` such that `a (n + 1)` is the sum of `d n` and of the composite of `a n` with
`R n ⟶ R (n + 1)`. -/
theorem exists_eq_comp_add_of_isZero_X (hR : ∀ n, ∀ i < c - n, IsZero ((R n).X i))
    (d : ∀ n, (HomotopyCategory.quotient A (.down ℤ)).obj W ⟶
      (HomotopyCategory.quotient A (.down ℤ)).obj (R (n + 1))) :
    ∃ a : ∀ n, (HomotopyCategory.quotient A (.down ℤ)).obj W ⟶
      (HomotopyCategory.quotient A (.down ℤ)).obj (R n), ∀ n, a (n + 1) = a n ≫ s n + d n := by
  choose P hP using fun n ↦ (HomotopyCategory.quotient A (.down ℤ)).map_surjective (s n)
  choose D hD using fun n ↦ (HomotopyCategory.quotient A (.down ℤ)).map_surjective (d n)
  obtain ⟨u, hu⟩ := exists_chainMap hR P D
  exact ⟨fun n ↦ (HomotopyCategory.quotient A _).map (u n), fun n ↦ by
    beta_reduce
    rw [hu, Functor.map_add, Functor.map_comp, hP, hD]⟩

end Complexes

end HigherAlgebra.Homology
