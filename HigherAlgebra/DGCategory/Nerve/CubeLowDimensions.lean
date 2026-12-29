module

public import HigherAlgebra.DGCategory.Nerve.CubeFamily

/-!
# Families for cubes of low dimension

A family `c` of elements for chains of subsets of `Fin (n + 1)` that comes from a simplicial functor
gives signed sums `c.subsetSum I a b z` for the subsets `I`. These sums form a coherent family.

* For `n ≤ 2` the signed sums determine `c`. By the formula for unions of chains it is enough to
  consider chains of subsets that start at `{a, b}`. For `n ≤ 2` such a chain without repetition has
  at most two subsets, so its signed sum has only one term.
* For `n ≤ 1` every coherent family consists of the signed sums of some `c`. Here all chains of
  subsets are constant, so the elements of positive degree are zero.
-/

public section

open CategoryTheory Finset HigherToposTheory.ChainComplexMappingComposition

universe w v u

namespace HigherAlgebra.DGCategory.CubeFamily

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {n : ℕ}
  {X : Fin (n + 1) → C} {c c' : CubeFamily D X}

private theorem eq_subsetSum (hn : n ≤ 2) {a b : Fin (n + 1)} (hab : a < b) {m : ℕ}
    {x : Fin (m + 1) → Finset (Fin (n + 1))} (hx : IsPathChain a b x) (h0 : x 0 = {a, b})
    (hi : Function.Injective x) :
    HasEnds (x (Fin.last m)) a b (m : ℤ) ∧
      c a b m x = c.subsetSum (x (Fin.last m)) a b (m : ℤ) := by
  have hs : StrictMono x := hx.monotone.strictMono_of_injective hi
  have hcard : StrictMono fun r => #(x r) := fun r s h => card_lt_card (hs h)
  have h2 : #(x 0) = 2 := by rw [h0, card_pair hab.ne]
  have h3 : #(x (Fin.last m)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin]; lia)
  have hm : m ≤ 1 := by
    by_contra hm
    have h4 := hcard (show (0 : Fin (m + 1)) < ⟨1, by lia⟩ from Fin.lt_def.2 Nat.zero_lt_one)
    have h5 := hcard (show (⟨1, by lia⟩ : Fin (m + 1)) < Fin.last m from
      Fin.lt_def.2 (by simp; lia))
    dsimp only at h4 h5
    lia
  have h4 : #(x (Fin.last m)) = m + 2 := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by lia
    · exact h2
    · have h5 := hcard (show (0 : Fin 2) < Fin.last 1 from Fin.last_pos)
      dsimp only at h5
      lia
  obtain ⟨-, h5⟩ := isPathChain_iff.1 hx
  have hE : HasEnds (x (Fin.last m)) a b (m : ℤ) :=
    ⟨(h5 _).1.1, (h5 _).2.1, hab, fun j hj => ⟨(h5 _).1.2 hj, (h5 _).2.2 hj⟩, by exact_mod_cast h4⟩
  obtain ⟨e, he⟩ := hE.exists_enumerates
  obtain ⟨σ, hσ⟩ := exists_flag_perm_eq hs h0 he.eq
  have hσ' : σ = 1 := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by lia
    all_goals exact Subsingleton.elim _ _
  subst hσ'
  refine ⟨hE, ?_⟩
  rw [subsetSum_of_enumerates c hab he, ← hσ]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by lia
  · rw [signedFlagSum_zero]
    exact congrArg (c a b 0) (hσ.trans (funext fun r => by
      rw [Subsingleton.elim (α := Fin 1) r 0, h0]))
  · exact (signedFlagSum_one _ _ _).symm

/-- For `n ≤ 2`, a family that comes from a simplicial functor is determined by its signed sums. -/
private theorem IsFunctorial.eq_of_subsetSum_eq (hn : n ≤ 2) (hc : c.IsFunctorial)
    (hc' : c'.IsFunctorial)
    (h : ∀ I a b z, HasEnds I a b z → c.subsetSum I a b z = c'.subsetSum I a b z) : c = c' := by
  have key (N : ℕ) : ∀ (a b : Fin (n + 1)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (n + 1))),
      (b : ℕ) - a < N → c a b m x = c' a b m x := by
    induction N with
    | zero => intro a b m x h; lia
    | succ N ih =>
      intro a b m x hN
      by_cases hi : Function.Injective x
      swap
      · rw [hc.eq_zero_of_not_injective hi, hc'.eq_zero_of_not_injective hi]
      by_cases hx : IsPathChain a b x
      swap
      · rw [hc.eq_zero hx, hc'.eq_zero hx]
      rcases hx.le.eq_or_lt with rfl | hab
      · obtain rfl := hx.eq_singleton
        obtain rfl : m = 0 := by simpa [Fin.ext_iff] using (@hi 0 (Fin.last m) rfl).symm
        exact (hc.one a).trans (hc'.one a).symm
      by_cases h0 : x 0 = {a, b}
      · obtain ⟨h1, h2⟩ := eq_subsetSum (c := c) hn hab hx h0 hi
        rw [h2, (eq_subsetSum (c := c') hn hab hx h0 hi).2, h _ _ _ _ h1]
      obtain ⟨i, hi', hai, hib⟩ : ∃ i ∈ x 0, a < i ∧ i < b := by
        by_contra hcon
        push Not at hcon
        refine h0 (Subset.antisymm (fun j hj => ?_) hx.left)
        have h1 := mem_Icc.1 (hx.right (hx.monotone (Fin.zero_le _) hj))
        have := hcon j hj
        grind
      obtain ⟨y, z, hy, hz, rfl⟩ := hx.exists_union hi'
      rw [hc.comp hy hz, hc'.comp hy hz]
      rw [Fin.lt_def] at hai hib
      exact sum_congr rfl fun p _ =>
        congrArg₂ _ (ih i b _ _ (by lia)) (ih a i _ _ (by lia))
  funext a b m x
  exact key _ a b m x (Nat.lt_succ_self _)

/-- For `n ≤ 2`, a family that comes from a simplicial functor is determined by its coherent
family. -/
theorem IsFunctorial.sigma_eq_of_toFamily_eq (hn : n ≤ 2) {Y : Fin (n + 1) → C}
    {c' : CubeFamily D Y} (hc : c.IsFunctorial) (hc' : c'.IsFunctorial)
    (h : c.toFamily = c'.toFamily) : (⟨X, c⟩ : Σ X, CubeFamily D X) = ⟨Y, c'⟩ := by
  obtain rfl : X = Y := congrArg Sigma.fst h
  refine congrArg (Sigma.mk X) (hc.eq_of_subsetSum_eq hn hc' fun I a b z hI => ?_)
  exact eq_of_heq (heq_snd h hI hI rfl rfl rfl)

/-- For `n ≤ 1`, every coherent family comes from a simplicial functor. -/
theorem exists_toFamily_eq (hn : n ≤ 1) (y : D.Family n) (hy : D.IsCoherent y) :
    ∃ c : CubeFamily D y.1, c.IsFunctorial ∧ c.toFamily = y := by
  classical
  -- all chains of subsets are constant
  have hconst {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (n + 1))}
      (hx : IsPathChain a b x) : x = fun _ => {a, b} := by
    refine funext fun r => Subset.antisymm (fun j hj => ?_)
      (hx.left.trans (hx.monotone (Fin.zero_le r)))
    have h1 := mem_Icc.1 (hx.right (hx.monotone (Fin.le_last r) hj))
    have h2 := j.isLt
    rw [Fin.le_def, Fin.le_def] at h1
    rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff]
    lia
  have hpair {a b : Fin (n + 1)} (hab : a < b) : HasEnds {a, b} a b (0 : ℕ) :=
    Enumerates.hasEnds (e := Fin.elim0) ⟨fun l => l.elim0, fun l => l.elim0, by simp⟩ hab
  let g (a b : Fin (n + 1)) : (D.Map (y.1 a) (y.1 b)).X (0 : ℕ) :=
    if h : a = b then D.castOne _ _ _ ⟨congrArg y.1 h, rfl⟩ else D.coeff y {a, b} a b (0 : ℕ)
  have hg (a b : Fin (n + 1)) (hab : a ≤ b) : D.diff (g a b) = 0 := by
    by_cases h : a = b
    · exact (congrArg D.diff (dite_eq_left h)).trans (diff_castOne _)
    · have h1 := hpair (hab.lt_of_ne h)
      refine (congrArg D.diff (dite_eq_right h)).trans
        (((isCoherent_iff y).1 hy _ _ _ _ h1).trans ?_)
      rw [boundary, h1.between_eq_empty, sum_empty]
  let c : CubeFamily D y.1 := fun a b m x =>
    match m, x with
    | 0, x => if IsPathChain a b x then g a b else 0
    | _ + 1, _ => 0
  have hc : c.IsFunctorial := by
    refine IsFunctorial.of_lt (fun {a b m x} hx => ?_) (fun {a b m x} hx => ?_)
      (fun {a b m x} hx => ?_) (fun {a b x} hx => ?_) (fun a => ?_)
      fun {a i b m x y} hai hib => ?_
    · cases m with
      | zero => exact ite_eq_right hx
      | succ m => rfl
    · cases m with
      | zero => exact (hx fun i j _ => Subsingleton.elim (α := Fin 1) i j).elim
      | succ m => rfl
    · refine (map_zero _).trans ?_
      cases m with
      | zero =>
        rw [faceSum, Fin.sum_univ_two, hconst hx]
        simp [Function.comp_def]
      | succ m => exact (sum_eq_zero fun t _ => smul_zero _).symm
    · exact (congrArg _ (ite_eq_left hx)).trans (hg a b hx.le)
    · refine (ite_eq_left (isPathChain_iff.2 ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩)).trans ?_
      exact dite_eq_left rfl
    · rw [Fin.lt_def] at hai hib
      lia
  refine ⟨c, hc, family_ext rfl fun I a b z hI => heq_of_eq ?_⟩
  have hab := hI.2.2.1
  obtain rfl : I = {a, b} := by
    ext j
    have h1 := hI.2.2.2.1 j
    rw [Fin.lt_def] at hab
    rw [Fin.le_def, Fin.le_def] at h1
    rw [mem_insert, mem_singleton]
    refine ⟨fun hj => ?_, fun hj => hj.elim (· ▸ hI.1) (· ▸ hI.2.1)⟩
    rw [Fin.ext_iff, Fin.ext_iff]
    have := h1 hj
    lia
  obtain rfl : z = (0 : ℕ) := by
    have h1 := hI.2.2.2.2
    have h2 := (hpair hab).2.2.2.2
    lia
  refine (subsetSum_of_enumerates c hab (e := Fin.elim0)
    ⟨fun l => l.elim0, fun l => l.elim0, by simp⟩).trans ?_
  rw [signedFlagSum_zero]
  refine (ite_eq_left (isPathChain_iff.2 ⟨fun _ _ _ => le_rfl, fun _ => by
    simp [IsLeast, IsGreatest, hab.le]⟩)).trans ?_
  exact (dite_eq_right hab.ne).trans (coeff_of y hI)

end HigherAlgebra.DGCategory.CubeFamily
