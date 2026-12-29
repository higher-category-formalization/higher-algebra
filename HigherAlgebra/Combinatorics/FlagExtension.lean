module

public import HigherAlgebra.Combinatorics.FlagSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Extension of cochains on the cube with a given signed sum

Let `A` be a finite set and let `e 0, …, e (k - 1)` be distinct elements that are not in `A`. The
subsets between `A` and `B = A ∪ {e 0, …, e (k - 1)}` form a cube. Its simplices are the increasing
chains of such subsets. We consider functions `c` on these chains with values in an abelian group
`V` with a differential `d`, such that `d (c m x)` is the alternating sum of the values of `c` at
the faces of `x`. So `c` is a chain map from the cube to `V`. The full chains, which are strictly
increasing and go from `A` to `B`, are the simplices that are not in the boundary of the cube.

The main result is `exists_extension_of_signedFlagSum`. Suppose that `c` is given on the boundary,
and let `f` be an element whose differential is the signed sum of the values of `c` at the faces of
the maximal flags. Then `c` can be extended to the cube such that the signed sum of its values at
the maximal flags is `f`.

The difference of two solutions leads to the following statement. Let `g` be a cocycle that is zero
on the boundary of the cube, and let `f` be an element whose differential is the signed sum of `g`.
Then `g` is the coboundary of a cochain `s` that is zero on the boundary and has the signed sum `f`.
The proof is by induction on `k`. The cube for `k + 1` elements is the product of the cube for `k`
elements with an interval. The sums of `g` over the prisms of this product give a cocycle for `k`
elements, and a primitive of this cocycle determines the values of `s` on the cube for `k + 1`
elements.
-/

@[expose] public section

open Finset

namespace HigherAlgebra

variable {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V]

/-- The alternating sum over the faces, for a family of functions on chains of all lengths. It is
zero on chains of length `0`. -/
def familyFaceSum {α : Type*} (g : ∀ m : ℕ, (Fin (m + 1) → α) → V) :
    ∀ m : ℕ, (Fin (m + 1) → α) → V
  | 0 => 0
  | m + 1 => faceSum (g m)

/-- Increasing chains of sets between `A` and `B`. -/
structure IsChainBetween (A B : Finset ι) {m : ℕ} (x : Fin (m + 1) → Finset ι) : Prop where
  /-- The chain is increasing. -/
  monotone : Monotone x
  /-- The first set contains `A`. -/
  left : A ⊆ x 0
  /-- The last set is contained in `B`. -/
  right : x (Fin.last m) ⊆ B

/-- Strictly increasing chains of sets from `A` to `B`. -/
def IsFullChain (A B : Finset ι) {m : ℕ} (x : Fin (m + 1) → Finset ι) : Prop :=
  StrictMono x ∧ x 0 = A ∧ x (Fin.last m) = B

namespace FlagExtension

/-- The face number `t` of a sequence. -/
private def face {α : Type*} (t : ℕ) (x : ℕ → α) (l : ℕ) : α :=
  if l < t then x l else x (l + 1)

/-- The sequence `y`, with `a` added from the place `j` on. -/
private def cone (a : ι) (y : ℕ → Finset ι) (j l : ℕ) : Finset ι :=
  if l < j then y l else insert a (y l)

/-- The sequence `y 0, …, y i, y i ∪ {a}, y (i + 1) ∪ {a}, …`. -/
private def prism (a : ι) (y : ℕ → Finset ι) (i l : ℕ) : Finset ι :=
  if l ≤ i then y l else insert a (y (l - 1))

private theorem face_cone (a : ι) (y : ℕ → Finset ι) (t j : ℕ) :
    face t (cone a y j) = cone a (face t y) (if t < j then j - 1 else j) := by
  funext l; grind [face, cone]

private theorem face_prism_self (a : ι) (y : ℕ → Finset ι) (j : ℕ) :
    face j (prism a y j) = cone a y j := by
  funext l; grind [face, cone, prism]

private theorem face_prism_succ (a : ι) (y : ℕ → Finset ι) (j : ℕ) :
    face (j + 1) (prism a y j) = cone a y (j + 1) := by
  funext l; grind [face, cone, prism]

private theorem face_prism_of_lt (a : ι) (y : ℕ → Finset ι) {t j : ℕ} (h : t < j) :
    face t (prism a y j) = prism a (face t y) (j - 1) := by
  funext l; grind [face, prism]

private theorem face_prism_of_gt (a : ι) (y : ℕ → Finset ι) {t j : ℕ} (h : j < t) :
    face (t + 1) (prism a y j) = prism a (face t y) j := by
  funext l; grind [face, prism]

private theorem sum_split (F : ℕ → V) {m j : ℕ} (h : j ≤ m) :
    ∑ t ∈ range (m + 2), F t = F j + F (j + 1) +
      ∑ t ∈ range (m + 1), if t < j then F t else if t = j then 0 else F (t + 1) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ _ j, ite_eq_right (lt_irrefl _),
      ite_eq_left rfl, add_zero, add_assoc, add_comm,
      sum_congr rfl fun t ht => ite_eq_left (mem_range.1 ht)]
  | succ m h ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), ite_eq_right (by lia),
      ite_eq_right (by lia), add_assoc]

section Step

variable (d : V →+ V) (a : ι) (ε : ℤ) (g : ∀ _ : ℕ, (ℕ → Finset ι) → V)

/-- The partial sums over the prism. -/
private def partialPrism (m : ℕ) (y : ℕ → Finset ι) (j : ℕ) : V :=
  ∑ i ∈ range j, (-1 : ℤ) ^ i • g (m + 1) (prism a y i)

/-- The alternating sum over the faces of `cone a y j`, for a function that is given in terms of `y`
and `j`. -/
private def coneFaceSum (S : ∀ _ : ℕ, (ℕ → Finset ι) → ℕ → V) (m : ℕ) (y : ℕ → Finset ι) (j : ℕ) :
    V :=
  ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t • S m (face t y) (if t < j then j - 1 else j)

variable {d a ε g}

private theorem d_prism {m : ℕ} {y : ℕ → Finset ι} {j : ℕ} (hj : j ≤ m)
    (hd : d (g (m + 1) (prism a y j)) =
      -ε • ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t • g m (face t (prism a y j))) :
    d ((-1 : ℤ) ^ j • g (m + 1) (prism a y j)) =
      ε • (∑ t ∈ range (m + 1), (-1 : ℤ) ^ t •
        (if t < j then (-1 : ℤ) ^ (j - 1) • g m (prism a (face t y) (j - 1)) else
          if t = j then 0 else (-1 : ℤ) ^ j • g m (prism a (face t y) j))) +
      ε • (g m (cone a y (j + 1)) - g m (cone a y j)) := by
  have h1 : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  rw [map_zsmul, hd, sum_split _ hj, face_prism_self, face_prism_succ, smul_comm, neg_smul,
    ← smul_neg, ← smul_add]
  congr 1
  rw [smul_add, smul_add, ← mul_smul, ← mul_smul, h1, pow_succ, ← mul_assoc, h1, smul_sum,
    neg_add, ← sum_neg_distrib, add_comm]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    split_ifs with h2 h3
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
      rw [face_prism_of_lt a y h2, Nat.add_sub_cancel, ← mul_smul, ← mul_smul, ← neg_smul]
      congr 1; ring
    · simp
    · rw [face_prism_of_gt a y (by lia), ← mul_smul, ← mul_smul, ← neg_smul]
      congr 1; ring
  · simp only [one_smul, mul_neg, mul_one, neg_smul]; abel

private theorem d_partialPrism_zero {y : ℕ → Finset ι} {j : ℕ} (hj : j ≤ 1)
    (hd : d (g 1 (prism a y 0)) =
      -ε • ∑ t ∈ range 2, (-1 : ℤ) ^ t • g 0 (face t (prism a y 0))) :
    d (partialPrism a g 0 y j) = ε • (g 0 (cone a y j) - g 0 (cone a y 0)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · simp [partialPrism]
  · rw [partialPrism, sum_range_one, d_prism le_rfl hd]
    simp

private theorem d_partialPrism {m : ℕ} {y : ℕ → Finset ι} {j : ℕ} (hj : j ≤ m + 2)
    (hd : ∀ i ≤ m + 1, d (g (m + 2) (prism a y i)) =
      -ε • ∑ t ∈ range (m + 3), (-1 : ℤ) ^ t • g (m + 1) (face t (prism a y i))) :
    d (partialPrism a g (m + 1) y j) = ε • coneFaceSum (partialPrism a g) m y j +
      ε • (g (m + 1) (cone a y j) - g (m + 1) (cone a y 0)) := by
  induction j with
  | zero => simp [partialPrism, coneFaceSum]
  | succ j ih =>
    have h1 : partialPrism a g (m + 1) y (j + 1) = partialPrism a g (m + 1) y j +
        (-1 : ℤ) ^ j • g (m + 2) (prism a y j) := sum_range_succ _ _
    have h2 : coneFaceSum (partialPrism a g) m y (j + 1) = coneFaceSum (partialPrism a g) m y j +
        ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t •
          (if t < j then (-1 : ℤ) ^ (j - 1) • g (m + 1) (prism a (face t y) (j - 1)) else
            if t = j then 0 else (-1 : ℤ) ^ j • g (m + 1) (prism a (face t y) j)) := by
      rw [coneFaceSum, coneFaceSum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← smul_add]
      congr 1
      split_ifs with h3 h4 h5 h6 h7 <;> try lia
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
        exact sum_range_succ _ _
      · rw [Nat.add_sub_cancel, add_zero]
      · exact sum_range_succ _ _
    rw [h1, map_add, ih (by lia), h2, d_prism (by lia) (hd j (by lia)), smul_add]
    simp only [smul_sub]
    abel

variable (a ε g) (s : ∀ _ : ℕ, (ℕ → Finset ι) → V)

/-- The correction term. -/
private def corner (m : ℕ) (y : ℕ → Finset ι) (j : ℕ) : V :=
  if j = m + 1 then -ε • partialPrism a g m y (m + 1)
  else if 1 ≤ m ∧ j = m then (-1 : ℤ) ^ (m - 1) • s (m - 1) y
  else 0

variable {a ε g s}

omit [DecidableEq ι] in
private theorem face_of_lt {y : ℕ → Finset ι} {t l : ℕ} (h : l < t) : face t y l = y l :=
  ite_eq_left h

private theorem d_corner (hε : ε * ε = 1)
    (hg : ∀ m x x', (∀ l ≤ m, x l = x' l) → g m x = g m x')
    (hs : ∀ m x x', (∀ l ≤ m, x l = x' l) → s m x = s m x')
    {m : ℕ} {y : ℕ → Finset ι} {j : ℕ} (h0 : 1 ≤ j) (hj : j ≤ m + 1)
    (hd0 : m = 0 → d (s 0 y) = partialPrism a g 0 y 1)
    (hd : ∀ n, m = n + 1 → d (s m y) = -ε • (∑ t ∈ range (n + 2), (-1 : ℤ) ^ t • s n (face t y)) +
      partialPrism a g m y (m + 1)) :
    d (corner a ε g s (m + 1) y j) = ε • coneFaceSum (corner a ε g s) m y j := by
  rcases hj.lt_or_eq with hj | rfl
  · -- the corner does not contribute, and at most two faces have a corner
    rw [corner, ite_eq_right (by lia), ite_eq_right (by lia), map_zero, coneFaceSum]
    refine (smul_eq_zero_of_right _ ?_).symm
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj | rfl
    · exact sum_eq_zero fun t ht => by
        rw [corner, ite_eq_right (by grind), ite_eq_right (by grind), smul_zero]
    · rw [sum_range_succ, sum_range_succ, sum_eq_zero fun t ht => ?_, zero_add,
        ite_eq_right (lt_irrefl _), ite_eq_right (by lia), corner, corner,
        ite_eq_right (by lia), ite_eq_left ⟨h0, rfl⟩, ite_eq_right (by lia), ite_eq_left ⟨h0, rfl⟩,
        hs (j - 1) (face j y) (face (j + 1) y) fun l hl => by
          rw [face_of_lt (by lia), face_of_lt (by lia)], ← add_smul, pow_succ]
      · simp
      · rw [mem_range] at ht
        rw [ite_eq_left ht, corner, ite_eq_right (by lia), ite_eq_right (by lia), smul_zero]
  · have h1 : corner a ε g s (m + 1) y (m + 1) = (-1 : ℤ) ^ m • s m y := by
      rw [corner, ite_eq_right (by lia), ite_eq_left ⟨by lia, rfl⟩, Nat.add_sub_cancel]
    have h2 : partialPrism a g m (face (m + 1) y) (m + 1) = partialPrism a g m y (m + 1) :=
      sum_congr rfl fun i hi => congrArg _ (hg _ _ _ fun l hl => by grind [prism, face])
    rw [h1, map_zsmul, coneFaceSum, sum_range_succ, ite_eq_right (lt_irrefl _), corner,
      ite_eq_left rfl, h2]
    cases m with
    | zero =>
      rw [hd0 rfl, sum_range_one, ite_eq_left (by lia), corner, ite_eq_right (by lia),
        ite_eq_right (by lia)]
      simp [← mul_smul, hε]
    | succ n =>
      have h3 (t) (ht : t ∈ range (n + 2)) : (-1 : ℤ) ^ t •
          corner a ε g s (n + 1) (face t y) (if t < n + 1 + 1 then n + 1 + 1 - 1 else n + 1 + 1) =
            (-1 : ℤ) ^ n • ((-1 : ℤ) ^ t • s n (face t y)) := by
        rw [ite_eq_left (mem_range.1 ht), Nat.add_sub_cancel, corner, ite_eq_right (by lia),
          ite_eq_left ⟨by lia, rfl⟩, Nat.add_sub_cancel, smul_comm]
      rw [sum_congr rfl h3, ← smul_sum, hd n rfl, smul_add, smul_add, smul_comm ε, ← mul_smul,
        ← mul_smul, ← mul_smul, ← mul_smul]
      congr 2
      · ring
      · linear_combination (-1 : ℤ) ^ n * hε

variable (a ε g s) in
/-- The extension, for the chain `cone a y j`. -/
private def total (m : ℕ) (y : ℕ → Finset ι) (j : ℕ) : V :=
  ε • partialPrism a g m y j + corner a ε g s m y j

private theorem d_total (hε : ε * ε = 1)
    (hg : ∀ m x x', (∀ l ≤ m, x l = x' l) → g m x = g m x')
    (hs : ∀ m x x', (∀ l ≤ m, x l = x' l) → s m x = s m x')
    {m : ℕ} {y : ℕ → Finset ι} {j : ℕ} (h0 : 1 ≤ j) (hj : j ≤ m + 1)
    (hd' : ∀ i ≤ m + 1, d (g (m + 2) (prism a y i)) =
      -ε • ∑ t ∈ range (m + 3), (-1 : ℤ) ^ t • g (m + 1) (face t (prism a y i)))
    (hg0 : g (m + 1) (cone a y 0) = 0)
    (hd0 : m = 0 → d (s 0 y) = partialPrism a g 0 y 1)
    (hd : ∀ n, m = n + 1 → d (s m y) = -ε • (∑ t ∈ range (n + 2), (-1 : ℤ) ^ t • s n (face t y)) +
      partialPrism a g m y (m + 1)) :
    d (total a ε g s (m + 1) y j) =
      ε • coneFaceSum (total a ε g s) m y j + g (m + 1) (cone a y j) := by
  have h1 : coneFaceSum (total a ε g s) m y j = ε • coneFaceSum (partialPrism a g) m y j +
      coneFaceSum (corner a ε g s) m y j := by
    simp only [coneFaceSum, total, smul_add, sum_add_distrib, smul_sum]
    congr 1
    exact sum_congr rfl fun t _ => smul_comm _ _ _
  rw [total, map_add, map_zsmul, d_partialPrism (by lia) hd', d_corner hε hg hs h0 hj hd0 hd, h1,
    hg0, sub_zero, smul_add, smul_add, ← mul_smul ε ε (g _ _), hε, one_smul]
  abel

/-- The places at which `a` is missing. -/
private def jump (a : ι) (m : ℕ) (x : ℕ → Finset ι) : ℕ :=
  #{l ∈ range (m + 1) | a ∉ x l}

private theorem jump_cone {a : ι} {m : ℕ} {x y : ℕ → Finset ι} {j : ℕ} (hj : j ≤ m + 1)
    (hy : ∀ l ≤ m, a ∉ y l) (hx : ∀ l ≤ m, x l = cone a y j l) : jump a m x = j := by
  rw [jump, show ({l ∈ range (m + 1) | a ∉ x l} : Finset ℕ) = range j by
    ext l
    simp only [mem_filter, mem_range]
    grind [cone], card_range]

private theorem exists_cone {a : ι} {m : ℕ} {x : ℕ → Finset ι} (hx : ∀ l < m, x l ⊆ x (l + 1)) :
    ∃ j ≤ m + 1, ∀ l ≤ m, x l = cone a (fun l => (x l).erase a) j l := by
  have hmono : ∀ l l', l ≤ l' → l' ≤ m → x l ⊆ x l' := by
    intro l l' h
    induction l', h using Nat.le_induction with
    | base => exact fun _ => Subset.rfl
    | succ l' h ih => exact fun h' => (ih (by lia)).trans (hx l' (by lia))
  by_cases h : ∃ l ≤ m, a ∈ x l
  · classical
    have h1 := Nat.find_spec h
    refine ⟨Nat.find h, by lia, fun l hl => ?_⟩
    rw [cone]
    split_ifs with h2
    · exact (erase_eq_of_notMem fun h3 => Nat.find_min h h2 ⟨hl, h3⟩).symm
    · exact (insert_erase (hmono _ _ (not_lt.1 h2) hl h1.2)).symm
  · push Not at h
    exact ⟨m + 1, le_rfl, fun l hl => by
      rw [cone, ite_eq_left (by lia), erase_eq_of_notMem (h l hl)]⟩

end Step

section Between

/-- An increasing sequence `x 0, …, x m` of sets between `A` and `B`. -/
private def Between (A B : Finset ι) (m : ℕ) (x : ℕ → Finset ι) : Prop :=
  (∀ l < m, x l ⊆ x (l + 1)) ∧ A ⊆ x 0 ∧ x m ⊆ B

/-- The sequence `x 0, …, x m` starts at `A`, ends at `B` and has no repetitions. -/
private def Full (A B : Finset ι) (m : ℕ) (x : ℕ → Finset ι) : Prop :=
  (∀ l < m, x l ≠ x (l + 1)) ∧ x 0 = A ∧ x m = B

variable {A B : Finset ι} {m : ℕ} {x y : ℕ → Finset ι} {a : ι}

omit [DecidableEq ι] in
private theorem Between.mono (h : Between A B m x) {l l' : ℕ} (hl : l ≤ l') (hm : l' ≤ m) :
    x l ⊆ x l' := by
  induction l', hl using Nat.le_induction with
  | base => exact Subset.rfl
  | succ l' _ ih => exact (ih (by lia)).trans (h.1 l' (by lia))

omit [DecidableEq ι] in
private theorem between_iff :
    IsChainBetween A B (fun r : Fin (m + 1) => x r) ↔ Between A B m x := by
  refine ⟨fun h => ⟨fun l hl => ?_, h.left, h.right⟩, fun h => ⟨fun r r' hr => ?_, h.2.1, h.2.2⟩⟩
  · exact h.monotone (a := ⟨l, by lia⟩) (b := ⟨l + 1, by lia⟩) (Nat.le_succ l)
  · exact h.mono hr (by lia)

omit [DecidableEq ι] in
private theorem full_iff (h : Between A B m x) :
    IsFullChain A B (fun r : Fin (m + 1) => x r) ↔ Full A B m x := by
  refine and_congr_left' ⟨fun h' l hl => ?_, fun h' => ?_⟩
  · exact (h' (a := ⟨l, by lia⟩) (b := ⟨l + 1, by lia⟩) (Nat.lt_succ_self l)).ne
  · exact Fin.strictMono_iff_lt_succ.2 fun j => lt_of_le_of_ne (h.1 j j.2) (h' j j.2)

omit [DecidableEq ι] in
private theorem Between.notMem (h : Between A B m x) (ha : a ∉ B) {l : ℕ} (hl : l ≤ m) :
    a ∉ x l := fun h' => ha (h.2.2 (h.mono hl le_rfl h'))

omit [DecidableEq ι] in
private theorem Between.face (h : Between A B (m + 1) x) (t : ℕ) :
    Between A B m (face t x) := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · grind [FlagExtension.face, h.1 l (by lia), h.1 (l + 1) (by lia)]
  · have := h.1 0 (by lia)
    grind [FlagExtension.face, h.2.1]
  · have := h.1 m (by lia)
    grind [FlagExtension.face, h.2.2]

private theorem Between.prism (h : Between A B m y) {i : ℕ} (hi : i ≤ m) :
    Between A (insert a B) (m + 1) (prism a y i) := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · have := h.mono (l := l - 1) (l' := l)
    have := h.mono (l := l) (l' := l + 1)
    grind [FlagExtension.prism]
  · grind [FlagExtension.prism, h.2.1]
  · grind [FlagExtension.prism, h.2.2]

private theorem not_full_prism (h : Between A B m y) (ha : a ∉ B) (h' : ¬ Full A B m y) {i : ℕ}
    (hi : i ≤ m) : ¬ Full A (insert a B) (m + 1) (prism a y i) := by
  rintro ⟨h1, h2, h3⟩
  refine h' ⟨fun l hl hl' => ?_, by simpa [prism] using h2, ?_⟩
  · rcases lt_or_ge l i with h4 | h4
    · exact h1 l (by lia) (by grind [prism])
    · exact h1 (l + 1) (by lia) (by grind [prism])
  · have h4 := h.notMem ha le_rfl
    rw [prism, ite_eq_right (by lia), Nat.add_sub_cancel] at h3
    rw [← erase_insert h4, h3, erase_insert ha]

private theorem Between.cone_zero (h : Between A B m y) :
    Between A (insert a B) m (cone a y 0) := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · grind [cone, h.1 l hl]
  · grind [cone, h.2.1]
  · grind [cone, h.2.2]

private theorem not_full_cone_zero (hA : a ∉ A) : ¬ Full A B m (cone a y 0) := fun h =>
  hA (h.2.1 ▸ by simp [cone])

end Between

section Induction

/-- A function on finite chains as a function on sequences. -/
private def onSeq (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) (m : ℕ) (x : ℕ → Finset ι) : V :=
  g m fun r => x r

omit [DecidableEq ι] [AddCommGroup V] in
private theorem onSeq_congr (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) (m : ℕ)
    (x x' : ℕ → Finset ι) (h : ∀ l ≤ m, x l = x' l) : onSeq g m x = onSeq g m x' :=
  congrArg (g m) (funext fun r => h r (by lia))

/-- A finite chain as a sequence. -/
private def toSeq {m : ℕ} (x : Fin (m + 1) → Finset ι) (l : ℕ) : Finset ι :=
  x ⟨min l m, by lia⟩

omit [DecidableEq ι] in
private theorem toSeq_val {m : ℕ} (x : Fin (m + 1) → Finset ι) :
    (fun r : Fin (m + 1) => toSeq x r) = x :=
  funext fun r => congrArg x (Fin.ext (min_eq_left (by lia)))

omit [DecidableEq ι] in
private theorem faceSum_onSeq (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) (m : ℕ)
    (x : ℕ → Finset ι) : faceSum (g m) (fun r : Fin (m + 2) => x r) =
      ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t • onSeq g m (face t x) := by
  rw [sum_range]
  refine sum_congr rfl fun t _ => congrArg _ (congrArg (g m) (funext fun r => ?_))
  rw [Function.comp, face]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]; rfl

/-- A cochain `g` on the chains between `A` and `B` with values in `V` that is zero on the chains
which are not full and that satisfies the cocycle condition with the sign `ε`. -/
private structure IsCocycle (d : V →+ V) (ε : ℤ) (A B : Finset ι)
    (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) : Prop where
  zero : ∀ m x, Between A B m x → ¬ Full A B m x → onSeq g m x = 0
  d_zero : ∀ x, Between A B 0 x → d (onSeq g 0 x) = 0
  d_succ : ∀ m x, Between A B (m + 1) x → d (onSeq g (m + 1) x) =
    -ε • ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t • onSeq g m (face t x)

/-- A cochain `s` that is zero on the chains which are not full, with coboundary `g`. -/
private structure IsPrimitive (d : V →+ V) (ε : ℤ) (A B : Finset ι)
    (g s : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) : Prop where
  zero : ∀ m x, Between A B m x → ¬ Full A B m x → onSeq s m x = 0
  d_zero : ∀ x, Between A B 0 x → d (onSeq s 0 x) = onSeq g 0 x
  d_succ : ∀ m x, Between A B (m + 1) x → d (onSeq s (m + 1) x) =
    ε • (∑ t ∈ range (m + 2), (-1 : ℤ) ^ t • onSeq s m (face t x)) + onSeq g (m + 1) x

variable {d : V →+ V} {ε : ℤ} {A B : Finset ι} {a : ι}
  {g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}

/-- The alternating sum over the prism, as a function on finite chains. -/
private def prismSum (a : ι) (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) (m : ℕ)
    (y : Fin (m + 1) → Finset ι) : V :=
  partialPrism a (onSeq g) m (toSeq y) (m + 1)

private theorem partialPrism_congr {m j : ℕ} (hj : j ≤ m + 1) {y y' : ℕ → Finset ι}
    (h : ∀ l ≤ m, y l = y' l) :
    partialPrism a (onSeq g) m y j = partialPrism a (onSeq g) m y' j :=
  sum_congr rfl fun i hi => congrArg _ <| onSeq_congr g _ _ _ fun _ _ => by grind [prism]

private theorem onSeq_prismSum (m : ℕ) (y : ℕ → Finset ι) :
    onSeq (prismSum a g) m y = partialPrism a (onSeq g) m y (m + 1) :=
  partialPrism_congr le_rfl fun _ hl => congrArg y (min_eq_left hl)

private theorem IsCocycle.prismSum (h : IsCocycle d ε A (insert a B) g) (hAB : A ⊆ B)
    (ha : a ∉ B) : IsCocycle d (-ε) A B (prismSum a g) where
  zero m y hy hy' := by
    rw [onSeq_prismSum]
    refine sum_eq_zero fun i hi => ?_
    rw [h.zero _ _ (hy.prism (by grind)) (not_full_prism hy ha hy' (by grind)), smul_zero]
  d_zero y hy := by
    rw [onSeq_prismSum, d_partialPrism_zero le_rfl (h.d_succ _ _ (hy.prism le_rfl)),
      h.zero _ _ hy.cone_zero (not_full_cone_zero fun h => ha (hAB h)),
      onSeq_congr g 0 (cone a y (0 + 1)) y (by simp [cone]),
      h.zero 0 y ⟨hy.1, hy.2.1, hy.2.2.trans (subset_insert _ _)⟩ fun h' =>
        hy.notMem ha le_rfl (h'.2.2 ▸ mem_insert_self _ _), sub_zero, smul_zero]
  d_succ m y hy := by
    rw [onSeq_prismSum, d_partialPrism le_rfl fun i hi => h.d_succ _ _ (hy.prism hi),
      h.zero _ _ hy.cone_zero (not_full_cone_zero fun h => ha (hAB h)),
      onSeq_congr g (m + 1) (cone a y (m + 1 + 1)) y (fun _ _ => ite_eq_left (by lia)),
      h.zero _ y ⟨hy.1, hy.2.1, hy.2.2.trans (subset_insert _ _)⟩ fun h' =>
        hy.notMem ha le_rfl (h'.2.2 ▸ mem_insert_self _ _), sub_zero, smul_zero, add_zero, neg_neg]
    refine congrArg _ (sum_congr rfl fun t ht => ?_)
    rw [onSeq_prismSum, ite_eq_left (by grind)]
    rfl

/-- The primitive for `A` and `insert a B`, constructed from one for `A` and `B`. -/
private def extend (a : ι) (ε : ℤ) (g s : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) (m : ℕ)
    (x : Fin (m + 1) → Finset ι) : V :=
  total a ε (onSeq g) (onSeq s) m (fun l => (toSeq x l).erase a) (jump a m (toSeq x))

variable {s : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}

private theorem onSeq_extend {m : ℕ} {x y : ℕ → Finset ι} {j : ℕ} (hj : j ≤ m + 1)
    (hy : ∀ l ≤ m, a ∉ y l) (hx : ∀ l ≤ m, x l = cone a y j l) :
    onSeq (extend a ε g s) m x = total a ε (onSeq g) (onSeq s) m y j := by
  have h1 (l) (hl : l ≤ m) : toSeq (fun r : Fin (m + 1) => x r) l = x l :=
    congrArg x (min_eq_left hl)
  have h2 (l) (hl : l ≤ m) : (toSeq (fun r : Fin (m + 1) => x r) l).erase a = y l := by
    rw [h1 l hl, hx l hl, cone]
    split_ifs
    exacts [erase_eq_of_notMem (hy l hl), erase_insert (hy l hl)]
  rw [onSeq, extend, jump_cone hj hy fun l hl => (h1 l hl).trans (hx l hl), total, total,
    partialPrism_congr hj h2, corner, corner, partialPrism_congr le_rfl h2,
    onSeq_congr s (m - 1) _ y fun l hl => h2 l (by lia)]

private theorem total_eq_zero (hg : IsCocycle d ε A (insert a B) g)
    (hs : IsPrimitive d (-ε) A B (prismSum a g) s) (ha : a ∉ B) {m : ℕ} {y : ℕ → Finset ι}
    (hy : Between A B m y) {j : ℕ} (hj : j ≤ m + 1)
    (h : j = 0 ∨ j = m + 1 ∨ y 0 ≠ A ∨ y m ≠ B ∨ ∃ l < m, y l = y (l + 1) ∧ l + 1 ≠ j) :
    total a ε (onSeq g) (onSeq s) m y j = 0 := by
  by_cases h1 : j = 0
  · subst h1
    simp [total, partialPrism, corner]
    lia
  by_cases h2 : j = m + 1
  · subst h2
    simp [total, corner]
  have h3 : ¬ Full A B m y := by
    rintro ⟨h4, h5, h6⟩
    grind
  have h4 : partialPrism a (onSeq g) m y j = 0 := sum_eq_zero fun i hi => by
    rw [hg.zero _ _ (hy.prism (by grind)) (not_full_prism hy ha h3 (by grind)), smul_zero]
  rw [total, h4, corner, ite_eq_right h2, smul_zero, zero_add]
  split_ifs with h5
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    have h6 := hy.1 n (by lia)
    rw [Nat.add_sub_cancel, hs.zero n y ⟨fun l hl => hy.1 l (by lia), hy.2.1, h6.trans hy.2.2⟩,
      smul_zero]
    rintro ⟨h7, h8, h9⟩
    have h10 : y (n + 1) = B := hy.2.2.antisymm (h9 ▸ h6)
    grind
  · rfl

private theorem IsPrimitive.extend (hε : ε * ε = 1) (hg : IsCocycle d ε A (insert a B) g)
    (hAB : A ⊆ B) (hs : IsPrimitive d (-ε) A B (prismSum a g) s) (ha : a ∉ B) :
    IsPrimitive d ε A (insert a B) g (extend a ε g s) := by
  have key {m : ℕ} {x : ℕ → Finset ι} (hx : Between A (insert a B) m x) :
      ∃ (y : ℕ → Finset ι) (j : ℕ), j ≤ m + 1 ∧ (∀ l ≤ m, x l = cone a y j l) ∧
        Between A B m y := by
    obtain ⟨j, hj, h⟩ := exists_cone hx.1
    refine ⟨_, j, hj, h, fun l hl => erase_subset_erase _ (hx.1 l hl), fun i hi => ?_, ?_⟩
    · exact mem_erase.2 ⟨fun h => ha (hAB (h ▸ hi)), hx.2.1 hi⟩
    · exact (erase_subset_erase _ hx.2.2).trans (erase_insert_subset _ _)
  refine ⟨fun m x hx hx' => ?_, fun x hx => ?_, fun m x hx => ?_⟩
  · obtain ⟨y, j, hj, h, hy⟩ := key hx
    rw [onSeq_extend hj (fun l hl => hy.notMem ha hl) h]
    refine total_eq_zero hg hs ha hy hj ?_
    by_contra! h'
    refine hx' ⟨fun l hl => ?_, ?_, ?_⟩
    · rw [h l (by lia), h (l + 1) (by lia)]
      have h3 := hy.notMem ha (show l ≤ m by lia)
      have h4 := hy.notMem ha (show l + 1 ≤ m by lia)
      have h5 := h'.2.2.2.2 l hl
      clear key hg hs h hx hx'
      intro h6
      simp only [cone] at h6
      split_ifs at h6 with h7 h8 h8
      · lia
      · exact h3 (h6 ▸ mem_insert_self _ _)
      · lia
      · have := h5 (by rw [← erase_insert h3, h6, erase_insert h4])
        lia
    · grind [cone]
    · grind [cone]
  · obtain ⟨y, j, hj, h, hy⟩ := key hx
    have h1 := hy.notMem ha le_rfl
    have h2 := h 0 le_rfl
    rw [onSeq_extend hj (fun l hl => hy.notMem ha hl) h,
      total_eq_zero hg hs ha hy hj (by lia), map_zero, hg.zero _ _ hx]
    rintro ⟨-, h3, h4⟩
    exact ha (hAB (h3 ▸ h4 ▸ mem_insert_self a B))
  · obtain ⟨y, j, hj, h, hy⟩ := key hx
    have h1 : ∑ t ∈ range (m + 2), (-1 : ℤ) ^ t •
        onSeq (FlagExtension.extend a ε g s) m (face t x) =
          coneFaceSum (total a ε (onSeq g) (onSeq s)) m y j := by
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      rw [onSeq_extend (y := face t y) (j := if t < j then j - 1 else j) (by split_ifs <;> lia)
        (fun l hl => (hy.face t).notMem ha hl) fun l hl => ?_]
      rw [← face_cone, face, face]
      split_ifs
      exacts [h l (by lia), h (l + 1) (by lia)]
    have hd (i) (hi : i ≤ m + 1) := hg.d_succ _ _ (hy.prism hi)
    rw [onSeq_extend hj (fun l hl => hy.notMem ha hl) h, h1, onSeq_congr g _ _ _ h]
    by_cases h0 : j = 0
    · subst h0
      rw [hg.zero _ _ hy.cone_zero (not_full_cone_zero fun h => ha (hAB h))]
      simp [total, partialPrism, corner, coneFaceSum]
      grind
    by_cases h0' : j = m + 2
    · subst h0'
      rw [onSeq_congr g (m + 1) (cone a y (m + 2)) y fun _ _ => ite_eq_left (by lia),
        hg.zero _ y ⟨hy.1, hy.2.1, hy.2.2.trans (subset_insert _ _)⟩ fun h' =>
          hy.notMem ha le_rfl (h'.2.2 ▸ mem_insert_self _ _), coneFaceSum,
        sum_eq_zero fun t ht => ?_]
      · simp [total, corner]
      · rw [ite_eq_left (by grind)]
        simp [total, corner]
    have hy' : Between A B m y :=
      ⟨fun l hl => hy.1 l (by lia), hy.2.1, (hy.1 m (by lia)).trans hy.2.2⟩
    refine d_total hε (onSeq_congr g) (onSeq_congr s) (by lia) (by lia) hd
      (hg.zero _ _ hy.cone_zero (not_full_cone_zero fun h => ha (hAB h))) ?_ ?_
    · rintro rfl
      rw [hs.d_zero y hy', onSeq_prismSum]
    · rintro n rfl
      rw [hs.d_succ n y hy', onSeq_prismSum]

variable {k : ℕ} {e : Fin (k + 1) → ι}

private theorem flag_insertAt (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    flag A (fun l => e (PermutationSum.insertAt i σ l)) =
      fun r : Fin (k + 2) => prism (e 0) (toSeq (flag A fun l => e (σ l).succ)) i r := by
  funext r
  ext x
  have h1 (l : Fin k) : (i.succAbove l : ℕ) = if (l : ℕ) < i then (l : ℕ) else l + 1 := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> rfl
  simp only [mem_flag, Fin.exists_iff_succAbove i, PermutationSum.insertAt_self,
    PermutationSum.insertAt_succAbove, prism, toSeq, Fin.lt_def, Fin.val_castSucc, h1]
  split_ifs with h2
  · rw [mem_flag]
    simp only [Fin.lt_def, Fin.val_castSucc]
    grind
  · rw [mem_insert, mem_flag]
    simp only [Fin.lt_def, Fin.val_castSucc]
    grind

private theorem signedFlagSum_prismSum :
    signedFlagSum (prismSum (e 0) g k) A (fun l => e l.succ) = signedFlagSum (g (k + 1)) A e := by
  rw [signedFlagSum, signedFlagSum,
    PermutationSum.sum_insertAt fun σ => g (k + 1) (flag A fun l => e (σ l))]
  simp only [prismSum, partialPrism, sum_range, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  rw [smul_comm, flag_insertAt]
  rfl

private theorem extend_flag (he : Function.Injective e) (hA : ∀ l, e l ∉ A)
    (hg : IsCocycle d ε A (insert (e 0) B) g) (hB : B = A ∪ univ.image fun l : Fin k => e l.succ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    extend (e 0) ε g s (k + 1) (flag A fun l => e (σ l)) =
      if σ (Fin.last k) = 0 then (-1 : ℤ) ^ k • s k (flag A fun l => e (σ l.castSucc)) else 0 := by
  set p := σ.symm 0 with hp
  have hσp : σ p = 0 := σ.apply_symm_apply 0
  let x := toSeq (flag A fun l => e (σ l))
  let y (l : ℕ) : Finset ι := (x l).erase (e 0)
  have hx (l : ℕ) (hl : l ≤ k + 1) (i : ι) :
      i ∈ x l ↔ i ∈ A ∨ ∃ r : Fin (k + 1), (r : ℕ) < l ∧ e (σ r) = i := by
    simp only [x, toSeq, mem_flag, Fin.lt_def, Fin.val_castSucc, min_eq_left hl]
  have hmem (l : ℕ) (hl : l ≤ k + 1) : e 0 ∈ x l ↔ (p : ℕ) < l := by
    rw [hx l hl, or_iff_right (hA 0)]
    refine ⟨fun ⟨r, h, h'⟩ => ?_, fun h => ⟨p, h, by rw [hσp]⟩⟩
    rwa [hp, ← he h', σ.symm_apply_apply]
  have hcone (l) (hl : l ≤ k + 1) : x l = cone (e 0) y (p + 1) l := by
    rw [cone]
    split_ifs with h
    · exact (erase_eq_of_notMem fun h' => by have := (hmem l hl).1 h'; lia).symm
    · exact (insert_erase ((hmem l hl).2 (by lia))).symm
  have hy : Between A B (k + 1) y := by
    refine ⟨fun l hl => erase_subset_erase _ fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hx _ (by lia)] at hi ⊢
      exact hi.imp_right fun ⟨r, h, h'⟩ => ⟨r, by lia, h'⟩
    · exact mem_erase.2 ⟨fun h => hA 0 (h ▸ hi), (hx 0 (by lia) i).2 (Or.inl hi)⟩
    · obtain ⟨h1, h2⟩ := mem_erase.1 hi
      rw [hB, mem_union, mem_image]
      refine ((hx _ le_rfl i).1 h2).imp_right ?_
      rintro ⟨r, -, rfl⟩
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 fun h => h1 (congrArg e h)
      exact ⟨l, mem_univ _, congrArg e hl⟩
  have hstep : y p = y (p + 1) := by
    ext i
    simp only [y, mem_erase, hx _ p.2, hx _ p.2.le]
    refine and_congr_right fun h1 => or_congr_right ⟨fun ⟨r, h, h'⟩ => ⟨r, by lia, h'⟩, ?_⟩
    rintro ⟨r, h, rfl⟩
    refine ⟨r, lt_of_le_of_ne (by lia) fun h2 => h1 ?_, rfl⟩
    rw [Fin.ext h2, hσp]
  have hB0 : e 0 ∉ B := fun h => by
    rw [hB, mem_union, or_iff_right (hA 0), mem_image] at h
    obtain ⟨l, -, h⟩ := h
    exact Fin.succ_ne_zero l (he h)
  have h1 := onSeq_extend (ε := ε) (g := g) (s := s) (m := k + 1) (x := x) (by lia)
    (fun l _ => notMem_erase _ _) hcone
  have h2 : partialPrism (e 0) (onSeq g) (k + 1) y (p + 1) = 0 := sum_eq_zero fun i hi => by
    rw [hg.zero _ _ (hy.prism (by grind)) (not_full_prism hy hB0 (fun h => h.1 p p.2 hstep)
      (by grind)), smul_zero]
  have h3 : p = Fin.last k ↔ σ (Fin.last k) = 0 := by rw [hp, Equiv.symm_apply_eq, eq_comm]
  simp only [← h3]
  rw [← toSeq_val (flag A fun l => e (σ l))]
  refine h1.trans ?_
  rw [total, h2, smul_zero, zero_add, corner, ite_eq_right (by lia)]
  refine ite_congr (propext ⟨fun h => Fin.ext (by simpa using h.2), fun h => ⟨by lia, by simp [h]⟩⟩)
    (fun h => congrArg _ (congrArg (s k) (funext fun r => ?_))) fun _ => rfl
  have h4 (i) : i ∈ x r ↔ i ∈ flag A (fun l => e (σ l.castSucc)) r := by
    rw [hx r (by lia), mem_flag]
    exact or_congr_right ⟨fun ⟨r', h5, h6⟩ => ⟨⟨r', by lia⟩, h5, h6⟩,
      fun ⟨l, h5, h6⟩ => ⟨l.castSucc, h5, h6⟩⟩
  ext i
  rw [mem_erase, h4, and_iff_right_iff_imp]
  rintro h5 rfl
  have := (hmem r (by lia)).1 ((h4 _).2 h5)
  rw [h, Fin.val_last] at this
  lia

private theorem signedFlagSum_extend (he : Function.Injective e) (hA : ∀ l, e l ∉ A)
    (hg : IsCocycle d ε A (insert (e 0) B) g) (hB : B = A ∪ univ.image fun l : Fin k => e l.succ) :
    signedFlagSum (extend (e 0) ε g s (k + 1)) A e = signedFlagSum (s k) A fun l => e l.succ := by
  have h1 (σ : Equiv.Perm (Fin (k + 1))) : σ (Fin.last k) = 0 ↔ ∀ l : Fin k, σ l.castSucc ≠ 0 := by
    constructor
    · intro h l h'
      exact (Fin.castSucc_lt_last l).ne (σ.injective (h'.trans h.symm))
    · intro h
      obtain ⟨r, hr⟩ := σ.surjective 0
      rcases Fin.eq_castSucc_or_eq_last r with ⟨l, rfl⟩ | rfl
      exacts [(h l hr).elim, hr]
  rw [signedFlagSum]
  simp only [extend_flag he hA hg hB, h1]
  rw [PermutationSum.sum_last fun f => if ∀ l, f l ≠ 0 then
    (-1 : ℤ) ^ k • s k (flag A fun l => e (f l)) else 0]
  refine (Fintype.sum_eq_single 0 fun j hj => ?_).trans ?_
  swap
  · simp only [Fin.succAbove_zero, Fin.succ_ne_zero, ne_eq, not_false_eq_true, implies_true,
      ite_true, Fin.val_zero, zero_add, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [smul_comm, ← mul_smul ((-1 : ℤ) ^ k), ← mul_pow]
    simp
  · refine smul_eq_zero_of_right _ (sum_eq_zero fun σ _ => smul_eq_zero_of_right _ ?_)
    refine ite_eq_right fun h => ?_
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj.symm
    exact h (σ.symm i) (by simpa using hi)

private theorem exists_isPrimitive {k : ℕ} {e : Fin k → ι} (he : Function.Injective e)
    (hA : ∀ l, e l ∉ A) {ε : ℤ} (hε : ε * ε = 1) {g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}
    (hg : IsCocycle d ε A (A ∪ univ.image e) g) {f : V} (hf : d f = signedFlagSum (g k) A e) :
    ∃ s, IsPrimitive d ε A (A ∪ univ.image e) g s ∧ signedFlagSum (s k) A e = f := by
  induction k generalizing ε g with
  | zero =>
    have hB : A ∪ univ.image e = A := by simp
    rw [hB] at hg ⊢
    rw [signedFlagSum_zero] at hf
    have hx {m : ℕ} {x : ℕ → Finset ι} (hx : Between A A m x) (l) (hl : l ≤ m) : x l = A :=
      ((hx.mono hl le_rfl).trans hx.2.2).antisymm (hx.2.1.trans (hx.mono (Nat.zero_le _) hl))
    have hx' {m : ℕ} {x : ℕ → Finset ι} (hx' : Between A A (m + 1) x) : ¬ Full A A (m + 1) x :=
      fun h => h.1 0 (by lia) ((hx hx' 0 (by lia)).trans (hx hx' 1 (by lia)).symm)
    refine ⟨fun m _ => if m = 0 then f else 0, ⟨fun m x h h' => ?_, fun x h => ?_, fun m x h => ?_⟩,
      signedFlagSum_zero _ _ _⟩
    · refine ite_eq_right fun hm => h' ?_
      subst hm
      exact ⟨fun l hl => by lia, hx h 0 le_rfl, hx h 0 le_rfl⟩
    · refine hf.trans (congrArg (g 0) (funext fun r => (hx h r (by lia)).symm))
    · rw [hg.zero _ _ h (hx' h), add_zero, onSeq, ite_eq_right (by lia), map_zero]
      refine (smul_eq_zero_of_right _ ?_).symm
      cases m with
      | zero => simp [onSeq, sum_range_succ]
      | succ m => simp [onSeq]
  | succ k ih =>
    have hB : A ∪ univ.image e = insert (e 0) (A ∪ univ.image fun l : Fin k => e l.succ) := by
      ext x
      simp only [mem_union, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert]
      grind
    have ha : e 0 ∉ A ∪ univ.image fun l : Fin k => e l.succ := by
      simp only [mem_union, hA, mem_image, mem_univ, true_and, false_or, not_exists]
      exact fun l h => Fin.succ_ne_zero l (he h)
    rw [hB] at hg ⊢
    obtain ⟨s, hs, hs'⟩ := ih (e := fun l => e l.succ) (fun _ _ h => Fin.succ_injective _ (he h))
      (fun l => hA _) (ε := -ε) (by simpa using hε) (hg.prismSum subset_union_left ha)
      (by rw [signedFlagSum_prismSum, hf])
    exact ⟨_, hs.extend hε hg subset_union_left ha,
      (signedFlagSum_extend he hA hg rfl).trans hs'⟩

end Induction

end FlagExtension

omit [DecidableEq ι] in
/-- A chain between `A` and `B` stays between `A` and `B` after composition with an increasing
map. -/
theorem IsChainBetween.comp_monotone {A B : Finset ι} {l m : ℕ} {x : Fin (m + 1) → Finset ι}
    (hx : IsChainBetween A B x) {β : Fin (l + 1) → Fin (m + 1)} (hβ : Monotone β) :
    IsChainBetween A B (x ∘ β) :=
  ⟨hx.monotone.comp hβ, hx.left.trans (hx.monotone (Fin.zero_le _)),
    (hx.monotone (Fin.le_last _)).trans hx.right⟩

omit [DecidableEq ι] in
/-- The faces of a chain between `A` and `B` lie between `A` and `B`. -/
theorem IsChainBetween.comp_succAbove {A B : Finset ι} {m : ℕ} {x : Fin (m + 2) → Finset ι}
    (hx : IsChainBetween A B x) (t : Fin (m + 2)) : IsChainBetween A B (x ∘ t.succAbove) :=
  hx.comp_monotone (Fin.strictMono_succAbove t).monotone

/-- The flags of the rearrangements of `e` are chains between `A` and `A ∪ {e 0, …, e (k - 1)}`. -/
private theorem isChainBetween_flag {k : ℕ} (A : Finset ι) (e : Fin k → ι)
    (σ : Equiv.Perm (Fin k)) : IsChainBetween A (A ∪ univ.image e) (flag A fun l => e (σ l)) :=
  ⟨monotone_flag _ _, (flag_zero _ _).ge, (flag_perm_last _ _ _).le⟩

omit [DecidableEq ι] in
/-- The function `familyFaceSum g m` depends only on the values of `g` at chains between `A` and `B`
if it is applied to such a chain. -/
private theorem familyFaceSum_congr {A B : Finset ι} {g g' : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}
    (h : ∀ m x, IsChainBetween A B x → g m x = g' m x) :
    ∀ (m : ℕ) (x : Fin (m + 1) → Finset ι), IsChainBetween A B x →
      familyFaceSum g m x = familyFaceSum g' m x
  | 0, _, _ => rfl
  | m + 1, x, hx => by
    simp only [familyFaceSum, faceSum]
    exact sum_congr rfl fun t _ => congrArg _ (h m _ (hx.comp_succAbove t))

omit [DecidableEq ι] in
private theorem familyFaceSum_add (g g' : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) :
    ∀ (m : ℕ) (x : Fin (m + 1) → Finset ι), familyFaceSum (fun m x => g m x + g' m x) m x =
      familyFaceSum g m x + familyFaceSum g' m x
  | 0, _ => (add_zero 0).symm
  | m + 1, x => by simp only [familyFaceSum, faceSum, smul_add, sum_add_distrib]

omit [DecidableEq ι] in
private theorem faceSum_familyFaceSum (g : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V) :
    ∀ m : ℕ, faceSum (familyFaceSum g m) = 0
  | 0 => by funext x; simp [familyFaceSum, faceSum]
  | m + 1 => faceSum_faceSum (g m)

omit [DecidableEq ι] in
open FlagExtension in
private theorem isCocycle_defect {A B : Finset ι} {d : V →+ V} (hd : ∀ v, d (d v) = 0)
    {c : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}
    (hc : ∀ m x, IsChainBetween A B x → ¬ IsFullChain A B x → d (c m x) = familyFaceSum c m x) :
    IsCocycle d 1 A B fun m x => familyFaceSum c m x - d (c m x) where
  zero m x h h' := sub_eq_zero.2 (hc m _ (between_iff.2 h) (mt (full_iff h).1 h')).symm
  d_zero x _ := by simp [onSeq, familyFaceSum, hd]
  d_succ m x _ := by
    have h := congrFun (faceSum_familyFaceSum c m) fun r : Fin (m + 2) => x r
    rw [← faceSum_onSeq]
    change d (faceSum (c m) _ - d _) = _
    simp only [faceSum, smul_sub, sum_sub_distrib, map_sub, hd, map_sum, map_zsmul,
      Pi.zero_apply] at h ⊢
    rw [h]
    simp

open FlagExtension in
/-- Extension of a chain map from the boundary of a cube to the cube. Let `e` list distinct elements
that are not in `A`. Let `c` be a family of functions on chains of sets that satisfies the equation
`d (c m x) = familyFaceSum c m x` for the chains `x` between `A` and `A ∪ {e 0, …, e (k - 1)}` that
are not full. Let `f` be an element whose differential is the signed sum of the values of
`familyFaceSum c` at the flags of the rearrangements of `e`. Then the values of `c` at the full
chains can be changed such that the equation holds for all chains and the signed sum of the values
of `c` is `f`. -/
theorem exists_extension_of_signedFlagSum {k : ℕ} {A : Finset ι} {e : Fin k → ι}
    (he : Function.Injective e) (hA : ∀ l, e l ∉ A) {d : V →+ V} (hd : ∀ v, d (d v) = 0)
    {c : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V}
    (hc : ∀ m x, IsChainBetween A (A ∪ univ.image e) x → ¬ IsFullChain A (A ∪ univ.image e) x →
      d (c m x) = familyFaceSum c m x)
    {f : V} (hf : d f = signedFlagSum (familyFaceSum c k) A e) :
    ∃ c' : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → V,
      (∀ m x, ¬ IsFullChain A (A ∪ univ.image e) x → c' m x = c m x) ∧
      (∀ m x, IsChainBetween A (A ∪ univ.image e) x → d (c' m x) = familyFaceSum c' m x) ∧
      signedFlagSum (c' k) A e = f := by
  classical
  obtain ⟨s, hs, hs'⟩ := exists_isPrimitive he hA (one_mul 1) (isCocycle_defect hd hc)
    (f := f - signedFlagSum (c k) A e) (by
      simp only [signedFlagSum, map_sub, hf, map_sum, map_zsmul, smul_sub, sum_sub_distrib])
  have hs0 (m) (x : Fin (m + 1) → Finset ι) (hx : IsChainBetween A (A ∪ univ.image e) x)
      (hx' : ¬ IsFullChain A (A ∪ univ.image e) x) : s m x = 0 := by
    rw [← toSeq_val x] at hx hx' ⊢
    exact hs.zero m _ (between_iff.1 hx) (mt (full_iff (between_iff.1 hx)).2 hx')
  have hs1 (m) (x : Fin (m + 1) → Finset ι) (hx : IsChainBetween A (A ∪ univ.image e) x) :
      d (s m x) = familyFaceSum s m x + (familyFaceSum c m x - d (c m x)) := by
    rw [← toSeq_val x] at hx ⊢
    cases m with
    | zero => exact (hs.d_zero _ (between_iff.1 hx)).trans (zero_add _).symm
    | succ m =>
      refine (hs.d_succ _ _ (between_iff.1 hx)).trans ?_
      rw [one_smul, ← faceSum_onSeq]
      rfl
  let c' (m : ℕ) (x : Fin (m + 1) → Finset ι) : V :=
    if IsFullChain A (A ∪ univ.image e) x then c m x + s m x else c m x
  have hc' (m) (x : Fin (m + 1) → Finset ι) (hx : IsChainBetween A (A ∪ univ.image e) x) :
      c' m x = c m x + s m x := by
    by_cases h : IsFullChain A (A ∪ univ.image e) x
    · exact ite_eq_left h
    · rw [hs0 m x hx h, add_zero]
      exact ite_eq_right h
  refine ⟨c', fun m x h => ite_eq_right h, fun m x hx => ?_, ?_⟩
  · rw [hc' m x hx, familyFaceSum_congr hc' m x hx, familyFaceSum_add, map_add, hs1 m x hx]
    abel
  · rw [signedFlagSum_congr (g' := fun x => c k x + s k x) A fun σ =>
      hc' k _ (isChainBetween_flag A e σ)]
    simp only [signedFlagSum, smul_add, sum_add_distrib] at hs' ⊢
    rw [hs']
    abel

end HigherAlgebra
