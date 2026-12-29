module

public import HigherAlgebra.DGCategory.Nerve.Subsets
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Decreasing enumerations of subsets with given ends

Let `I` be a subset of `Fin (n + 1)` with least element `a` and greatest element `b`. The elements
of `I` strictly between `a` and `b` are listed in decreasing order, `e 0 > e 1 > … > e (m - 1)`.
This order fits the signs of the differential graded nerve: the sign of the term for `e j` in the
boundary of a family is `(-1) ^ (j + 1)`, see `Enumerates.signAt_eq`. The lists for `I` without
`e j`, for the part of `I` above `e j` and for the part below `e j` are obtained from `e` by
leaving out entries.
-/

@[expose] public section

open Finset

namespace HigherAlgebra.DGNerve

variable {m n : ℕ}

/-- The list `e` consists of the elements of `I` strictly between `a` and `b`, in decreasing
order. The other elements of `I` are `a` and `b`. -/
structure Enumerates (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (e : Fin m → Fin (n + 1)) :
    Prop where
  /-- The order is decreasing. -/
  strictAnti : StrictAnti e
  /-- The entries lie between `a` and `b`. -/
  between (l : Fin m) : a < e l ∧ e l < b
  /-- The set consists of `a`, `b` and the entries. -/
  eq : I = {a, b} ∪ univ.image e

/-- A subset of degree `m` has a decreasing enumeration. -/
theorem HasEnds.exists_enumerates {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (h : HasEnds I a b (m : ℤ)) : ∃ e : Fin m → Fin (n + 1), Enumerates I a b e := by
  have hI : I = {a, b} ∪ DGNerve.between I a b := by
    ext x
    have := h.2.2.2.1 x
    have := h.1
    have := h.2.1
    grind
  have hK : #(DGNerve.between I a b) = m := by
    have h1 := h.2.2.2.2
    rw [hI, card_union_of_disjoint (by grind [disjoint_left]), card_pair h.2.2.1.ne] at h1
    push_cast at h1
    lia
  refine ⟨fun l => (DGNerve.between I a b).orderEmbOfFin hK l.rev, fun l l' hl =>
    (OrderEmbedding.strictMono _) (Fin.rev_lt_rev.2 hl), fun l =>
    (mem_filter.1 (orderEmbOfFin_mem _ hK l.rev)).2, hI.trans (congrArg _ ?_)⟩
  apply coe_injective
  rw [← range_orderEmbOfFin _ hK, coe_image, coe_univ, Set.image_univ]
  exact (Fin.rev_surjective.range_comp _).symm

namespace Enumerates

variable {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {e : Fin m → Fin (n + 1)}

/-- The elements of an enumerated set. -/
theorem mem_iff (h : Enumerates I a b e) {x : Fin (n + 1)} :
    x ∈ I ↔ (x = a ∨ x = b) ∨ ∃ l, e l = x := by
  rw [h.eq]
  simp [or_assoc]

/-- An enumerated set has the ends `a` and `b`, and its degree is the length of the list. -/
theorem hasEnds (h : Enumerates I a b e) (hab : a < b) : HasEnds I a b (m : ℤ) := by
  refine ⟨h.mem_iff.2 (by simp), h.mem_iff.2 (by simp), hab, fun i hi => ?_, ?_⟩
  · rcases h.mem_iff.1 hi with (rfl | rfl) | ⟨l, rfl⟩
    exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩, ⟨(h.between l).1.le, (h.between l).2.le⟩]
  · rw [h.eq, card_union_of_disjoint, card_image_of_injective _ h.strictAnti.injective,
      card_pair hab.ne]
    · rw [card_univ, Fintype.card_fin]
      push_cast
      lia
    · rw [disjoint_right]
      intro x hx hx'
      obtain ⟨l, -, rfl⟩ := mem_image.1 hx
      have := h.between l
      grind

/-- The range of the list. -/
theorem range_eq (h : Enumerates I a b e) : Set.range e = {x | x ∈ I ∧ a < x ∧ x < b} := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨h.mem_iff.2 (Or.inr ⟨l, rfl⟩), h.between l⟩
  · rintro ⟨h1, h2, h3⟩
    exact (h.mem_iff.1 h1).resolve_left (by grind)

/-- The enumeration is unique. -/
theorem unique {e' : Fin m → Fin (n + 1)} (h : Enumerates I a b e) (h' : Enumerates I a b e') :
    e = e' := by
  have h3 : e ∘ Fin.rev = e' ∘ Fin.rev := by
    refine ((h.strictAnti.comp Fin.rev_strictAnti).range_inj_of_wellFoundedLT
      (h'.strictAnti.comp Fin.rev_strictAnti)).1 ?_
    rw [Fin.rev_surjective.range_comp, Fin.rev_surjective.range_comp, h.range_eq, h'.range_eq]
  funext l
  simpa using congrFun h3 l.rev

/-- A sum over the elements between the ends as a sum over the list. -/
theorem sum_between (h : Enumerates I a b e) {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 1) → M) : ∑ i ∈ DGNerve.between I a b, f i = ∑ j, f (e j) := by
  have : DGNerve.between I a b = univ.image e := by
    apply coe_injective
    rw [coe_image, coe_univ, Set.image_univ, h.range_eq]
    ext
    simp
  rw [this, sum_image fun _ _ _ _ x => h.strictAnti.injective x]

/-- The list for the image of `I` under a monotone map that is injective on `I`. -/
theorem image {l : ℕ} (α : Fin (n + 1) →o Fin (l + 1)) (h : Enumerates I a b e)
    (hα : Set.InjOn α I) : Enumerates (I.image α) (α a) (α b) fun j => α (e j) := by
  have hlt {x y} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) : α x < α y :=
    (α.monotone hxy.le).lt_of_ne fun e => hxy.ne (hα hx hy e)
  have hm (j) : e j ∈ I := h.mem_iff.2 (Or.inr ⟨j, rfl⟩)
  refine ⟨fun i j hij => hlt (hm _) (hm _) (h.strictAnti hij), fun j =>
    ⟨hlt (h.mem_iff.2 (by simp)) (hm _) (h.between j).1,
      hlt (hm _) (h.mem_iff.2 (by simp)) (h.between j).2⟩, ?_⟩
  rw [h.eq, image_union, image_insert, image_singleton, image_image]
  rfl

variable {e : Fin (m + 1) → Fin (n + 1)}

/-- The list for `I` without `e j`. -/
theorem erase (h : Enumerates I a b e) (j : Fin (m + 1)) :
    Enumerates (I.erase (e j)) a b fun l => e (j.succAbove l) := by
  refine ⟨h.strictAnti.comp_strictMono (Fin.strictMono_succAbove j), fun l => h.between _, ?_⟩
  ext x
  have h1 := h.between j
  have h2 (l) : e (j.succAbove l) ≠ e j := fun h' =>
    Fin.succAbove_ne j l (h.strictAnti.injective h')
  rw [mem_erase, h.mem_iff, Fin.exists_iff_succAbove j]
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
  grind

/-- The list for the part of `I` above the entry with number `p`. -/
theorem above {p q : ℕ} {e : Fin (p + q + 1) → Fin (n + 1)} (h : Enumerates I a b e)
    {j : Fin (p + q + 1)} (hj : (j : ℕ) = p) :
    Enumerates (DGNerve.above I (e j)) (e j) b
      fun l : Fin p => e (j.succAbove (Fin.castAdd q l)) := by
  have e1 (l : Fin p) : j.succAbove (Fin.castAdd q l) = ⟨l, by lia⟩ := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; lia)]
    rfl
  have e2 (l : Fin p) : e j < e ⟨l, by lia⟩ := h.strictAnti (by rw [Fin.lt_def, hj]; exact l.2)
  refine ⟨fun l l' hl => h.strictAnti (Fin.strictMono_succAbove j hl), fun l =>
    ⟨by rw [e1]; exact e2 l, (h.between _).2⟩, ?_⟩
  ext x
  rw [mem_filter, h.mem_iff]
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, e1]
  constructor
  · rintro ⟨(rfl | rfl) | ⟨l, rfl⟩, h2⟩
    · exact absurd h2 (not_le.2 (h.between j).1)
    · exact Or.inl (Or.inr rfl)
    · rcases (h.strictAnti.le_iff_ge.1 h2).lt_or_eq with h4 | rfl
      · exact Or.inr ⟨⟨l, by rw [Fin.lt_def] at h4; lia⟩, rfl⟩
      · exact Or.inl (Or.inl rfl)
  · rintro ((rfl | rfl) | ⟨l, rfl⟩)
    exacts [⟨Or.inr ⟨_, rfl⟩, le_rfl⟩, ⟨Or.inl (Or.inr rfl), (h.between _).2.le⟩,
      ⟨Or.inr ⟨_, rfl⟩, (e2 l).le⟩]

/-- The list for the part of `I` below the entry with number `p`. -/
theorem below {p q : ℕ} {e : Fin (p + q + 1) → Fin (n + 1)} (h : Enumerates I a b e)
    {j : Fin (p + q + 1)} (hj : (j : ℕ) = p) :
    Enumerates (DGNerve.below I (e j)) a (e j)
      fun l : Fin q => e (j.succAbove (Fin.natAdd p l)) := by
  have e1 (l : Fin q) : j.succAbove (Fin.natAdd p l) = ⟨p + l + 1, by lia⟩ := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; lia)]
    rfl
  have e2 (l : Fin q) : e ⟨p + l + 1, by lia⟩ < e j :=
    h.strictAnti (by rw [Fin.lt_def, hj]; change p < p + l + 1; lia)
  refine ⟨fun l l' hl => h.strictAnti (Fin.strictMono_succAbove j
    (show p + (l : ℕ) < p + l' from Nat.add_lt_add_left hl p)), fun l =>
    ⟨(h.between _).1, by rw [e1]; exact e2 l⟩, ?_⟩
  ext x
  rw [mem_filter, h.mem_iff]
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, e1]
  constructor
  · rintro ⟨(rfl | rfl) | ⟨l, rfl⟩, h2⟩
    · exact Or.inl (Or.inl rfl)
    · exact absurd h2 (not_le.2 (h.between j).2)
    · rcases (h.strictAnti.le_iff_ge.1 h2).lt_or_eq with h4 | rfl
      · rw [Fin.lt_def] at h4
        exact Or.inr ⟨⟨l - p - 1, by lia⟩, congrArg e (Fin.ext (by simp; lia))⟩
      · exact Or.inl (Or.inr rfl)
  · rintro ((rfl | rfl) | ⟨l, rfl⟩)
    exacts [⟨Or.inl (Or.inl rfl), (h.between _).1.le⟩, ⟨Or.inr ⟨_, rfl⟩, le_rfl⟩,
      ⟨Or.inr ⟨_, rfl⟩, (e2 l).le⟩]

/-- The sign of the entry with number `j` in the boundary of a family. -/
theorem signAt_eq (h : Enumerates I a b e) (hab : a < b) (j : Fin (m + 1)) :
    signAt I (e j) = (-1) ^ ((j : ℕ) + 1) := by
  have h1 : ({x ∈ I | e j < x} : Finset _) = insert b (Finset.image e (Iio j)) := by
    ext x
    rw [mem_filter, h.mem_iff]
    simp only [mem_insert, mem_image, mem_Iio]
    constructor
    · rintro ⟨(rfl | rfl) | ⟨l, rfl⟩, h2⟩
      exacts [absurd h2 (not_lt.2 (h.between j).1.le), Or.inl rfl,
        Or.inr ⟨l, h.strictAnti.lt_iff_gt.1 h2, rfl⟩]
    · rintro (rfl | ⟨l, h2, rfl⟩)
      exacts [⟨Or.inl (Or.inr rfl), (h.between j).2⟩, ⟨Or.inr ⟨l, rfl⟩, h.strictAnti h2⟩]
  rw [signAt, h1, card_insert_of_notMem, card_image_of_injective _ h.strictAnti.injective,
    Fin.card_Iio]
  simp only [mem_image, not_exists, not_and]
  exact fun l _ hl => (h.between l).2.ne hl

end Enumerates

end HigherAlgebra.DGNerve
