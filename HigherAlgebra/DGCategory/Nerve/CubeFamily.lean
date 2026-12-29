module

public import HigherAlgebra.Combinatorics.FlagExtension
public import HigherAlgebra.DGCategory.Nerve.Enumeration
public import HigherAlgebra.DGCategory.Nerve.Family
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition

/-!
# Families of elements for chains of subsets

Let `D` be a differential graded category and let `X j` be objects of `D` for `j` in `Fin (n + 1)`.
An increasing chain of subsets with least element `a` and greatest element `b` is a simplex of the
mapping space from `a` to `b` in the simplicial thickening of `Fin (n + 1)`. A `CubeFamily` assigns
to each such chain an element of degree `m` in the complex of morphisms from `X a` to `X b`, where
`m + 1` is the number of subsets. The conditions `CubeFamily.IsFunctorial` say that these elements
come from a simplicial functor. This means that they are normalized, that the differential is the
alternating sum over the faces, and that the union of chains goes to the Alexander–Whitney product.

For a subset `I` with ends `a` and `b` let `CubeFamily.subsetSum` be the signed sum of the elements
for the flags that start at `{a, b}` and add the other elements of `I` in all possible orders. The
main results are as follows.

* `CubeFamily.IsFunctorial.isCoherent`: the signed sums form a coherent family, so they are a
  simplex of the differential graded nerve. The faces of a flag that omit a middle subset cancel.
  The faces that omit the last subset give the sums for the subsets with one element less. The faces
  that omit `{a, b}` give the composites, by a formula for shuffles.
* `CubeFamily.IsFunctorial.toFamily_eq_pullback`: the signed sums are compatible with monotone maps.
-/

@[expose] public section

open CategoryTheory Finset HigherToposTheory.ChainComplexMappingComposition

universe w v u

namespace HigherAlgebra

namespace DGNerve

variable {m n : ℕ} {a b i : Fin (n + 1)} {x y : Fin (m + 1) → Finset (Fin (n + 1))}

/-- An increasing chain of subsets that contain `a` and `b` and lie in the interval from `a` to
`b`. -/
abbrev IsPathChain (a b : Fin (n + 1)) (x : Fin (m + 1) → Finset (Fin (n + 1))) : Prop :=
  IsChainBetween {a, b} (Icc a b) x

/-- The subsets of the chain have least element `a` and greatest element `b`. -/
theorem isPathChain_iff : IsPathChain a b x ↔ Monotone x ∧
    ∀ r, IsLeast (x r : Set (Fin (n + 1))) a ∧ IsGreatest (x r : Set (Fin (n + 1))) b := by
  constructor
  · refine fun h => ⟨h.monotone, fun r => ?_⟩
    have h1 := h.left.trans (h.monotone (Fin.zero_le r))
    have h2 := (h.monotone (Fin.le_last r)).trans h.right
    exact ⟨⟨h1 (by simp), fun j hj => (mem_Icc.1 (h2 hj)).1⟩,
      ⟨h1 (by simp), fun j hj => (mem_Icc.1 (h2 hj)).2⟩⟩
  · refine fun ⟨h, h'⟩ => ⟨h, fun j hj => ?_, fun j hj => mem_Icc.2 ⟨(h' _).1.2 hj, (h' _).2.2 hj⟩⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact (h' 0).1.1
    · exact mem_singleton.1 hj ▸ (h' 0).2.1

/-- There is a chain only for `a ≤ b`. -/
theorem IsPathChain.le (h : IsPathChain a b x) : a ≤ b :=
  ((isPathChain_iff.1 h).2 0).1.2 ((isPathChain_iff.1 h).2 0).2.1

/-- The union of a chain from `a` to `i` and a chain from `i` to `b` is a chain from `a` to `b`. -/
theorem IsPathChain.union (hx : IsPathChain a i x) (hy : IsPathChain i b y) :
    IsPathChain a b fun r => x r ∪ y r := by
  have h1 := hx.le
  have h2 := hy.le
  have h3 := hx.left
  have h4 := hy.left
  have h5 := hx.right
  have h6 := hy.right
  refine ⟨fun r s h => union_subset_union (hx.monotone h) (hy.monotone h), ?_, ?_⟩
  · grind
  · intro j hj
    have := @h5 j
    have := @h6 j
    grind

/-- The images of a chain under a monotone map. -/
theorem IsPathChain.image {l : ℕ} (α : Fin (n + 1) →o Fin (l + 1)) (h : IsPathChain a b x) :
    IsPathChain (α a) (α b) fun r => (x r).image α := by
  refine ⟨fun r s hr => image_subset_image (h.monotone hr), ?_, ?_⟩
  · exact (by simp : ({α a, α b} : Finset _) = ({a, b} : Finset _).image α).le.trans
      (image_subset_image h.left)
  · intro j hj
    obtain ⟨j, hj', rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 ((mem_Icc.1 (h.right hj')).imp (fun h => α.monotone h) fun h => α.monotone h)

/-- A chain whose subsets lie in the image of a strictly increasing map `α` is the image of a
chain. -/
theorem IsPathChain.exists_image {l : ℕ} {α : Fin (l + 1) →o Fin (n + 1)} (hα : StrictMono α)
    (h : IsPathChain a b x) (h' : ∀ j ∈ x (Fin.last m), j ∈ Set.range α) :
    ∃ (a' b' : Fin (l + 1)) (x' : Fin (m + 1) → Finset (Fin (l + 1))),
      α a' = a ∧ α b' = b ∧ IsPathChain a' b' x' ∧ (fun r => (x' r).image α) = x := by
  obtain ⟨h1, h2⟩ := isPathChain_iff.1 h
  obtain ⟨a, rfl⟩ := h' a (h2 _).1.1
  obtain ⟨b, rfl⟩ := h' b (h2 _).2.1
  refine ⟨a, b, fun r => (x r).preimage α hα.injective.injOn, rfl, rfl,
    isPathChain_iff.2 ⟨fun r s hrs j hj => ?_,
      fun r => ⟨⟨?_, fun j hj => ?_⟩, ⟨?_, fun j hj => ?_⟩⟩⟩,
    funext fun r => ?_⟩
  · exact mem_preimage.2 (h1 hrs (mem_preimage.1 hj))
  · exact mem_preimage.2 (h2 r).1.1
  · exact hα.le_iff_le.1 ((h2 r).1.2 (mem_preimage.1 hj))
  · exact mem_preimage.2 (h2 r).2.1
  · exact hα.le_iff_le.1 ((h2 r).2.2 (mem_preimage.1 hj))
  · ext j
    simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi, fun hj => ?_⟩
    obtain ⟨i, rfl⟩ := h' j (h1 (Fin.le_last r) hj)
    exact ⟨i, hj, rfl⟩

/-- A subset with ends `a` and `b` that is contained in the range of a strictly monotone map `α` is
the image of a subset with ends. -/
theorem HasEnds.exists_image {l : ℕ} {α : Fin (l + 1) →o Fin (n + 1)} (hα : StrictMono α)
    {I : Finset (Fin (n + 1))} {z : ℤ} (h : HasEnds I a b z)
    (h' : ∀ j ∈ I, j ∈ Set.range α) :
    ∃ a' b' J, α a' = a ∧ α b' = b ∧ HasEnds J a' b' z ∧ I = J.image α := by
  have hx : IsPathChain a b fun _ : Fin 1 => I := isPathChain_iff.2 ⟨fun _ _ _ => le_rfl,
    fun _ => ⟨⟨h.1, fun i hi => (h.2.2.2.1 i hi).1⟩, ⟨h.2.1, fun i hi => (h.2.2.2.1 i hi).2⟩⟩⟩
  obtain ⟨a, b, x, rfl, rfl, hx', h1⟩ := hx.exists_image hα h'
  obtain rfl := congrFun h1 0
  obtain ⟨-, h2⟩ := isPathChain_iff.1 hx'
  exact ⟨a, b, x 0, rfl, rfl, ⟨(h2 0).1.1, (h2 0).2.1, hα.lt_iff_lt.1 h.2.2.1,
    fun i hi => ⟨(h2 0).1.2 hi, (h2 0).2.2 hi⟩, by
      rw [← h.2.2.2.2, card_image_of_injective _ hα.injective]⟩, rfl⟩

/-- If all subsets of a chain contain `i`, then the chain is the union of its parts below and above
`i`. -/
theorem IsPathChain.exists_union (h : IsPathChain a b x) (hi : i ∈ x 0) :
    ∃ y z : Fin (m + 1) → Finset (Fin (n + 1)), IsPathChain a i y ∧ IsPathChain i b z ∧
      (fun r => y r ∪ z r) = x := by
  obtain ⟨h1, h2⟩ := isPathChain_iff.1 h
  have hi' (r) : i ∈ x r := h1 (Fin.zero_le r) hi
  refine ⟨fun r => {j ∈ x r | j ≤ i}, fun r => {j ∈ x r | i ≤ j},
    isPathChain_iff.2 ⟨fun r s hrs => filter_subset_filter _ (h1 hrs), fun r => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩,
    isPathChain_iff.2 ⟨fun r s hrs => filter_subset_filter _ (h1 hrs), fun r => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩,
    funext fun r => ?_⟩
  · exact mem_filter.2 ⟨(h2 r).1.1, (h2 r).1.2 (hi' r)⟩
  · exact fun j hj => (h2 r).1.2 (mem_filter.1 hj).1
  · exact mem_filter.2 ⟨hi' r, le_rfl⟩
  · exact fun j hj => (mem_filter.1 hj).2
  · exact mem_filter.2 ⟨hi' r, le_rfl⟩
  · exact fun j hj => (mem_filter.1 hj).2
  · exact mem_filter.2 ⟨(h2 r).2.1, (h2 r).2.2 (hi' r)⟩
  · exact fun j hj => (h2 r).2.2 (mem_filter.1 hj).1
  · ext j
    have := le_total j i
    simp only [mem_union, mem_filter]
    tauto

/-- The only chain from `a` to `a` is constant. -/
theorem IsPathChain.eq_singleton (h : IsPathChain a a x) : x = fun _ => {a} := by
  obtain ⟨-, h2⟩ := isPathChain_iff.1 h
  funext r
  ext j
  rw [mem_singleton]
  exact ⟨fun hj => ((h2 r).2.2 hj).antisymm ((h2 r).1.2 hj), fun hj => hj ▸ (h2 r).1.1⟩

/-- The flags that start at `{a, b}` and add elements between `a` and `b`. -/
theorem isPathChain_flag {e : Fin m → Fin (n + 1)} (hab : a ≤ b)
    (he : ∀ l, a < e l ∧ e l < b) : IsPathChain a b (flag {a, b} e) := by
  refine ⟨monotone_flag _ _, (flag_zero _ _).ge, fun j hj => ?_⟩
  rw [flag_last] at hj
  rw [mem_Icc]
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hj
  rcases hj with (rfl | rfl) | ⟨l, rfl⟩
  exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩, ⟨(he l).1.le, (he l).2.le⟩]

end DGNerve

open DGNerve

namespace DGCategory

variable {k : Type u} [CommRing k] {C : Type w}

/-- Elements of degree `m` in `D.Map (X a) (X b)` for all `a` and `b` and for all sequences of
`m + 1` subsets. -/
abbrev CubeFamily (D : DGCategory.{w, v} k C) {n : ℕ} (X : Fin (n + 1) → C) : Type v :=
  ∀ (a b : Fin (n + 1)) (m : ℕ), (Fin (m + 1) → Finset (Fin (n + 1))) →
    (D.Map (X a) (X b)).X (m : ℤ)

variable {D : DGCategory.{w, v} k C} {n : ℕ} {X : Fin (n + 1) → C}

/-- The conditions on a family of elements for chains of subsets that belongs to a simplicial
functor from the simplicial thickening of `Fin (n + 1)`. -/
structure CubeFamily.IsFunctorial (c : CubeFamily D X) : Prop where
  /-- Only chains of subsets with least element `a` and greatest element `b` contribute. -/
  eq_zero {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (n + 1))} :
    ¬ IsPathChain a b x → c a b m x = 0
  /-- Only chains without repetition contribute. -/
  eq_zero_of_not_injective {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (n + 1))} :
    ¬ Function.Injective x → c a b m x = 0
  /-- The differential is the alternating sum over the faces. -/
  d_succ {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 2) → Finset (Fin (n + 1))} :
    IsPathChain a b x → (D.Map (X a) (X b)).d (m + 1 : ℕ) m (c a b (m + 1) x) =
      faceSum (c a b m) x
  /-- The elements of degree `0` are cycles. -/
  d_zero {a b : Fin (n + 1)} {x : Fin 1 → Finset (Fin (n + 1))} :
    IsPathChain a b x → (D.Map (X a) (X b)).d (0 : ℕ) (-1) (c a b 0 x) = 0
  /-- The element for the set `{a}` is the identity. -/
  one (a : Fin (n + 1)) : c a a 0 (fun _ => {a}) = D.one (X a)
  /-- The element for a union of chains is given by the Alexander–Whitney formula. -/
  comp {a i b : Fin (n + 1)} {m : ℕ} {x y : Fin (m + 1) → Finset (Fin (n + 1))} :
    IsPathChain a i x → IsPathChain i b y → c a b m (fun r => x r ∪ y r) =
      ∑ p : Fin (m + 1), D.compose m (c i b p (y ∘ (front p).toOrderHom))
        (c a i (m - p) (x ∘ (back p).toOrderHom))

section Product

variable {W Y Z : C}

private theorem compose_sum_sum {p q z : ℤ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (ε : ι → ℤ) (η : κ → ℤ) (g : ι → (D.Map Y Z).X p) (f : κ → (D.Map W Y).X q) :
    D.compose z (∑ x ∈ s, ε x • g x) (∑ y ∈ t, η y • f y) =
      ∑ x ∈ s, ∑ y ∈ t, (ε x * η y) • D.compose z (g x) (f y) := by
  simp only [sum_compose, compose_sum, zsmul_compose, compose_zsmul, mul_smul, smul_sum]
  rw [sum_comm]
  simp only [smul_comm (η _)]

private theorem compose_heq_congr {z p p' q q' : ℤ} (hp : p = p') (hq : q = q')
    {g : (D.Map Y Z).X p} {g' : (D.Map Y Z).X p'} {f : (D.Map W Y).X q} {f' : (D.Map W Y).X q'}
    (hg : HEq g g') (hf : HEq f f') : D.compose z g f = D.compose z g' f' := by
  subst hp hq
  rw [eq_of_heq hg, eq_of_heq hf]

private theorem heq_of_val {A : ℤ → Type v} {ι : Type*} (U : ∀ m : ℕ, (Fin (m + 1) → ι) → A m)
    {m m' : ℕ} (h : m = m') {x : Fin (m + 1) → ι} {x' : Fin (m' + 1) → ι}
    (hx : ∀ (r : ℕ) (h1 : r < m + 1) (h2 : r < m' + 1), x ⟨r, h1⟩ = x' ⟨r, h2⟩) :
    HEq (U m x) (U m' x') := by
  subst h
  rw [show x = x' from funext fun r => hx r r.2 r.2]

private theorem exists_fin_add {p q : ℕ} {P : Fin (p + q) → Prop} :
    (∃ l, P l) ↔ (∃ l, P (Fin.castAdd q l)) ∨ ∃ l, P (Fin.natAdd p l) := by
  constructor
  · rintro ⟨l, h⟩
    induction l using Fin.addCases with
    | left l => exact Or.inl ⟨l, h⟩
    | right l => exact Or.inr ⟨l, h⟩
  · rintro (⟨l, h⟩ | ⟨l, h⟩) <;> exact ⟨_, h⟩

variable {p q : ℕ} {a i b : Fin (n + 1)} {u : Fin (p + q) → Fin (n + 1)}

/-- The part of the flag of `u` in the interval above `i`. -/
private def upper (a i b : Fin (n + 1)) (u : Fin (p + q) → Fin (n + 1))
    (σ : Equiv.Perm (Fin (p + q))) (r : Fin (p + q + 1)) : Finset (Fin (n + 1)) :=
  {x ∈ flag {i, a, b} (fun l => u (σ l)) r | i ≤ x}

/-- The part of the flag of `u` in the interval below `i`. -/
private def lower (a i b : Fin (n + 1)) (u : Fin (p + q) → Fin (n + 1))
    (σ : Equiv.Perm (Fin (p + q))) (r : Fin (p + q + 1)) : Finset (Fin (n + 1)) :=
  {x ∈ flag {i, a, b} (fun l => u (σ l)) r | x ≤ i}

variable (hai : a < i) (hib : i < b)
  (hu : ∀ l : Fin (p + q), (l : ℕ) < p → i < u l ∧ u l < b)
  (hl : ∀ l : Fin (p + q), ¬ (l : ℕ) < p → a < u l ∧ u l < i)

include hai hib hu hl

private theorem mem_Icc_of_mem_flag (σ : Equiv.Perm (Fin (p + q))) {r : Fin (p + q + 1)}
    {x : Fin (n + 1)} (hx : x ∈ flag {i, a, b} (fun l => u (σ l)) r) : a ≤ x ∧ x ≤ b := by
  rcases mem_flag.1 hx with h | ⟨l, -, rfl⟩
  · simp only [mem_insert, mem_singleton] at h
    grind
  · have := hu (σ l)
    have := hl (σ l)
    grind

private theorem isPathChain_upper (σ : Equiv.Perm (Fin (p + q))) :
    IsPathChain i b (upper a i b u σ) :=
  isPathChain_iff.2 ⟨fun _ _ h => filter_subset_filter _ (monotone_flag _ _ h), fun _ =>
    ⟨⟨mem_filter.2 ⟨mem_flag.2 (by simp), le_rfl⟩, fun _ hx => (mem_filter.1 hx).2⟩,
      ⟨mem_filter.2 ⟨mem_flag.2 (by simp), hib.le⟩, fun _ hx =>
        (mem_Icc_of_mem_flag hai hib hu hl σ (mem_filter.1 hx).1).2⟩⟩⟩

private theorem isPathChain_lower (σ : Equiv.Perm (Fin (p + q))) :
    IsPathChain a i (lower a i b u σ) :=
  isPathChain_iff.2 ⟨fun _ _ h => filter_subset_filter _ (monotone_flag _ _ h), fun _ =>
    ⟨⟨mem_filter.2 ⟨mem_flag.2 (by simp), hai.le⟩, fun _ hx =>
        (mem_Icc_of_mem_flag hai hib hu hl σ (mem_filter.1 hx).1).1⟩,
      ⟨mem_filter.2 ⟨mem_flag.2 (by simp), le_rfl⟩, fun _ hx => (mem_filter.1 hx).2⟩⟩⟩

omit hai hib hu in
private theorem upper_castSucc (σ : Equiv.Perm (Fin (p + q))) (l : Fin (p + q))
    (h : ¬ (σ l : ℕ) < p) : upper a i b u σ l.castSucc = upper a i b u σ l.succ := by
  ext x
  simp only [upper, mem_filter, mem_flag, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
  refine and_congr_left fun hx => or_congr_right ⟨fun ⟨l', h1, h2⟩ => ⟨l', h1.le, h2⟩, ?_⟩
  rintro ⟨l', h1, rfl⟩
  exact ⟨l', h1.lt_of_ne fun h2 => not_le.2 (hl _ h).2 (h2 ▸ hx), rfl⟩

omit hai hib hl in
private theorem lower_castSucc (σ : Equiv.Perm (Fin (p + q))) (l : Fin (p + q))
    (h : (σ l : ℕ) < p) : lower a i b u σ l.castSucc = lower a i b u σ l.succ := by
  ext x
  simp only [lower, mem_filter, mem_flag, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
  refine and_congr_left fun hx => or_congr_right ⟨fun ⟨l', h1, h2⟩ => ⟨l', h1.le, h2⟩, ?_⟩
  rintro ⟨l', h1, rfl⟩
  exact ⟨l', h1.lt_of_ne fun h2 => not_le.2 (hu _ h).1 (h2 ▸ hx), rfl⟩

omit hai hib hu hl in
private theorem val_eq_of_forall_iff (σ : Equiv.Perm (Fin (p + q))) (t : Fin (p + q + 1))
    (h : ∀ l : Fin (p + q), (l : ℕ) < t ↔ (σ l : ℕ) < p) : (t : ℕ) = p := by
  have h1 : #{l : Fin (p + q) | (l : ℕ) < t} = #{l : Fin (p + q) | (l : ℕ) < p} :=
    card_bij (fun l _ => σ l) (fun l hl => by simpa [h] using hl)
      (fun _ _ _ _ e => σ.injective e) fun l hl => ⟨σ.symm l, by simpa [h] using hl, by simp⟩
  rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt] at h1
  lia

/-- Let `g` be given by the Alexander–Whitney formula for the elements `U` and `L`. The signed sum
of `g` for a list of elements above `i`, followed by elements below `i`, is the composite of the
signed sums of `U` and `L`. -/
private theorem signedFlagSum_eq_compose
    (g : (Fin (p + q + 1) → Finset (Fin (n + 1))) → (D.Map W Z).X (p + q : ℕ))
    (U : ∀ m : ℕ, (Fin (m + 1) → Finset (Fin (n + 1))) → (D.Map Y Z).X (m : ℤ))
    (L : ∀ m : ℕ, (Fin (m + 1) → Finset (Fin (n + 1))) → (D.Map W Y).X (m : ℤ))
    (hU : ∀ m x, ¬ Function.Injective x → U m x = 0)
    (hL : ∀ m x, ¬ Function.Injective x → L m x = 0)
    (hg : ∀ x y, IsPathChain a i x → IsPathChain i b y → g (fun r => x r ∪ y r) =
      ∑ t : Fin (p + q + 1), D.compose (p + q : ℕ) (U t (y ∘ (front t).toOrderHom))
        (L (p + q - t) (x ∘ (back t).toOrderHom))) :
    signedFlagSum g {i, a, b} u =
      D.compose (p + q : ℕ) (signedFlagSum (U p) {i, b} fun l => u (Fin.castAdd q l))
        (signedFlagSum (L q) {a, i} fun l => u (Fin.natAdd p l)) := by
  have e1 (σ : Equiv.Perm (Fin (p + q))) : g (flag {i, a, b} fun l => u (σ l)) =
      ∑ t : Fin (p + q + 1), D.compose (p + q : ℕ)
        (U t (upper a i b u σ ∘ (front t).toOrderHom))
        (L (p + q - t) (lower a i b u σ ∘ (back t).toOrderHom)) := by
    rw [← hg _ _ (isPathChain_lower hai hib hu hl σ) (isPathChain_upper hai hib hu hl σ)]
    refine congrArg g (funext fun r => ?_)
    ext x
    simp only [lower, upper, mem_union, mem_filter]
    have := le_total x i
    tauto
  have key (σ : Equiv.Perm (Fin (p + q))) (t : Fin (p + q + 1))
      (h : D.compose (p + q : ℕ) (U t (upper a i b u σ ∘ (front t).toOrderHom))
        (L (p + q - t) (lower a i b u σ ∘ (back t).toOrderHom)) ≠ 0) (l : Fin (p + q)) :
      (l : ℕ) < t ↔ (σ l : ℕ) < p := by
    constructor
    · intro h1
      by_contra h2
      refine h ?_
      rw [hU _ _ fun hi => ?_, zero_compose]
      have := @hi ⟨l, by lia⟩ ⟨l + 1, by lia⟩
        (((congrArg (upper a i b u σ) (Fin.ext (by simp))).trans
        (upper_castSucc hl σ l h2)).trans (congrArg (upper a i b u σ) (Fin.ext (by simp))))
      simp at this
    · intro h1
      by_contra h2
      refine h ?_
      rw [hL _ _ fun hi => ?_, compose_zero]
      have := @hi ⟨l - t, by lia⟩ ⟨l - t + 1, by lia⟩
        (((congrArg (lower a i b u σ) (Fin.ext (by simp; lia))).trans
          (lower_castSucc hu σ l h1)).trans (congrArg (lower a i b u σ) (Fin.ext (by simp; lia))))
      simp at this
  let t : Fin (p + q + 1) := ⟨p, by lia⟩
  have e2 (σ : Equiv.Perm (Fin (p + q))) : g (flag {i, a, b} fun l => u (σ l)) =
      D.compose (p + q : ℕ) (U t (upper a i b u σ ∘ (front t).toOrderHom))
        (L (p + q - t) (lower a i b u σ ∘ (back t).toOrderHom)) := by
    rw [e1]
    refine sum_eq_single t (fun s _ hs => ?_) (by simp)
    by_contra h
    exact hs (Fin.ext (val_eq_of_forall_iff σ s (key σ s h)))
  rw [signedFlagSum, PermutationSum.sum_block (fun σ => g (flag {i, a, b} fun l => u (σ l)))]
  · unfold signedFlagSum
    rw [compose_sum_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => congrArg _ ?_
    rw [e2]
    have hu' (l : Fin p) := hu (Fin.castAdd q l) l.2
    have hl' (l : Fin q) := hl (Fin.natAdd p l) (by simp)
    refine compose_heq_congr rfl (by simp [t])
      (heq_of_val (A := fun z => (D.Map Y Z).X z) U rfl fun r h1 h2 => ?_)
      (heq_of_val (A := fun z => (D.Map W Y).X z) L (Nat.add_sub_cancel_left _ _) fun r h1 h2 => ?_)
    · ext x
      simp only [upper, Function.comp, mem_filter, mem_flag, mem_insert, mem_singleton,
        Fin.lt_def, front_val, Fin.val_castSucc, exists_fin_add, PermutationSum.block_castAdd,
        PermutationSum.block_natAdd, Fin.val_castAdd, Fin.val_natAdd]
      grind
    · ext x
      simp only [lower, Function.comp, mem_filter, mem_flag, mem_insert, mem_singleton,
        Fin.lt_def, back_val, Fin.val_castSucc, exists_fin_add, PermutationSum.block_castAdd,
        PermutationSum.block_natAdd, Fin.val_castAdd, Fin.val_natAdd]
      grind
  · intro σ h
    rw [e2]
    by_contra h1
    exact h fun l => (key σ t h1 (Fin.castAdd q l)).1 (by simp [t])

end Product

namespace CubeFamily

variable (c : CubeFamily D X)

open Classical in
/-- The element of degree `z` for a subset `I` with least element `a`, greatest element `b` and `z`
other elements. It is the signed sum of the elements for the flags that start at `{a, b}` and add
the other elements of `I` in all possible orders. The sign is `1` for the decreasing order. -/
noncomputable def subsetSum (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) :
    ∀ z : ℤ, (D.Map (X a) (X b)).X z
  | .ofNat m =>
    if h : a < b ∧ ∃ e : Fin m → Fin (n + 1), Enumerates I a b e then
      signedFlagSum (c a b m) {a, b} h.2.choose
    else 0
  | .negSucc _ => 0

/-- The value of `subsetSum` in terms of the decreasing enumeration. -/
theorem subsetSum_of_enumerates {m : ℕ} {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (hab : a < b) {e : Fin m → Fin (n + 1)} (h : Enumerates I a b e) :
    c.subsetSum I a b (m : ℤ) = signedFlagSum (c a b m) {a, b} e := by
  have h1 : a < b ∧ ∃ e : Fin m → Fin (n + 1), Enumerates I a b e := ⟨hab, e, h⟩
  refine (dite_eq_left h1).trans ?_
  rw [h1.2.choose_spec.unique h]

private theorem subsetSum_eq_zero {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} :
    ∀ {z : ℤ}, ¬ HasEnds I a b z → c.subsetSum I a b z = 0
  | .ofNat _, h => dite_eq_right fun ⟨hab, _, he⟩ => h (he.hasEnds hab)
  | .negSucc _, _ => rfl

/-- The family of the signed sums `subsetSum`. -/
noncomputable def toFamily : D.Family n :=
  ⟨X, fun I {a b z} _ => c.subsetSum I a b z⟩

/-- The coefficients of `toFamily` are the signed sums. -/
theorem coeff_toFamily (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (z : ℤ) :
    D.coeff c.toFamily I a b z = c.subsetSum I a b z := by
  by_cases h : HasEnds I a b z
  · exact coeff_of _ h
  · exact (dite_eq_right h).trans (c.subsetSum_eq_zero h).symm

variable {c}

/-- The composites in the boundary of the family `toFamily`. The hypotheses only concern the
elements of `c` between `a` and `i` and between `i` and `b` for `a < i < b`. -/
private theorem signedFlagSum_insert {m : ℕ} {a b : Fin (n + 1)}
    (hc : ∀ i, a < i → i < b → ∀ m x, ¬ Function.Injective x → c a i m x = 0 ∧ c i b m x = 0)
    (g : (Fin (m + 1) → Finset (Fin (n + 1))) → (D.Map (X a) (X b)).X (m : ℤ))
    (hg : ∀ i, a < i → i < b → ∀ x y, IsPathChain a i x → IsPathChain i b y →
      g (fun r => x r ∪ y r) = ∑ p : Fin (m + 1), D.compose m
        (c i b p (y ∘ (front p).toOrderHom)) (c a i (m - p) (x ∘ (back p).toOrderHom)))
    {I : Finset (Fin (n + 1))} {e : Fin (m + 1) → Fin (n + 1)} (h : Enumerates I a b e)
    (j : Fin (m + 1)) :
    signedFlagSum g (insert (e j) {a, b}) (fun l => e (j.succAbove l)) =
      D.compose m (c.subsetSum (above I (e j)) (e j) b (#(above I (e j)) - 2))
        (c.subsetSum (below I (e j)) a (e j) (#(below I (e j)) - 2)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (j : ℕ) := ⟨_, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = p + q := ⟨m - p, by lia⟩
  have h1 := h.above hp.symm
  have h2 := h.below hp.symm
  obtain ⟨h3, h4⟩ := h.between j
  have h5 : (#(above I (e j)) - 2 : ℤ) = (p : ℤ) := by have := (h1.hasEnds h4).2.2.2.2; lia
  have h6 : (#(below I (e j)) - 2 : ℤ) = (q : ℤ) := by have := (h2.hasEnds h3).2.2.2.2; lia
  rw [h5, h6, c.subsetSum_of_enumerates h4 h1, c.subsetSum_of_enumerates h3 h2]
  refine signedFlagSum_eq_compose h3 h4 (fun l hl => h1.between ⟨l, hl⟩) (fun l hl => ?_) g
    (fun m => c (e j) b m) (fun m => c a (e j) m) (fun m x hx => (hc _ h3 h4 m x hx).2)
    (fun m x hx => (hc _ h3 h4 m x hx).1) (hg _ h3 h4)
  have := h2.between ⟨l - p, by lia⟩
  rwa [show Fin.natAdd p ⟨(l : ℕ) - p, by lia⟩ = l from Fin.ext (by simp; lia)] at this

/-- The boundary of the family `toFamily` is the signed sum of `faceSum`. So an element `f` of
degree `m + 1` has this boundary as differential if and only if its differential is this signed
sum. -/
theorem d_eq_signedFlagSum_iff {m : ℕ} {a b : Fin (n + 1)} (hab : a < b)
    (hc : ∀ i, a < i → i < b → ∀ m x, ¬ Function.Injective x → c a i m x = 0 ∧ c i b m x = 0)
    (hc' : ∀ i, a < i → i < b → ∀ x y, IsPathChain a i x → IsPathChain i b y →
      c a b m (fun r => x r ∪ y r) = ∑ p : Fin (m + 1), D.compose m
        (c i b p (y ∘ (front p).toOrderHom)) (c a i (m - p) (x ∘ (back p).toOrderHom)))
    {I : Finset (Fin (n + 1))} {e : Fin (m + 1) → Fin (n + 1)} (h : Enumerates I a b e)
    (f : (D.Map (X a) (X b)).X (m + 1 : ℕ)) :
    (D.Map (X a) (X b)).d (m + 1 : ℕ) m f = signedFlagSum (faceSum (c a b m)) {a, b} e ↔
      D.diff f = D.boundary X c.subsetSum I a b (m + 1 : ℕ) := by
  have hz : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by lia
  unfold diff boundary
  rw [h.sum_between, hz, signedFlagSum_faceSum]
  apply Eq.congr rfl
  refine sum_congr rfl fun j _ => ?_
  rw [h.signAt_eq hab, subsetSum_of_enumerates c hab (h.erase j),
    signedFlagSum_insert hc (c a b m) hc' h j]

/-- The family `toFamily` is coherent if the elements belong to a simplicial functor. -/
theorem IsFunctorial.isCoherent (hc : c.IsFunctorial) : D.IsCoherent c.toFamily := by
  rw [isCoherent_iff]
  intro I a b z h
  rw [show D.coeff c.toFamily = c.subsetSum by funext I a b z; exact c.coeff_toFamily I a b z]
  change D.diff (c.subsetSum I a b z) = D.boundary X c.subsetSum I a b z
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.nonneg
  obtain ⟨e, he⟩ := HasEnds.exists_enumerates h
  have hab := h.2.2.1
  have hx (σ : Equiv.Perm (Fin m)) : IsPathChain a b (flag {a, b} fun l => e (σ l)) :=
    isPathChain_flag hab.le fun l => he.between _
  cases m with
  | zero =>
    rw [boundary, h.between_eq_empty, sum_empty, c.subsetSum_of_enumerates hab he,
      signedFlagSum_zero]
    refine hc.d_zero ?_
    exact ⟨fun _ _ _ => le_rfl, le_rfl, (flag_zero _ _).ge.trans
      (((hx 1).monotone (Fin.zero_le _)).trans (hx 1).right)⟩
  | succ m =>
    refine (d_eq_signedFlagSum_iff hab
      (fun i _ _ m x hx => ⟨hc.eq_zero_of_not_injective hx, hc.eq_zero_of_not_injective hx⟩)
      (fun i _ _ x y hx hy => hc.comp hx hy) he _).1 ?_
    rw [c.subsetSum_of_enumerates hab he]
    refine (map_signedFlagSum ((D.Map (X a) (X b)).d (m + 1 : ℕ) m).hom.toAddMonoidHom _ _ _).trans
      (signedFlagSum_congr _ fun σ => hc.d_succ (hx σ))

/-- The signed sum at `I` depends only on chains of subsets of `I`. -/
theorem subsetSum_congr {c' : CubeFamily D X} {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (h : ∀ (m : ℕ) (x : Fin (m + 1) → Finset (Fin (n + 1))),
      IsPathChain a b x → x (Fin.last m) = I → c a b m x = c' a b m x) (z : ℤ) :
    c.subsetSum I a b z = c'.subsetSum I a b z := by
  by_cases hI : HasEnds I a b z
  swap
  · rw [subsetSum_eq_zero _ hI, subsetSum_eq_zero _ hI]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.nonneg
  obtain ⟨e, he⟩ := HasEnds.exists_enumerates hI
  have hab := hI.2.2.1
  rw [subsetSum_of_enumerates _ hab he, subsetSum_of_enumerates _ hab he]
  exact signedFlagSum_congr _ fun σ => h _ _ (isPathChain_flag hab.le fun l => he.between _)
    ((flag_perm_last _ _ _).trans he.eq.symm)

private theorem subsetSum_eq_signedFlagSum_image {l : ℕ} (α : Fin (l + 1) →o Fin (n + 1))
    {c' : CubeFamily D fun j => X (α j)}
    (h : ∀ (a b : Fin (l + 1)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (l + 1))),
      IsPathChain a b x → c' a b m x = c (α a) (α b) m fun r => (x r).image α)
    {J : Finset (Fin (l + 1))} {a b : Fin (l + 1)} (hab : a < b) {m : ℕ}
    {e : Fin m → Fin (l + 1)} (he : Enumerates J a b e) :
    c'.subsetSum J a b (m : ℤ) =
      signedFlagSum (c (α a) (α b) m) {α a, α b} fun l => α (e l) := by
  rw [subsetSum_of_enumerates _ hab he]
  refine sum_congr rfl fun σ _ => congrArg _ ?_
  rw [h _ _ _ _ (isPathChain_flag hab.le fun l => he.between _), image_flag, image_insert,
    image_singleton]

/-- The signed sums for the image of a subset under a map that is injective on this subset. -/
theorem subsetSum_image {l : ℕ} (α : Fin (l + 1) →o Fin (n + 1))
    {c' : CubeFamily D fun j => X (α j)}
    (h : ∀ (a b : Fin (l + 1)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (l + 1))),
      IsPathChain a b x → c' a b m x = c (α a) (α b) m fun r => (x r).image α)
    {J : Finset (Fin (l + 1))} {a b : Fin (l + 1)} {z : ℤ} (hJ : HasEnds J a b z)
    (hα : Set.InjOn α J) :
    c.subsetSum (J.image α) (α a) (α b) z = c'.subsetSum J a b z := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hJ.nonneg
  obtain ⟨e, he⟩ := HasEnds.exists_enumerates hJ
  rw [subsetSum_eq_signedFlagSum_image α h hJ.2.2.1 he,
    subsetSum_of_enumerates _ (hJ.image α hα).2.2.1 (he.image α hα)]

/-- If the elements of `c'` are the elements of `c` for the image subsets under `α`, then the family
of `c'` is obtained from the family of `c` by the action of `α`. -/
theorem IsFunctorial.toFamily_eq_pullback (hc : c.IsFunctorial) {l : ℕ}
    (α : Fin (l + 1) →o Fin (n + 1)) {c' : CubeFamily D fun j => X (α j)}
    (h : ∀ (a b : Fin (l + 1)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (l + 1))),
      IsPathChain a b x → c' a b m x = c (α a) (α b) m fun r => (x r).image α) :
    c'.toFamily = D.pullback α c.toFamily := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b z hJ
  rw [pullback_snd hJ]
  change c'.subsetSum J a b z = _
  by_cases hα : Set.InjOn α J
  · rw [pullbackCoeff_of_injOn α _ hJ hα]
    exact (subsetSum_image α h hJ hα).symm.trans (c.coeff_toFamily _ _ _ _).symm
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hJ.nonneg
  obtain ⟨e, he⟩ := HasEnds.exists_enumerates hJ
  rw [subsetSum_eq_signedFlagSum_image α h hJ.2.2.1 he]
  by_cases h0 : α a = α b ∧ (m : ℤ) = 0
  · rw [pullbackCoeff_of_eq α _ hJ h0.1 h0.2]
    obtain ⟨h2, h3⟩ := h0
    obtain rfl : m = 0 := by exact_mod_cast h3
    rw [signedFlagSum_zero]
    have key (i j : Fin (n + 1)) (hij : i = j) : c i j 0 (fun _ => {i, j}) =
        D.castOne (X i) (X j) (0 : ℕ) ⟨by rw [hij], rfl⟩ := by
      subst hij
      rw [pair_eq_singleton]
      exact hc.one i
    exact key _ _ h2
  · rw [pullbackCoeff_eq_zero α _ hα h0]
    refine signedFlagSum_eq_zero _ (fun x hx => hc.eq_zero_of_not_injective hx) ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨h2, h3⟩ := hcon
    simp only [mem_insert, mem_singleton, not_or] at h2
    by_cases h5 : α a = α b
    · have hm : m ≠ 0 := fun hm => h0 ⟨h5, by exact_mod_cast hm⟩
      have h6 := he.between ⟨0, by lia⟩
      exact (h2 _).1 (le_antisymm ((α.monotone h6.2.le).trans h5.ge) (α.monotone h6.1.le))
    · refine hα fun x hx y hy hxy => ?_
      rw [mem_coe, he.mem_iff] at hx hy
      have h4 (i j) (hij : α (e i) = α (e j)) : e i = e j := congrArg e (h3 hij)
      grind

/-- The Alexander–Whitney formula has to be checked only for `a < i < b`. -/
theorem IsFunctorial.of_lt
    (h0 : ∀ {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (n + 1))},
      ¬ IsPathChain a b x → c a b m x = 0)
    (h1 : ∀ {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (n + 1))},
      ¬ Function.Injective x → c a b m x = 0)
    (h2 : ∀ {a b : Fin (n + 1)} {m : ℕ} {x : Fin (m + 2) → Finset (Fin (n + 1))},
      IsPathChain a b x → (D.Map (X a) (X b)).d (m + 1 : ℕ) m (c a b (m + 1) x) =
        faceSum (c a b m) x)
    (h3 : ∀ {a b : Fin (n + 1)} {x : Fin 1 → Finset (Fin (n + 1))},
      IsPathChain a b x → (D.Map (X a) (X b)).d (0 : ℕ) (-1) (c a b 0 x) = 0)
    (h4 : ∀ a : Fin (n + 1), c a a 0 (fun _ => {a}) = D.one (X a))
    (h5 : ∀ {a i b : Fin (n + 1)} {m : ℕ} {x y : Fin (m + 1) → Finset (Fin (n + 1))},
      a < i → i < b → IsPathChain a i x → IsPathChain i b y → c a b m (fun r => x r ∪ y r) =
        ∑ p : Fin (m + 1), D.compose m (c i b p (y ∘ (front p).toOrderHom))
          (c a i (m - p) (x ∘ (back p).toOrderHom))) : c.IsFunctorial where
  eq_zero := h0
  eq_zero_of_not_injective := h1
  d_succ := h2
  d_zero := h3
  one := h4
  comp {a i b m x y} hx hy := by
    have h6 (r) : {a, i} ⊆ x r := hx.left.trans (hx.monotone (Fin.zero_le r))
    have h7 (r) : {i, b} ⊆ y r := hy.left.trans (hy.monotone (Fin.zero_le r))
    have h8 {m : ℕ} (hm : m ≠ 0) (i : Fin (n + 1)) : c i i m (fun _ => {i}) = 0 :=
      h1 fun h => hm (by
        have := @h 0 (Fin.last m) rfl
        simpa [Fin.ext_iff] using this.symm)
    rcases hx.le.eq_or_lt with rfl | hai
    · obtain rfl := hx.eq_singleton
      have h9 (q : ℕ) (hq : q = 0) (g : (D.Map (X a) (X b)).X (m : ℤ)) :
          D.compose m g (c a a q fun _ => {a}) = g := by
        subst hq
        rw [h4, compose_of (add_zero _)]
        exact D.comp_one g
      refine Eq.trans ?_ (Fintype.sum_eq_single (Fin.last m) fun p hp => ?_).symm
      · refine Eq.trans (congrArg (c a b m) (funext fun r => ?_)) (h9 _ (Nat.sub_self m) _).symm
        refine (union_eq_right.2 fun j hj => h7 r ?_).trans (congrArg y (Fin.ext (by simp)))
        exact mem_insert.2 (Or.inl (mem_singleton.1 hj))
      · exact (congrArg _ (h8 (by have := Fin.val_lt_last hp; lia) a)).trans (compose_zero _)
    rcases hy.le.eq_or_lt with rfl | hib
    · obtain rfl := hy.eq_singleton
      have h9 (g : (D.Map (X a) (X i)).X (m : ℤ)) :
          D.compose m (c i i 0 fun _ => {i}) g = g := by
        rw [h4, compose_of (zero_add _)]
        exact D.one_comp g
      refine Eq.trans ?_ (Fintype.sum_eq_single (0 : Fin (m + 1)) fun p hp => ?_).symm
      · refine Eq.trans (congrArg (c a i m) (funext fun r => ?_)) (h9 _).symm
        refine (union_eq_left.2 fun j hj => h6 r ?_).trans
          (congrArg x (Fin.ext (Nat.zero_add _).symm))
        exact mem_insert_of_mem hj
      · exact (congrArg (fun g => D.compose m g _)
          (h8 (fun h => hp (Fin.ext h)) i)).trans (zero_compose _)
    exact h5 hai hib hx hy

end CubeFamily

end DGCategory

end HigherAlgebra
