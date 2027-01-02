module

public import HigherAlgebra.Topology.RectilinearEmbeddings
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Graph-constrained rectilinear embeddings and configuration spaces

This module establishes a unified homotopy equivalence between graph-constrained rectilinear
embeddings into prescribed open boxes and the corresponding configuration spaces, generalizing
Higher Algebra, Lemma 5.1.1.3 to open subsets `I ⊆ (-1, 1)` and arbitrary compatibility relations.
-/

@[expose] public section

universe u

namespace HigherAlgebra.Topology

noncomputable section

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).inf' hs (fun b ↦ f b x)) =
          (fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x))) := by
        funext x; exact Finset.inf'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).sup' hs (fun b ↦ f b x)) =
          (fun x ↦ max (f a x) (t.sup' ht (fun b ↦ f b x))) := by
        funext x; exact Finset.sup'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

/-- Two open boxes in `ℝ^k` with positive half-widths are disjoint iff they are separated along
at least one coordinate `r : Fin k`. -/
theorem disjoint_openBoxes_iff {k : ℕ} (c₁ c₂ : Fin k → ℝ × ℝ)
    (h₁ : ∀ r, 0 < (c₁ r).1) (h₂ : ∀ r, 0 < (c₂ r).1) :
    (∀ x₁ x₂ : OpenCube k,
      (fun r : Fin k ↦ (c₁ r).1 * (x₁ r).1 + (c₁ r).2) ≠
        (fun r : Fin k ↦ (c₂ r).1 * (x₂ r).1 + (c₂ r).2)) ↔
    ∃ r : Fin k, (c₁ r).2 + (c₁ r).1 ≤ (c₂ r).2 - (c₂ r).1 ∨
      (c₂ r).2 + (c₂ r).1 ≤ (c₁ r).2 - (c₁ r).1 := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    let y : Fin k → ℝ := fun r ↦
      (max ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1) +
        min ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)) / 2
    have hy : ∀ r, (c₁ r).2 - (c₁ r).1 < y r ∧ y r < (c₁ r).2 + (c₁ r).1 ∧
        (c₂ r).2 - (c₂ r).1 < y r ∧ y r < (c₂ r).2 + (c₂ r).1 := by
      intro r
      have hr := h r
      have ha1 := h₁ r
      have ha2 := h₂ r
      have hlt : max ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1) <
          min ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1) := by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, hr.1⟩, ⟨hr.2, by linarith⟩⟩
      dsimp only [y]
      refine ⟨by linarith [le_max_left ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1)],
        by linarith [min_le_left ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)],
        by linarith [le_max_right ((c₁ r).2 - (c₁ r).1) ((c₂ r).2 - (c₂ r).1)],
        by linarith [min_le_right ((c₁ r).2 + (c₁ r).1) ((c₂ r).2 + (c₂ r).1)]⟩
    let x₁ : OpenCube k := fun r ↦ ⟨(y r - (c₁ r).2) / (c₁ r).1, by
      have ha := h₁ r; have ⟨h1, h2, _, _⟩ := hy r
      exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩⟩
    let x₂ : OpenCube k := fun r ↦ ⟨(y r - (c₂ r).2) / (c₂ r).1, by
      have ha := h₂ r; have ⟨_, _, h1, h2⟩ := hy r
      exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩⟩
    refine hdisj x₁ x₂ (funext fun r ↦ ?_)
    have ha1 : (c₁ r).1 ≠ 0 := ne_of_gt (h₁ r)
    have ha2 : (c₂ r).1 ≠ 0 := ne_of_gt (h₂ r)
    dsimp only [x₁, x₂]
    rw [mul_div_cancel₀ _ ha1, mul_div_cancel₀ _ ha2]
    ring
  · rintro ⟨r, hr⟩ x₁ x₂ heq
    have hEq := congrFun heq r
    have ha1 := h₁ r
    have ha2 := h₂ r
    have ⟨hx1l, hx1u⟩ := (x₁ r).2
    have ⟨hx2l, hx2u⟩ := (x₂ r).2
    rcases hr with hle | hle <;> nlinarith

/-- Space of `S`-indexed open `k`-boxes inside prescribed target open boxes
`∏ r, (lo s r, hi s r)` whose `R`-related pairs are disjoint. -/
abbrev GraphRect (k : ℕ) {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) : Type u :=
  { c : S → Fin k → ℝ × ℝ //
    (∀ s r, 0 < (c s r).1 ∧ lo s r ≤ (c s r).2 - (c s r).1 ∧ (c s r).2 + (c s r).1 ≤ hi s r) ∧
    (∀ s₁ s₂, R s₁ s₂ → ∃ r : Fin k,
      (c s₁ r).2 + (c s₁ r).1 ≤ (c s₂ r).2 - (c s₂ r).1 ∨
      (c s₂ r).2 + (c s₂ r).1 ≤ (c s₁ r).2 - (c s₁ r).1) }

/-- Space of `S`-indexed point configurations in `∏ r, (lo s r, hi s r)` whose `R`-related pairs
are distinct. -/
abbrev GraphConf (k : ℕ) {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) : Type u :=
  { x : S → Fin k → ℝ //
    (∀ s r, lo s r < x s r ∧ x s r < hi s r) ∧
    (∀ s₁ s₂, R s₁ s₂ → x s₁ ≠ x s₂) }

/-- Center evaluation from `GraphRect` to `GraphConf`. -/
def graphRectCenter {k : ℕ} {S : Type u} (lo hi : S → Fin k → ℝ) (R : S → S → Prop) :
    C(GraphRect k lo hi R, GraphConf k lo hi R) where
  toFun c :=
    ⟨fun s r ↦ (c.1 s r).2,
      fun s r ↦ by have h := c.2.1 s r; exact ⟨by linarith, by linarith⟩,
      fun s₁ s₂ hR heq ↦ by
        obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
        have h1 := (c.2.1 s₁ r).1
        have h2 := (c.2.1 s₂ r).1
        have hEq := congrFun heq r
        rcases hr with h | h <;> linarith⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun s ↦ continuous_pi fun r ↦
      continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))) _

/-- Unified homotopy equivalence (generalizing Higher Algebra, Lemma 5.1.1.3): for finite `S` and
prescribed target bounds `lo, hi : S → Fin k → ℝ`, center evaluation
`GraphRect k lo hi R → GraphConf k lo hi R` is a homotopy equivalence. -/
theorem graphRectCenter_homotopyEquiv {k : ℕ} {S : Type u} [Finite S]
    (lo hi : S → Fin k → ℝ) (R : S → S → Prop) :
    ∃ e : ContinuousMap.HomotopyEquiv (GraphRect k lo hi R) (GraphConf k lo hi R),
      e.toFun = graphRectCenter lo hi R := by
  classical
  let X := GraphRect k lo hi R
  let Y := GraphConf k lo hi R
  let ev : C(X, Y) := graphRectCenter lo hi R
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton X := ⟨fun a b ↦ Subtype.ext (funext fun s ↦ funext fun r ↦ Fin.elim0 r)⟩
    have : Subsingleton Y := ⟨fun a b ↦ Subtype.ext (funext fun s ↦ funext fun r ↦ Fin.elim0 r)⟩
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      let x₀ : X := ⟨fun _ r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r,
        fun s₁ s₂ hR ↦ (y₀.2.2 s₁ s₂ hR (funext fun r ↦ Fin.elim0 r)).elim⟩
      refine ⟨⟨ev, ContinuousMap.const Y x₀, ?_, ?_⟩, rfl⟩
      · rw [show (ContinuousMap.const Y x₀).comp ev = ContinuousMap.id X from
          ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
      · rw [show ev.comp (ContinuousMap.const Y x₀) = ContinuousMap.id Y from
          ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
    · have : IsEmpty Y := not_nonempty_iff.1 hY
      have : IsEmpty X := ⟨fun x ↦ IsEmpty.false (ev x)⟩
      let inv : C(Y, X) := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun y ↦ isEmptyElim y⟩
      refine ⟨⟨ev, inv, ?_, ?_⟩, rfl⟩
      · rw [show inv.comp ev = ContinuousMap.id X from ContinuousMap.ext fun x ↦ isEmptyElim x]
      · rw [show ev.comp inv = ContinuousMap.id Y from ContinuousMap.ext fun y ↦ isEmptyElim y]
  · have : Fintype S := Fintype.ofFinite S
    have hFin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let coord (y : Y) (s : S) (r : Fin k) : ℝ := y.1 s r
    have hcoord_cont (s : S) (r : Fin k) : Continuous (fun y : Y ↦ coord y s r) :=
      (continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)
    let distInf (y : Y) (s₁ s₂ : S) : ℝ :=
      Finset.univ.sup' hFin fun r : Fin k ↦ |coord y s₁ r - coord y s₂ r|
    have hdistInf_cont (s₁ s₂ : S) : Continuous (fun y : Y ↦ distInf y s₁ s₂) :=
      continuous_finset_sup' Finset.univ hFin
        (fun r y ↦ |coord y s₁ r - coord y s₂ r|)
        (fun r _ ↦ ((hcoord_cont s₁ r).sub (hcoord_cont s₂ r)).abs)
    let T₁ : Finset (Option (S × Fin k)) := Finset.univ
    have hT₁ : T₁.Nonempty := ⟨none, Finset.mem_univ none⟩
    let δ₁ (y : Y) : ℝ :=
      T₁.inf' hT₁ (Option.elim' (1 : ℝ) fun sr ↦ min (coord y sr.1 sr.2 - lo sr.1 sr.2) (hi sr.1 sr.2 - coord y sr.1 sr.2))
    let relPairs : Finset (S × S) := Finset.univ.filter fun p ↦ R p.1 p.2
    let T₂ : Finset (Option (S × S)) := insert none (relPairs.image Option.some)
    have hT₂ : T₂.Nonempty := Finset.insert_nonempty _ _
    let δ₂ (y : Y) : ℝ :=
      T₂.inf' hT₂ (Option.elim' (1 : ℝ) fun p ↦ distInf y p.1 p.2 / 2)
    let δ (y : Y) : ℝ := min (δ₁ y) (δ₂ y)
    have hδ_cont : Continuous δ := by
      refine Continuous.min ?_ ?_
      · refine continuous_finset_inf' T₁ hT₁ _ ?_
        rintro (_ | ⟨s, r⟩) _
        · exact continuous_const
        · exact ((hcoord_cont s r).sub continuous_const).min (continuous_const.sub (hcoord_cont s r))
      · refine continuous_finset_inf' T₂ hT₂ _ ?_
        rintro (_ | ⟨s₁, s₂⟩) _
        · exact continuous_const
        · exact (hdistInf_cont s₁ s₂).div_const 2
    have hδ_pos (y : Y) : 0 < δ y := by
      refine lt_min ?_ ?_
      · refine (Finset.lt_inf'_iff hT₁).2 ?_
        rintro (_ | ⟨s, r⟩) _
        · norm_num
        · have ⟨h1, h2⟩ := y.2.1 s r
          exact lt_min (by linarith) (by linarith)
      · refine (Finset.lt_inf'_iff hT₂).2 ?_
        rintro (_ | ⟨s₁, s₂⟩) hmem
        · norm_num
        · simp only [T₂, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
            false_or] at hmem
          obtain ⟨⟨t₁, t₂⟩, ht, hEq⟩ := hmem
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          have hR : R t₁ t₂ := (Finset.mem_filter.1 ht).2
          have hne : y.1 t₁ ≠ y.1 t₂ := y.2.2 t₁ t₂ hR
          have hex : ∃ r : Fin k, y.1 t₁ r ≠ y.1 t₂ r := by
            by_contra h; push Not at h; exact hne (funext h)
          obtain ⟨r, hr⟩ := hex
          exact half_pos (lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hr))
            (Finset.le_sup' (fun r : Fin k ↦ |coord y t₁ r - coord y t₂ r|) (Finset.mem_univ r)))
    have hδ_bdry (y : Y) (s : S) (r : Fin k) :
        lo s r ≤ y.1 s r - δ y ∧ y.1 s r + δ y ≤ hi s r := by
      have hle : δ y ≤ min (y.1 s r - lo s r) (hi s r - y.1 s r) :=
        (min_le_left _ _).trans (Finset.inf'_le
          (Option.elim' (1 : ℝ) fun sr : S × Fin k ↦ min (coord y sr.1 sr.2 - lo sr.1 sr.2) (hi sr.1 sr.2 - coord y sr.1 sr.2))
          (Finset.mem_univ (some (s, r))))
      exact ⟨by linarith [min_le_left (y.1 s r - lo s r) (hi s r - y.1 s r)],
        by linarith [min_le_right (y.1 s r - lo s r) (hi s r - y.1 s r)]⟩
    have hδ_sep (y : Y) {s₁ s₂ : S} (hR : R s₁ s₂) :
        ∃ r : Fin k, y.1 s₁ r + δ y ≤ y.1 s₂ r - δ y ∨ y.1 s₂ r + δ y ≤ y.1 s₁ r - δ y := by
      have hmem : some (s₁, s₂) ∈ T₂ :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(s₁, s₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩, rfl⟩)
      have hle : δ y ≤ distInf y s₁ s₂ / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le (Option.elim' (1 : ℝ) fun p : S × S ↦ distInf y p.1 p.2 / 2) hmem)
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' hFin (fun r : Fin k ↦ |coord y s₁ r - coord y s₂ r|)
      refine ⟨r, ?_⟩
      rcases le_total (y.1 s₁ r) (y.1 s₂ r) with h12 | h21
      · left; rw [abs_of_nonpos (sub_nonpos.2 h12)] at hr; linarith
      · right; rw [abs_of_nonneg (sub_nonneg.2 h21)] at hr; linarith
    let sec : C(Y, X) :=
      ⟨fun y ↦ ⟨fun s r ↦ (δ y, y.1 s r),
        fun s r ↦ ⟨hδ_pos y, (hδ_bdry y s r).1, (hδ_bdry y s r).2⟩,
        fun s₁ s₂ hR ↦ hδ_sep y hR⟩,
        Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦
          hδ_cont.prodMk (hcoord_cont s r)) _⟩
    let midMap : C(X, X) :=
      ⟨fun c ↦ ⟨fun s r ↦ (min (c.1 s r).1 (δ (ev c)), (c.1 s r).2),
        fun s r ↦ ⟨lt_min (c.2.1 s r).1 (hδ_pos (ev c)),
          by linarith [(c.2.1 s r).2.1, min_le_left (c.1 s r).1 (δ (ev c))],
          by linarith [(c.2.1 s r).2.2, min_le_left (c.1 s r).1 (δ (ev c))]⟩,
        fun s₁ s₂ hR ↦ by
          obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
          exact ⟨r, by rcases hr with h | h
                       · left; linarith [min_le_left (c.1 s₁ r).1 (δ (ev c)), min_le_left (c.1 s₂ r).1 (δ (ev c))]
                       · right; linarith [min_le_left (c.1 s₁ r).1 (δ (ev c)), min_le_left (c.1 s₂ r).1 (δ (ev c))]⟩⟩,
        Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦
          ((continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))).min
            (hδ_cont.comp ev.continuous)).prodMk
            (continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)))) _⟩
    have hH1 : ContinuousMap.Homotopy (ContinuousMap.id X) midMap :=
      { toFun := fun ⟨t, c⟩ ↦
          ⟨fun s r ↦ ((1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)), (c.1 s r).2),
            fun s r ↦ by
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have ha := (c.2.1 s r).1
              have hm := lt_min ha (hδ_pos (ev c))
              have hle : (1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)) ≤ (c.1 s r).1 := by
                nlinarith [min_le_left (c.1 s r).1 (δ (ev c))]
              have hpos : 0 < (1 - (t : ℝ)) * (c.1 s r).1 + (t : ℝ) * min (c.1 s r).1 (δ (ev c)) := by
                rcases eq_or_lt_of_le ht0 with h0 | h0
                · rw [← h0]; linarith
                · nlinarith
              exact ⟨hpos, by linarith [(c.2.1 s r).2.1], by linarith [(c.2.1 s r).2.2]⟩,
            fun s₁ s₂ hR ↦ by
              obtain ⟨r, hr⟩ := c.2.2 s₁ s₂ hR
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have hle1 : (1 - (t : ℝ)) * (c.1 s₁ r).1 + (t : ℝ) * min (c.1 s₁ r).1 (δ (ev c)) ≤ (c.1 s₁ r).1 := by
                nlinarith [min_le_left (c.1 s₁ r).1 (δ (ev c))]
              have hle2 : (1 - (t : ℝ)) * (c.1 s₂ r).1 + (t : ℝ) * min (c.1 s₂ r).1 (δ (ev c)) ≤ (c.1 s₂ r).1 := by
                nlinarith [min_le_left (c.1 s₂ r).1 (δ (ev c))]
              exact ⟨r, by rcases hr with h | h <;> [left; right] <;> linarith⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦ ?_) _
          have ht : Continuous (fun p : unitInterval × X ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ha : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).1) :=
            continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hb : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).2) :=
            continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hδ' : Continuous (fun p : unitInterval × X ↦ δ (ev p.2)) :=
            hδ_cont.comp (ev.continuous.comp continuous_snd)
          exact (((continuous_const.sub ht).mul ha).add (ht.mul (ha.min hδ'))).prodMk hb
        map_zero_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp
        map_one_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [midMap] }
    have hH2 : ContinuousMap.Homotopy midMap (sec.comp ev) :=
      { toFun := fun ⟨t, c⟩ ↦
          ⟨fun s r ↦ ((1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c), (c.1 s r).2),
            fun s r ↦ by
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hd := hδ_pos (ev c)
              have hm := lt_min (c.2.1 s r).1 hd
              have hle : (1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s r).1 (δ (ev c))]
              have hpos : 0 < (1 - (t : ℝ)) * min (c.1 s r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) := by
                rcases eq_or_lt_of_le ht0 with h0 | h0
                · rw [← h0]; linarith
                · nlinarith
              have hb := hδ_bdry (ev c) s r
              have hEV : (ev c).1 s r = (c.1 s r).2 := rfl
              rw [hEV] at hb
              exact ⟨hpos, by linarith [hb.1], by linarith [hb.2]⟩,
            fun s₁ s₂ hR ↦ by
              obtain ⟨r, hr⟩ := hδ_sep (ev c) hR
              have hEV₁ : (ev c).1 s₁ r = (c.1 s₁ r).2 := rfl
              have hEV₂ : (ev c).1 s₂ r = (c.1 s₂ r).2 := rfl
              rw [hEV₁, hEV₂] at hr
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hle1 : (1 - (t : ℝ)) * min (c.1 s₁ r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s₁ r).1 (δ (ev c))]
              have hle2 : (1 - (t : ℝ)) * min (c.1 s₂ r).1 (δ (ev c)) + (t : ℝ) * δ (ev c) ≤ δ (ev c) := by
                nlinarith [min_le_right (c.1 s₂ r).1 (δ (ev c))]
              exact ⟨r, by rcases hr with h | h <;> [left; right] <;> linarith⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun s ↦ continuous_pi fun r ↦ ?_) _
          have ht : Continuous (fun p : unitInterval × X ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ha : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).1) :=
            continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hb : Continuous (fun p : unitInterval × X ↦ (p.2.1 s r).2) :=
            continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp
              (continuous_subtype_val.comp continuous_snd)))
          have hδ' : Continuous (fun p : unitInterval × X ↦ δ (ev p.2)) :=
            hδ_cont.comp (ev.continuous.comp continuous_snd)
          exact (((continuous_const.sub ht).mul (ha.min hδ')).add (ht.mul hδ')).prodMk hb
        map_zero_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [midMap]
        map_one_left := fun c ↦ by apply Subtype.ext; funext s r; apply Prod.ext <;> simp [sec, ev, graphRectCenter] }
    refine ⟨⟨ev, sec, ?_, ?_⟩, rfl⟩
    · exact ⟨(hH1.trans hH2).symm⟩
    · rw [show ev.comp sec = ContinuousMap.id Y from ContinuousMap.ext fun y ↦ Subtype.ext rfl]

/-- The space of single-interval rectilinear embeddings `(-1, 1) → (a, b)` for `a < b` is
contractible (being nonempty and convex in `ℝ × ℝ`). -/
theorem contractibleSpace_singleIntervalRect {a b : ℝ} (hab : a < b) :
    ContractibleSpace { c : ℝ × ℝ // 0 < c.1 ∧ a ≤ c.2 - c.1 ∧ c.2 + c.1 ≤ b } := by
  let S : Set (ℝ × ℝ) := { c | 0 < c.1 ∧ a ≤ c.2 - c.1 ∧ c.2 + c.1 ≤ b }
  have hconv : Convex ℝ S := by
    rintro ⟨x₁, x₂⟩ ⟨hx1, hx2, hx3⟩ ⟨y₁, y₂⟩ ⟨hy1, hy2, hy3⟩ r s hr hs hrs
    dsimp only at hx1 hx2 hx3 hy1 hy2 hy3
    refine ⟨?_, ?_, ?_⟩
    · change 0 < r * x₁ + s * y₁
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    · change a ≤ (r * x₂ + s * y₂) - (r * x₁ + s * y₁)
      have h1 : r * a ≤ r * (x₂ - x₁) := mul_le_mul_of_nonneg_left hx2 hr
      have h2 : s * a ≤ s * (y₂ - y₁) := mul_le_mul_of_nonneg_left hy2 hs
      have h3 : r * a + s * a = a := by rw [← add_mul, hrs, one_mul]
      linarith
    · change (r * x₂ + s * y₂) + (r * x₁ + s * y₁) ≤ b
      have h1 : r * (x₂ + x₁) ≤ r * b := mul_le_mul_of_nonneg_left hx3 hr
      have h2 : s * (y₂ + y₁) ≤ s * b := mul_le_mul_of_nonneg_left hy3 hs
      have h3 : r * b + s * b = b := by rw [← add_mul, hrs, one_mul]
      linarith
  exact hconv.contractibleSpace ⟨((b - a) / 2, (a + b) / 2), by linarith, by linarith, by linarith⟩

/-- For any subsingleton index type `S`, `RectilinearEmbedding k S` is contractible. -/
theorem contractibleSpace_rectilinearEmbedding_subsingleton (k : ℕ) (S : Type u) [Subsingleton S] :
    ContractibleSpace (RectilinearEmbedding k S) := by
  let U : Set (S → Fin k → ℝ × ℝ) :=
    { c | ∀ s r, 0 < (c s r).1 ∧ -1 ≤ (c s r).2 - (c s r).1 ∧ (c s r).2 + (c s r).1 ≤ 1 }
  have hU_eq : ∀ c : S → Fin k → ℝ × ℝ,
      c ∈ U → Function.Injective (fun q : OpenCube k × S ↦
        fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) := by
    intro c hc ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    have hs : s₁ = s₂ := Subsingleton.elim s₁ s₂
    subst hs
    refine Prod.ext (funext fun r ↦ Subtype.ext ?_) rfl
    have hpos := (hc s₁ r).1
    have hEq := congrFun h r
    nlinarith
  let e : RectilinearEmbedding k S ≃ₜ U :=
    { toFun := fun f ↦ ⟨f.1, f.2.1⟩
      invFun := fun f ↦ ⟨f.1, f.2, hU_eq f.1 f.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hconv : Convex ℝ U := by
    intro c₁ hc₁ c₂ hc₂ r s hr hs hrs s' i
    have h1 := hc₁ s' i
    have h2 := hc₂ s' i
    refine ⟨?_, ?_, ?_⟩
    · change 0 < r * (c₁ s' i).1 + s * (c₂ s' i).1
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    · change -1 ≤ (r * (c₁ s' i).2 + s * (c₂ s' i).2) - (r * (c₁ s' i).1 + s * (c₂ s' i).1)
      nlinarith
    · change (r * (c₁ s' i).2 + s * (c₂ s' i).2) + (r * (c₁ s' i).1 + s * (c₂ s' i).1) ≤ 1
      nlinarith
  exact @Homeomorph.contractibleSpace (RectilinearEmbedding k S) U _ _
    (hconv.contractibleSpace ⟨fun _ _ ↦ (1, 0), fun _ _ ↦ by norm_num⟩) e

section DisjointUnionStrata

open ContinuousMap

/-- A continuous map obtained by assembling the maps on the strata of a disjoint union. -/
def sigmaCenterMap {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, C(X i, Y i)) : C(Sigma X, Sigma Y) :=
  ⟨Sigma.map id (fun i ↦ f i), continuous_sigma_map.2 (fun i ↦ (f i).continuous)⟩

private def sigmaCenterHomotopy {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f g : ∀ i, C(X i, Y i)} (H : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (sigmaCenterMap f) (sigmaCenterMap g) where
  toFun p := ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
  continuous_toFun := by
    let e : unitInterval × Sigma X ≃ₜ (Σ i, X i × unitInterval) :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    have hc : Continuous (fun p : Σ i, X i × unitInterval ↦
        (⟨p.1, H p.1 p.2.swap⟩ : Sigma Y)) := by
      apply continuous_sigma
      intro i
      exact continuous_sigmaMk.comp ((H i).continuous.comp continuous_swap)
    change Continuous ((fun p : Σ i, X i × unitInterval ↦
      (⟨p.1, H p.1 p.2.swap⟩ : Sigma Y)) ∘ e)
    exact hc.comp e.continuous
  map_zero_left p := congrArg (Sigma.mk p.1) ((H p.1).map_zero_left p.2)
  map_one_left p := congrArg (Sigma.mk p.1) ((H p.1).map_one_left p.2)

/-- Objectwise homotopy equivalences assemble over the discrete index of a sum. -/
def sigmaCenterEquiv {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, X i ≃ₕ Y i) : (Sigma X) ≃ₕ (Sigma Y) where
  toFun := sigmaCenterMap fun i ↦ (e i).toFun
  invFun := sigmaCenterMap fun i ↦ (e i).invFun
  left_inv := by
    classical
    exact ⟨sigmaCenterHomotopy fun i ↦ (e i).left_inv.some⟩
  right_inv := by
    classical
    exact ⟨sigmaCenterHomotopy fun i ↦ (e i).right_inv.some⟩

/-- An open decomposition by disjoint fibers carries the disjoint-union topology. -/
def sigmaOpenFibers {Z A : Type u} [TopologicalSpace Z] (f : Z → A)
    (h : ∀ a, IsOpen (f ⁻¹' {a})) : Z ≃ₜ (Σ a : A, ↥(f ⁻¹' {a})) := by
  let e : (Σ a : A, ↥(f ⁻¹' {a})) ≃ Z :=
    { toFun := fun x ↦ x.2.val
      invFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      left_inv := by
        rintro ⟨a, x, hx⟩
        change f x = a at hx
        subst a
        rfl
      right_inv := fun _ ↦ rfl }
  have hcont : Continuous e := continuous_sigma fun a ↦
    continuous_subtype_val (p := fun x ↦ f x ∈ ({a} : Set A))
  have hopen : IsOpenMap e := by
    intro U hU
    have hEq : e '' U =
        ⋃ a : A, (Subtype.val : ↥(f ⁻¹' {a}) → Z) ''
          ((Sigma.mk (β := fun b : A ↦ ↥(f ⁻¹' {b})) a) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Set.mem_iUnion.2 ⟨y.1, y.2, hy, rfl⟩
      · intro hx
        obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
        exact ⟨⟨a, y⟩, hy, rfl⟩
    rw [hEq]
    exact isOpen_iUnion fun a ↦ (h a).isOpenMap_subtype_val _ ((isOpen_sigma_iff.1 hU) a)
  exact (e.toHomeomorphOfContinuousOpen hcont hopen).symm

end DisjointUnionStrata

end

end HigherAlgebra.Topology

end

universe u

namespace HigherAlgebra.Topology

noncomputable section

/-- The subspace of a disjoint union specified by a predicate on the summand and a
predicate in each summand is the corresponding disjoint union of subspaces. -/
def sigmaRestrictedHomeomorph {A : Type u} {X : A → Type u} [∀ a, TopologicalSpace (X a)]
    (P : A → Prop) (Q : ∀ a, X a → Prop) :
    {x : Sigma X // P x.1 ∧ Q x.1 x.2} ≃ₜ (Σ a : Subtype P, {x : X a.1 // Q a.1 x}) := by
  let D := {x : Sigma X // P x.1 ∧ Q x.1 x.2}
  let Y := Σ a : Subtype P, {x : X a.1 // Q a.1 x}
  let e : Y ≃ D :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, x.1.2, x.2.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc : Continuous e := continuous_sigma fun _ ↦
    Continuous.subtype_mk (continuous_sigmaMk.comp continuous_subtype_val) _
  have ho : IsOpenMap e := by
    intro U hU
    let O (a : Subtype P) :=
      (Sigma.mk (β := fun i : Subtype P ↦ {x : X i.1 // Q i.1 x}) a) ⁻¹' U
    have hb (a : Subtype P) : IsOpen (O a) := (isOpen_sigma_iff.1 hU) a
    choose V hV hEq using fun a ↦ isOpen_induced_iff.1 (hb a)
    have he : e '' U = Subtype.val ⁻¹' (⋃ a : Subtype P, Sigma.mk a.1 '' V a) := by
      ext z
      constructor
      · rintro ⟨⟨a, x⟩, hx, rfl⟩
        have hx' : x ∈ O a := hx
        rw [← hEq a] at hx'
        exact Set.mem_iUnion.2 ⟨a, x.1, hx', rfl⟩
      · rintro hz
        obtain ⟨a, x, hx, he⟩ := Set.mem_iUnion.1 hz
        obtain ⟨_, hQ⟩ := z.2
        rw [← he] at hQ
        let y : {x : X a.1 // Q a.1 x} := ⟨x, hQ⟩
        have hy : y ∈ O a := (hEq a) ▸ hx
        exact ⟨⟨a, y⟩, hy, Subtype.ext he⟩
    rw [he]
    exact (isOpen_iUnion fun a ↦ isOpenMap_sigmaMk _ (hV a)).preimage continuous_subtype_val
  exact (e.toHomeomorphOfContinuousOpen hc ho).symm

/-- Dependent product subtype homeomorphism `Π a, {x : X a // Q a x}`. -/
def piRestrictedHomeomorph {A : Type u} {X : A → Type u} [∀ a, TopologicalSpace (X a)]
    (Q : ∀ a, X a → Prop) :
    {x : ∀ a, X a // ∀ a, Q a (x a)} ≃ₜ ∀ a, {x : X a // Q a x} where
  toEquiv := Equiv.subtypePiEquivPi
  continuous_toFun := continuous_pi fun a ↦
    Continuous.subtype_mk ((continuous_apply a).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun a ↦ continuous_subtype_val.comp (continuous_apply a)) _

/-- Stratumwise homeomorphisms induce a homeomorphism of disjoint unions. -/
def sigmaStratumHomeomorph {I : Type u} {X Y : I → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i) :
    Sigma X ≃ₜ Sigma Y where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun y := ⟨y.1, (e y.1).symm y.2⟩
  left_inv x := congrArg (Sigma.mk x.1) ((e x.1).symm_apply_apply x.2)
  right_inv y := congrArg (Sigma.mk y.1) ((e y.1).apply_symm_apply y.2)
  continuous_toFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (e i).symm.continuous

section SplitCoordinateCharts

open HigherAlgebra.Topology

noncomputable section

def verticalEval {k : ℕ} {S : Type u} (f : RectilinearEmbedding (k + 1) S)
    (i : S) (x : OpenCube (k + 1)) : ℝ :=
  (f.1 i 0).1 * (x 0).1 + (f.1 i 0).2

private def horizontalEval {k : ℕ} {S : Type u} (f : RectilinearEmbedding (k + 1) S)
    (i : S) (x : OpenCube (k + 1)) (r : Fin k) : ℝ :=
  (f.1 i r.succ).1 * (x r.succ).1 + (f.1 i r.succ).2

/-- A chart of the restricted cubes piece with the component of each vertical interval fixed. -/
abbrev CubesRectChart (k : ℕ) {S : Type u} (lo hi : S → ℝ) (R : S → S → Prop) :=
  { f : RectilinearEmbedding (k + 1) S //
    (∀ i x, verticalEval f i x ∈ Set.Ioo (lo i) (hi i)) ∧
    (∀ i j, R i j → ∀ x y, horizontalEval f i x ≠ horizontalEval f j y) }

theorem verticalBounds {k : ℕ} {S : Type u} {lo hi : S → ℝ}
    {f : RectilinearEmbedding (k + 1) S}
    (h : ∀ i x, verticalEval f i x ∈ Set.Ioo (lo i) (hi i)) (i : S) :
    lo i ≤ (f.1 i 0).2 - (f.1 i 0).1 ∧ (f.1 i 0).2 + (f.1 i 0).1 ≤ hi i := by
  let a := (f.1 i 0).1
  let b := (f.1 i 0).2
  have ha : 0 < a := (f.2.1 i 0).1
  have hImg : (a * · + b) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (b - a) (b + a) := by
    rw [Set.image_affine_Ioo ha]
    congr 1 <;> ring
  apply (Set.Ioo_subset_Ioo_iff (by linarith : b - a < b + a)).1
  rw [← hImg]
  rintro _ ⟨x, hx, rfl⟩
  exact h i (fun _ ↦ ⟨x, hx⟩)

private def verticalGraph {k : ℕ} {S : Type u} {lo hi : S → ℝ} {R : S → S → Prop}
    (f : CubesRectChart k lo hi R) :
    GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False) :=
  ⟨fun i _ ↦ f.1.1 i 0,
    ⟨fun i _ ↦ ⟨(f.1.2.1 i 0).1, verticalBounds f.2.1 i⟩, fun _ _ h ↦ h.elim⟩⟩

private def horizontalGraph {k : ℕ} {S : Type u} {lo hi : S → ℝ} {R : S → S → Prop}
    (f : CubesRectChart k lo hi R) :
    GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R :=
  ⟨fun i r ↦ f.1.1 i r.succ, ⟨fun i r ↦ f.1.2.1 i r.succ, fun i j hij ↦ by
    apply (disjoint_openBoxes_iff _ _ (fun r ↦ (f.1.2.1 i r.succ).1)
      (fun r ↦ (f.1.2.1 j r.succ).1)).1
    intro x y h
    let x' : OpenCube (k + 1) := Fin.cases (openCubeOrigin 1 0) x
    let y' : OpenCube (k + 1) := Fin.cases (openCubeOrigin 1 0) y
    exact f.2.2 i j hij x' y' h⟩⟩

variable {S : Type u} {lo hi : S → ℝ} {R : S → S → Prop} {k : ℕ}

private def fromGraphs
    (hlo : ∀ i, -1 ≤ lo i) (hhi : ∀ i, hi i ≤ 1)
    (hR : ∀ i j, i ≠ j → ¬ R i j → Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j)))
    (v : GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False))
    (w : GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R) :
    CubesRectChart k lo hi R := by
  let c (i : S) : Fin (k + 1) → ℝ × ℝ := Fin.cases (v.1 i 0) (w.1 i)
  have hbounds (i : S) (r : Fin (k + 1)) :
      0 < (c i r).1 ∧ -1 ≤ (c i r).2 - (c i r).1 ∧ (c i r).2 + (c i r).1 ≤ 1 := by
    cases r using Fin.cases with
    | zero =>
      have h := v.2.1 i 0
      exact ⟨h.1, (hlo i).trans h.2.1, h.2.2.trans (hhi i)⟩
    | succ r => exact w.2.1 i r
  have hv (i : S) (x : OpenCube (k + 1)) :
      (c i 0).1 * (x 0).1 + (c i 0).2 ∈ Set.Ioo (lo i) (hi i) := by
    change (v.1 i 0).1 * (x 0).1 + (v.1 i 0).2 ∈ Set.Ioo (lo i) (hi i)
    have hbox := v.2.1 i 0
    have hx := (x 0).2
    constructor <;> nlinarith [hbox.1, hbox.2.1, hbox.2.2, hx.1, hx.2]
  have hw (i j : S) (h : R i j) (x y : OpenCube (k + 1)) :
      (fun r : Fin k ↦ (c i r.succ).1 * (x r.succ).1 + (c i r.succ).2) ≠
        fun r : Fin k ↦ (c j r.succ).1 * (y r.succ).1 + (c j r.succ).2 :=
    (disjoint_openBoxes_iff (w.1 i) (w.1 j) (fun r ↦ (w.2.1 i r).1)
      (fun r ↦ (w.2.1 j r).1)).2 (w.2.2 i j h) _ _
  refine ⟨⟨c, hbounds, ?_⟩, hv, hw⟩
  rintro ⟨x, i⟩ ⟨y, j⟩ hxy
  have e : i = j := by
    by_contra hi
    by_cases h : R i j
    · exact hw i j h x y (funext fun r ↦ congrFun hxy r.succ)
    · have h0 := congrFun hxy (0 : Fin (k + 1))
      change (c i 0).1 * (x 0).1 + (c i 0).2 = (c j 0).1 * (y 0).1 + (c j 0).2 at h0
      have hy := hv j y
      rw [← h0] at hy
      exact (Set.disjoint_left.1 (hR i j hi h)) (hv i x) hy
  subst j
  refine Prod.ext ?_ rfl
  funext r
  apply Subtype.ext
  exact mul_left_cancel₀ (ne_of_gt (hbounds i r).1) (add_right_cancel (congrFun hxy r))

def cubesRectChartHomeomorph
    (hlo : ∀ i, -1 ≤ lo i) (hhi : ∀ i, hi i ≤ 1)
    (hR : ∀ i j, i ≠ j → ¬ R i j → Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))) :
    CubesRectChart k lo hi R ≃ₜ
      GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False) ×
      GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R where
  toFun f := (verticalGraph f, horizontalGraph f)
  invFun f := fromGraphs hlo hhi hR f.1 f.2
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i r
    cases r using Fin.cases <;> rfl
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i r
      have e : r = 0 := Subsingleton.elim _ _
      subst r
      rfl
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ continuous_pi fun _ ↦
        (continuous_apply (0 : Fin (k + 1))).comp
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
    · apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ continuous_pi fun r ↦
        (continuous_apply r.succ).comp
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro r
    cases r using Fin.cases with
    | zero =>
      exact (continuous_apply (0 : Fin 1)).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    | succ r =>
      exact (continuous_apply r).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))


end

end SplitCoordinateCharts

section AmbientRectilinearGraph

open HigherAlgebra.Topology

private abbrev BoxCoefficients (k : ℕ) (S : Type u) := S → Fin k → ℝ × ℝ

private abbrev ambientBounds {k : ℕ} {S : Type u} (c : BoxCoefficients k S) :=
  ∀ s r, 0 < (c s r).1 ∧ -1 ≤ (c s r).2 - (c s r).1 ∧ (c s r).2 + (c s r).1 ≤ 1

private abbrev evaluate {k : ℕ} {S : Type u} (c : BoxCoefficients k S) (q : OpenCube k × S) :
    Fin k → ℝ :=
  fun r ↦ (c q.2 r).1 * (q.1 r).1 + (c q.2 r).2

private theorem coordinateEvaluation_injective {k : ℕ} {S : Type u}
    {c : BoxCoefficients k S} (h : ambientBounds c) (i : S) :
    Function.Injective (fun x : OpenCube k ↦ evaluate c (x, i)) := by
  intro x y heq
  funext r
  apply Subtype.ext
  exact mul_left_cancel₀ (ne_of_gt (h i r).1) (add_right_cancel (congrFun heq r))

private theorem ambientGraph_predicate {k : ℕ} {S : Type u} (c : BoxCoefficients k S) :
    (ambientBounds c ∧ Function.Injective (evaluate c)) ↔
      (ambientBounds c ∧ ∀ i j : S, i ≠ j → ∃ r : Fin k,
        (c i r).2 + (c i r).1 ≤ (c j r).2 - (c j r).1 ∨
        (c j r).2 + (c j r).1 ≤ (c i r).2 - (c i r).1) := by
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨h, fun i j hij ↦ ?_⟩
    apply (disjoint_openBoxes_iff (c i) (c j) (fun r ↦ (h i r).1) (fun r ↦ (h j r).1)).1
    intro x y eq
    exact hij (congrArg Prod.snd (hi (a₁ := (x, i)) (a₂ := (y, j)) eq))
  · rintro ⟨h, hsep⟩
    refine ⟨h, ?_⟩
    rintro ⟨x, i⟩ ⟨y, j⟩ eq
    have hij : i = j := by
      by_contra hne
      exact (disjoint_openBoxes_iff (c i) (c j) (fun r ↦ (h i r).1)
        (fun r ↦ (h j r).1)).2 (hsep i j hne) x y eq
    subst j
    exact congrArg (·, i) (coordinateEvaluation_injective h i eq)

private abbrev ambientRectCondition {k : ℕ} {S : Type u} : Set (BoxCoefficients k S) :=
  { c | ambientBounds c ∧ Function.Injective (evaluate c) }

private abbrev ambientGraphCondition {k : ℕ} {S : Type u} : Set (BoxCoefficients k S) :=
  { c | ambientBounds c ∧ ∀ i j : S, i ≠ j → ∃ r : Fin k,
      (c i r).2 + (c i r).1 ≤ (c j r).2 - (c j r).1 ∨
      (c j r).2 + (c j r).1 ≤ (c i r).2 - (c i r).1 }

def ambientRectToGraph (k : ℕ) (S : Type u) :
    RectilinearEmbedding k S ≃ₜ GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) (fun i j : S ↦ i ≠ j) :=
  Homeomorph.setCongr
    (show ambientRectCondition (k := k) (S := S) = ambientGraphCondition from
      Set.ext ambientGraph_predicate)

end AmbientRectilinearGraph

section GroupedHorizontalCharts

open HigherAlgebra.Topology ContinuousMap

noncomputable section

variable {A : Type u} {B : A → Type u} {d : ℕ}

private abbrev GroupRect (d : ℕ) (B : A → Type u) (a : A) :=
  GraphRect d (fun (_ : B a) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·)

private abbrev GroupConf (d : ℕ) (B : A → Type u) (a : A) :=
  GraphConf d (fun (_ : B a) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·)

private abbrev GroupRelation (R : A → A → Prop) (x y : Sigma B) : Prop :=
  x ≠ y ∧ R x.1 y.1

abbrev GroupedRect (d : ℕ) (B : A → Type u) (R : A → A → Prop) :=
  { f : ∀ a, GroupRect d B a //
    ∀ (a b : A) (i : B a) (j : B b), a ≠ b → R a b → ∃ r : Fin d,
      (f a |>.1 i r).2 + (f a |>.1 i r).1 ≤ (f b |>.1 j r).2 - (f b |>.1 j r).1 ∨
      (f b |>.1 j r).2 + (f b |>.1 j r).1 ≤ (f a |>.1 i r).2 - (f a |>.1 i r).1 }

abbrev GroupedConf (d : ℕ) (B : A → Type u) (R : A → A → Prop) :=
  { f : ∀ a, GroupConf d B a //
    ∀ (a b : A) (i : B a) (j : B b), a ≠ b → R a b → (f a).1 i ≠ (f b).1 j }

/-- Flattening the labels gives the horizontal graph rectangle model of a wreath piece. -/
def groupedRectChart {R : A → A → Prop} (hR : ∀ a, R a a) :
    GroupedRect d B R ≃ₜ
      GraphRect d (fun (_ : Sigma B) _ ↦ -1) (fun _ _ ↦ 1) (GroupRelation R) where
  toFun f :=
    ⟨fun x ↦ (f.1 x.1).1 x.2, fun x r ↦ (f.1 x.1).2.1 x.2 r, by
      rintro ⟨a, i⟩ ⟨b, j⟩ ⟨h, hrel⟩
      by_cases e : a = b
      · subst b
        exact (f.1 a).2.2 i j (fun hij ↦ h (congrArg (Sigma.mk a) hij))
      · exact f.2 a b i j e hrel⟩
  invFun f :=
    ⟨fun a ↦ ⟨fun i ↦ f.1 ⟨a, i⟩, fun i r ↦ f.2.1 ⟨a, i⟩ r,
      fun i j h ↦ f.2.2 ⟨a, i⟩ ⟨a, j⟩ ⟨fun e ↦ h (eq_of_heq (Sigma.mk.inj_iff.1 e).2), hR a⟩⟩,
      fun a b i j h hab ↦ f.2.2 ⟨a, i⟩ ⟨b, j⟩ ⟨fun e ↦ h (congrArg Sigma.fst e), hab⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun x ↦ (continuous_apply x.2).comp (continuous_subtype_val.comp
      ((continuous_apply x.1).comp continuous_subtype_val))) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (⟨a, i⟩ : Sigma B)).comp continuous_subtype_val

/-- On centers the same flattening remembers exactly the distinctness constraints. -/
private def groupedConfChart {R : A → A → Prop} (hR : ∀ a, R a a) :
    GroupedConf d B R ≃ₜ
      GraphConf d (fun (_ : Sigma B) _ ↦ -1) (fun _ _ ↦ 1) (GroupRelation R) where
  toFun f :=
    ⟨fun x ↦ (f.1 x.1).1 x.2, fun x r ↦ (f.1 x.1).2.1 x.2 r, by
      rintro ⟨a, i⟩ ⟨b, j⟩ ⟨h, hrel⟩
      by_cases e : a = b
      · subst b
        exact (f.1 a).2.2 i j (fun hij ↦ h (congrArg (Sigma.mk a) hij))
      · exact f.2 a b i j e hrel⟩
  invFun f :=
    ⟨fun a ↦ ⟨fun i ↦ f.1 ⟨a, i⟩, fun i r ↦ f.2.1 ⟨a, i⟩ r,
      fun i j h ↦ f.2.2 ⟨a, i⟩ ⟨a, j⟩ ⟨fun e ↦ h (eq_of_heq (Sigma.mk.inj_iff.1 e).2), hR a⟩⟩,
      fun a b i j h hab ↦ f.2.2 ⟨a, i⟩ ⟨b, j⟩ ⟨fun e ↦ h (congrArg Sigma.fst e), hab⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun x ↦ (continuous_apply x.2).comp (continuous_subtype_val.comp
      ((continuous_apply x.1).comp continuous_subtype_val))) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (⟨a, i⟩ : Sigma B)).comp continuous_subtype_val

/-- This homotopy equivalence evaluates the inner wreath cubical data at the same centers. -/
theorem groupedRectCenter_homotopyEquiv [Finite A] [∀ a, Finite (B a)] {R : A → A → Prop}
    (hR : ∀ a, R a a) :
    ∃ e : GroupedRect d B R ≃ₕ GroupedConf d B R,
      ∀ f a i r, ((e f).1 a).1 i r = ((f.1 a).1 i r).2 := by
  obtain ⟨e, he⟩ := graphRectCenter_homotopyEquiv (k := d)
    (fun (_ : Sigma B) _ ↦ -1) (fun _ _ ↦ 1) (GroupRelation R)
  refine ⟨(groupedRectChart hR).toHomotopyEquiv.trans
    (e.trans (groupedConfChart hR).symm.toHomotopyEquiv), ?_⟩
  intro f a i r
  change (e.toFun (groupedRectChart hR f)).1 ⟨a, i⟩ r = ((f.1 a).1 i r).2
  rw [he]
  rfl

end

end GroupedHorizontalCharts

section UnpuncturedCenterEquivalence

open HigherAlgebra.Topology ContinuousMap

noncomputable section

private abbrev emptyCenters (k : ℕ) : PEmpty.{u + 1} → OpenCube k := PEmpty.elim

private def unpuncturedRectChart (k : ℕ) (I : Type u) :
    RectilinearEmbedding k I ≃ₜ ↥(rectilinearCoveringSet (I := I) (emptyCenters k)) where
  toFun f :=
    ⟨⟨Sum.elim f.1 PEmpty.elim, by
        rintro (i | j) r
        · exact f.2.1 i r
        · exact PEmpty.elim j, by
        rintro ⟨x, i | i⟩ ⟨y, j | j⟩ h
        · have he : (x, i) = (y, j) := f.2.2 h
          exact congrArg (Prod.map id Sum.inl) he
        · exact PEmpty.elim j
        · exact PEmpty.elim i
        · exact PEmpty.elim i⟩, fun j ↦ PEmpty.elim j⟩
  invFun f := ⟨fun i ↦ f.1.1 (Sum.inl i), fun i r ↦ f.1.2.1 (Sum.inl i) r, by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    have he : (x, Sum.inl i) = (y, Sum.inl j) := f.1.2.2 h
    exact congrArg (Prod.map id (Sum.elim id PEmpty.elim)) he⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact PEmpty.elim i
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro (i | j)
    · exact (continuous_apply i).comp continuous_subtype_val
    · exact PEmpty.elim j
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (continuous_apply (Sum.inl i : I ⊕ PEmpty.{u + 1})).comp
      (continuous_subtype_val.comp continuous_subtype_val)

abbrev RectCenters (k : ℕ) (I : Type u) :=
  GraphConf k (fun (_ : I) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·)

private def unpuncturedCenterChart (k : ℕ) (I : Type u) :
    ConfigurationSpace I {x : OpenCube k // x ∉ Set.range (emptyCenters k)} ≃ₜ RectCenters k I where
  toFun f := ⟨fun i r ↦ ((f.1 i).1 r).1, fun i r ↦ ((f.1 i).1 r).2, by
    intro i j hne h
    apply hne
    apply f.2
    apply Subtype.ext
    funext r
    exact Subtype.ext (congrFun h r)⟩
  invFun f := ⟨fun i ↦ ⟨fun r ↦ ⟨f.1 i r, f.2.1 i r⟩, fun h ↦
      h.elim fun j _ ↦ PEmpty.elim j⟩, by
    intro i j h
    by_contra hne
    exact f.2.2 i j hne (funext fun r ↦ congrArg (fun x ↦ (x.val r).val) h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ continuous_pi fun r ↦ continuous_subtype_val.comp
      ((continuous_apply r).comp (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    apply continuous_pi
    intro r
    apply Continuous.subtype_mk
    have hi : Continuous (fun f : RectCenters k I ↦ f.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (continuous_apply r).comp hi

/-- The ambient center equivalence uses the unpunctured specialization of HA 5.1.1.3. -/
theorem unpuncturedRectCenter_homotopyEquiv (k : ℕ) (I : Type u) [Finite I] :
    ∃ e : RectilinearEmbedding k I ≃ₕ RectCenters k I,
      ∀ f i r, (e f).1 i r = (f.1 i r).2 := by
  obtain ⟨_, ev, he, e, h⟩ := rectilinearEvaluation_homotopyEquiv
    k I PEmpty.{u + 1} (emptyCenters k) (fun j ↦ PEmpty.elim j)
  refine ⟨(unpuncturedRectChart k I).toHomotopyEquiv.trans
    (e.trans (unpuncturedCenterChart k I).toHomotopyEquiv), ?_⟩
  intro f i r
  change (((e.toFun (unpuncturedRectChart k I f)).1 i).1 r).1 = (f.1 i r).2
  rw [h, show ev (unpuncturedRectChart k I f) =
    rectilinearOriginEval (emptyCenters k) (unpuncturedRectChart k I f) from congrFun he _]
  change (f.1 i r).1 * 0 + (f.1 i r).2 = (f.1 i r).2
  rw [mul_zero, zero_add]

end

end UnpuncturedCenterEquivalence

end

end HigherAlgebra.Topology
