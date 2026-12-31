module

public import HigherAlgebra.Topology.ConfigurationSpace
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Rectilinear embeddings of cubes and configuration spaces

This module proves Higher Algebra Lemma 5.1.1.3: for `k ≥ 0`, finite sets `I` and `J`, and an
injective map `p : J → (-1, 1)^k`, the subspace `U ⊆ Rect((-1, 1)^k × (I ⊕ J), (-1, 1)^k)` of
rectilinear embeddings whose `j`-th cube contains `p j` for every `j ∈ J` is open, and evaluation
at the origin `0 ∈ (-1, 1)^k` on the `I`-summand induces a homotopy equivalence
`U ≃ₕ Conf(I; (-1, 1)^k \ p(J))`.
-/

@[expose] public section

universe u

namespace HigherAlgebra.Topology

/-- The open `k`-cube `(-1, 1)^k`. -/
abbrev OpenCube (k : ℕ) : Type :=
  Fin k → Set.Ioo (-1 : ℝ) 1

/-- The space `Rect((-1, 1)^k × S, (-1, 1)^k)` of rectilinear embeddings parameterized by affine
coordinates `(a_{s, r}, b_{s, r}) ∈ ℝ × ℝ` with `a_{s, r} > 0`, `-1 ≤ b_{s, r} - a_{s, r}`,
`b_{s, r} + a_{s, r} ≤ 1`, and injectivity of `(x, s) ↦ (a_{s, r} x_r + b_{s, r})_r`. -/
abbrev RectilinearEmbedding (k : ℕ) (S : Type u) : Type u :=
  { c : S → Fin k → ℝ × ℝ //
    (∀ s i, 0 < (c s i).1 ∧ -1 ≤ (c s i).2 - (c s i).1 ∧ (c s i).2 + (c s i).1 ≤ 1) ∧
    Function.Injective (fun q : OpenCube k × S ↦
      fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) }

/-- Evaluation of a rectilinear embedding on `OpenCube k × S`. -/
abbrev rectilinearEval {k : ℕ} {S : Type u} (f : RectilinearEmbedding k S)
    (x : OpenCube k) (s : S) : OpenCube k :=
  fun i ↦ ⟨(f.1 s i).1 * (x i).1 + (f.1 s i).2, by
    have h := f.2.1 s i
    have ⟨hx₁, hx₂⟩ := (x i).2
    constructor <;> nlinarith⟩

/-- The origin `0 ∈ (-1, 1)^k`. -/
abbrev openCubeOrigin (k : ℕ) : OpenCube k :=
  fun _ ↦ ⟨0, by norm_num⟩

/-- The subset of `Rect((-1, 1)^k × (I ⊕ J), (-1, 1)^k)` consisting of embeddings whose `j`-th
cube covers `p j` for every `j ∈ J`. -/
abbrev rectilinearCoveringSet {k : ℕ} {I J : Type u} (p : J → OpenCube k) :
    Set (RectilinearEmbedding k (I ⊕ J)) :=
  { f | ∀ j : J, ∃ x : OpenCube k, rectilinearEval f x (Sum.inr j) = p j }

/-- Evaluation of a covering rectilinear embedding at the origin on the `I`-summand. -/
abbrev rectilinearOriginEval {k : ℕ} {I J : Type u} (p : J → OpenCube k)
    (f : rectilinearCoveringSet (I := I) p) :
    ConfigurationSpace I { x : OpenCube k // x ∉ Set.range p } :=
  ⟨fun i ↦ ⟨rectilinearEval f.1 (openCubeOrigin k) (Sum.inl i), by
      rintro ⟨j, hj⟩
      obtain ⟨x, hx⟩ := f.2 j
      have heq : (fun r : Fin k ↦
          (f.1.1 (Sum.inl i) r).1 * ((openCubeOrigin k) r).1 + (f.1.1 (Sum.inl i) r).2) =
          (fun r : Fin k ↦
          (f.1.1 (Sum.inr j) r).1 * (x r).1 + (f.1.1 (Sum.inr j) r).2) := by
        funext r
        exact congrArg (fun y : OpenCube k ↦ (y r).1) (hj.symm.trans hx.symm)
      have hpair := @f.1.2.2 (openCubeOrigin k, Sum.inl i) (x, Sum.inr j) heq
      exact Sum.inl_ne_inr (congrArg Prod.snd hpair)⟩,
    by
      intro i₁ i₂ h
      have heq : (fun r : Fin k ↦
          (f.1.1 (Sum.inl i₁) r).1 * ((openCubeOrigin k) r).1 + (f.1.1 (Sum.inl i₁) r).2) =
          (fun r : Fin k ↦
          (f.1.1 (Sum.inl i₂) r).1 * ((openCubeOrigin k) r).1 + (f.1.1 (Sum.inl i₂) r).2) := by
        funext r
        exact congrArg (fun y : { x : OpenCube k // x ∉ Set.range p } ↦ (y.1 r).1) h
      exact Sum.inl.inj (congrArg Prod.snd
        (@f.1.2.2 (openCubeOrigin k, Sum.inl i₁) (openCubeOrigin k, Sum.inl i₂) heq))⟩

section Helpers

private lemma convex_pos {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - t) * x + t * y := by
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simpa using hx
  · nlinarith

private lemma convex_lt {t x y z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : x < z) (hy : y < z) :
    (1 - t) * x + t * y < z := by
  have := convex_pos ht0 ht1 (sub_pos.2 hx) (sub_pos.2 hy)
  linarith

private lemma lt_convex {t x y z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : z < x) (hy : z < y) :
    z < (1 - t) * x + t * y := by
  have := convex_pos ht0 ht1 (sub_pos.2 hx) (sub_pos.2 hy)
  linarith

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
        funext x
        exact Finset.inf'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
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
        funext x
        exact Finset.sup'_insert ht (fun b ↦ f b x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma exists_rectilinearEval_eq_iff {k : ℕ} {S : Type u}
    (f : RectilinearEmbedding k S) (s : S) (y : OpenCube k) :
    (∃ x : OpenCube k, rectilinearEval f x s = y) ↔
      ∀ r : Fin k, (f.1 s r).2 - (f.1 s r).1 < (y r).1 ∧
        (y r).1 < (f.1 s r).2 + (f.1 s r).1 := by
  constructor
  · rintro ⟨x, rfl⟩ r
    have ha := (f.2.1 s r).1
    have ⟨hx₁, hx₂⟩ := (x r).2
    constructor <;> nlinarith
  · intro h
    refine ⟨fun r ↦ ⟨((y r).1 - (f.1 s r).2) / (f.1 s r).1, ?_⟩, ?_⟩
    · have ha := (f.2.1 s r).1
      have ⟨h₁, h₂⟩ := h r
      exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩
    · funext r
      apply Subtype.ext
      have ha : (f.1 s r).1 ≠ 0 := ne_of_gt (f.2.1 s r).1
      change (f.1 s r).1 * (((y r).1 - (f.1 s r).2) / (f.1 s r).1) + (f.1 s r).2 = (y r).1
      rw [mul_div_cancel₀ _ ha]
      ring

/-- Any family of open boxes whose `s`-th box is contained in the `s`-th box of a rectilinear
embedding `f` is again a rectilinear embedding. -/
private def rectilinearEmbeddingOfSubbox {k : ℕ} {S : Type u}
    (f : RectilinearEmbedding k S) (c : S → Fin k → ℝ × ℝ)
    (hpos : ∀ s r, 0 < (c s r).1)
    (hlo : ∀ s r, (f.1 s r).2 - (f.1 s r).1 ≤ (c s r).2 - (c s r).1)
    (hhi : ∀ s r, (c s r).2 + (c s r).1 ≤ (f.1 s r).2 + (f.1 s r).1) :
    RectilinearEmbedding k S :=
  ⟨c, fun s r ↦ ⟨hpos s r, (f.2.1 s r).2.1.trans (hlo s r), (hhi s r).trans (f.2.1 s r).2.2⟩, by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    let lift (s : S) (x : OpenCube k) : OpenCube k :=
      fun r ↦ ⟨((c s r).1 * (x r).1 + (c s r).2 - (f.1 s r).2) / (f.1 s r).1, by
        have ha := hpos s r
        have hA := (f.2.1 s r).1
        have hlo' := hlo s r
        have hhi' := hhi s r
        have ⟨hx₁, hx₂⟩ := (x r).2
        exact ⟨(lt_div_iff₀ hA).2 (by nlinarith), (div_lt_iff₀ hA).2 (by nlinarith)⟩⟩
    have hlift (s : S) (x : OpenCube k) (r : Fin k) :
        (f.1 s r).1 * (lift s x r).1 + (f.1 s r).2 = (c s r).1 * (x r).1 + (c s r).2 := by
      have hA : (f.1 s r).1 ≠ 0 := ne_of_gt (f.2.1 s r).1
      change (f.1 s r).1 * (((c s r).1 * (x r).1 + (c s r).2 - (f.1 s r).2) / (f.1 s r).1) +
        (f.1 s r).2 = _
      rw [mul_div_cancel₀ _ hA]
      ring
    have heq : (fun r : Fin k ↦ (f.1 s₁ r).1 * (lift s₁ x₁ r).1 + (f.1 s₁ r).2) =
        (fun r : Fin k ↦ (f.1 s₂ r).1 * (lift s₂ x₂ r).1 + (f.1 s₂ r).2) := by
      funext r
      rw [hlift s₁ x₁ r, hlift s₂ x₂ r]
      exact congrFun h r
    have hs : s₁ = s₂ := congrArg Prod.snd (@f.2.2 (lift s₁ x₁, s₁) (lift s₂ x₂, s₂) heq)
    subst hs
    refine Prod.ext (funext fun r ↦ Subtype.ext ?_) rfl
    have hr := congrFun h r
    have ha := hpos s₁ r
    nlinarith⟩

private lemma continuous_rectCoord_fst {k : ℕ} {S : Type u} (s : S) (r : Fin k) :
    Continuous (fun f : RectilinearEmbedding k S ↦ (f.1 s r).1) :=
  continuous_fst.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))

private lemma continuous_rectCoord_snd {k : ℕ} {S : Type u} (s : S) (r : Fin k) :
    Continuous (fun f : RectilinearEmbedding k S ↦ (f.1 s r).2) :=
  continuous_snd.comp ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))

end Helpers

/-- The covering subset `U ⊆ Rect((-1, 1)^k × (I ⊕ J), (-1, 1)^k)` is open whenever `J` is
finite. -/
theorem isOpen_rectilinearCoveringSet {k : ℕ} {I J : Type u} [Finite J] (p : J → OpenCube k) :
    IsOpen (rectilinearCoveringSet (I := I) p) := by
  have hset : rectilinearCoveringSet (I := I) p =
      ⋂ j : J, ⋂ r : Fin k,
        ({ f : RectilinearEmbedding k (I ⊕ J) |
            (f.1 (Sum.inr j) r).2 - (f.1 (Sum.inr j) r).1 < (p j r).1 } ∩
         { f : RectilinearEmbedding k (I ⊕ J) |
            (p j r).1 < (f.1 (Sum.inr j) r).2 + (f.1 (Sum.inr j) r).1 }) := by
    ext f
    simp only [rectilinearCoveringSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    exact forall_congr' fun j ↦ exists_rectilinearEval_eq_iff f (Sum.inr j) (p j)
  rw [hset]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun r ↦ IsOpen.inter ?_ ?_
  · exact isOpen_lt
      ((continuous_rectCoord_snd (Sum.inr j) r).sub (continuous_rectCoord_fst (Sum.inr j) r))
      continuous_const
  · exact isOpen_lt continuous_const
      ((continuous_rectCoord_snd (Sum.inr j) r).add (continuous_rectCoord_fst (Sum.inr j) r))

/-- Evaluation at the origin on the `I`-summand is continuous. -/
theorem continuous_rectilinearOriginEval {k : ℕ} {I J : Type u} (p : J → OpenCube k) :
    Continuous (rectilinearOriginEval (I := I) p) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  refine Continuous.subtype_mk (continuous_pi fun r ↦ ?_) _
  refine Continuous.subtype_mk ?_ _
  exact (((continuous_rectCoord_fst (k := k) (S := I ⊕ J) (Sum.inl i) r).comp
    continuous_subtype_val).mul continuous_const).add
    ((continuous_rectCoord_snd (k := k) (S := I ⊕ J) (Sum.inl i) r).comp continuous_subtype_val)

/-- Higher Algebra, Lemma 5.1.1.3 (homotopy equivalence part): evaluation at the origin on `I` is a
homotopy equivalence `U ≃ₕ Conf(I; (-1, 1)^k \ p(J))`. -/
theorem rectilinearOriginEval_homotopyEquiv {k : ℕ} {I J : Type u} [Finite I] [Finite J]
    (p : J → OpenCube k) (hp : Function.Injective p) :
    ∃ e : ContinuousMap.HomotopyEquiv (rectilinearCoveringSet (I := I) p)
        (ConfigurationSpace I { x : OpenCube k // x ∉ Set.range p }),
      e.toFun = ⟨rectilinearOriginEval (I := I) p, continuous_rectilinearOriginEval p⟩ := by
  let X := rectilinearCoveringSet (I := I) p
  let Y := ConfigurationSpace I { x : OpenCube k // x ∉ Set.range p }
  let ev : C(X, Y) := ⟨rectilinearOriginEval (I := I) p, continuous_rectilinearOriginEval p⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Case `k = 0`: both `X` and `Y` are subsingletons, and `Nonempty X ↔ Nonempty Y`.
    have : Subsingleton X := by
      refine ⟨fun f g ↦ Subtype.ext (Subtype.ext (funext fun s ↦ funext fun r ↦ Fin.elim0 r))⟩
    have : Subsingleton Y := by
      refine ⟨fun f g ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r))⟩
    by_cases hY : Nonempty Y
    · obtain ⟨q⟩ := hY
      have hSubIJ : Subsingleton (I ⊕ J) := by
        refine ⟨fun s₁ s₂ ↦ ?_⟩
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ =>
            exact congrArg Sum.inl (q.2 (Subtype.ext (funext fun r ↦ Fin.elim0 r)))
          | inr j =>
            exfalso
            exact (q.1 i₁).2 ⟨j, funext fun r ↦ Fin.elim0 r⟩
        | inr j₁ =>
          cases s₂ with
          | inl i =>
            exfalso
            exact (q.1 i).2 ⟨j₁, funext fun r ↦ Fin.elim0 r⟩
          | inr j₂ =>
            exact congrArg Sum.inr (hp (funext fun r ↦ Fin.elim0 r))
      let x₀ : X := ⟨⟨fun _ r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r, by
        rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ _
        exact Prod.ext (funext fun r ↦ Fin.elim0 r) (Subsingleton.elim s₁ s₂)⟩,
        fun j ↦ ⟨openCubeOrigin 0, funext fun r ↦ Fin.elim0 r⟩⟩
      let inv : C(Y, X) := ContinuousMap.const Y x₀
      refine ⟨⟨ev, inv, ?_, ?_⟩, rfl⟩
      · have hleft : inv.comp ev = ContinuousMap.id X :=
          ContinuousMap.ext fun x ↦ Subsingleton.elim _ _
        rw [hleft]
      · have hright : ev.comp inv = ContinuousMap.id Y :=
          ContinuousMap.ext fun y ↦ Subsingleton.elim _ _
        rw [hright]
    · have : IsEmpty Y := not_nonempty_iff.1 hY
      have : IsEmpty X := ⟨fun x ↦ IsEmpty.false (ev x)⟩
      let inv : C(Y, X) := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun y ↦ isEmptyElim y⟩
      refine ⟨⟨ev, inv, ?_, ?_⟩, rfl⟩
      · have hleft : inv.comp ev = ContinuousMap.id X :=
          ContinuousMap.ext fun x ↦ isEmptyElim x
        rw [hleft]
      · have hright : ev.comp inv = ContinuousMap.id Y :=
          ContinuousMap.ext fun y ↦ isEmptyElim y
        rw [hright]
  · -- Case `0 < k`: construct a section `sec : C(Y, X)` and a two-stage linear homotopy
    -- from `id_X` to `sec ∘ ev`.
    classical
    have : Fintype I := Fintype.ofFinite I
    have : Fintype J := Fintype.ofFinite J
    have hFin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    -- Combined configuration `pts q : I ⊕ J → OpenCube k` and its coordinates.
    let pts (q : Y) : I ⊕ J → OpenCube k := Sum.elim (fun i ↦ (q.1 i).1) p
    have hpts_inj (q : Y) : Function.Injective (pts q) := by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (q.2 (Subtype.ext h))
      · exact ((q.1 i₁).2 ⟨j₂, h.symm⟩).elim
      · exact ((q.1 i₂).2 ⟨j₁, h⟩).elim
      · exact congrArg Sum.inr (hp h)
    let ptCoord (q : Y) (s : I ⊕ J) (r : Fin k) : ℝ := (pts q s r).1
    have hptCoord_cont (s : I ⊕ J) (r : Fin k) : Continuous (fun q : Y ↦ ptCoord q s r) := by
      cases s with
      | inl i =>
        exact continuous_subtype_val.comp ((continuous_apply r).comp
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)))
      | inr j =>
        change Continuous (fun _ : Y ↦ (p j r).1)
        exact continuous_const
    have hptCoord_mem (q : Y) (s : I ⊕ J) (r : Fin k) :
        -1 < ptCoord q s r ∧ ptCoord q s r < 1 :=
      (pts q s r).2
    -- L^∞ distance between distinct points of `pts q`.
    let distInf (q : Y) (s₁ s₂ : I ⊕ J) : ℝ :=
      Finset.univ.sup' hFin (fun r : Fin k ↦ |ptCoord q s₁ r - ptCoord q s₂ r|)
    have hdistInf_cont (s₁ s₂ : I ⊕ J) : Continuous (fun q : Y ↦ distInf q s₁ s₂) :=
      continuous_finset_sup' Finset.univ hFin
        (fun r q ↦ |ptCoord q s₁ r - ptCoord q s₂ r|)
        (fun r _ ↦ ((hptCoord_cont s₁ r).sub (hptCoord_cont s₂ r)).abs)
    have hdistInf_pos (q : Y) {s₁ s₂ : I ⊕ J} (hne : s₁ ≠ s₂) : 0 < distInf q s₁ s₂ := by
      have hne' : pts q s₁ ≠ pts q s₂ := fun h ↦ hne (hpts_inj q h)
      have hex : ∃ r : Fin k, ptCoord q s₁ r ≠ ptCoord q s₂ r := by
        by_contra h
        push Not at h
        exact hne' (funext fun r ↦ Subtype.ext (h r))
      obtain ⟨r, hr⟩ := hex
      exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hr))
        (Finset.le_sup' (fun r : Fin k ↦ |ptCoord q s₁ r - ptCoord q s₂ r|) (Finset.mem_univ r))
    -- Continuous positive half-width `δ : Y → ℝ`.
    let T₁ : Finset (Option ((I ⊕ J) × Fin k)) := Finset.univ
    have hT₁ : T₁.Nonempty := ⟨none, Finset.mem_univ none⟩
    let δ₁ (q : Y) : ℝ :=
      T₁.inf' hT₁ (Option.elim' (1 : ℝ) (fun sr ↦ 1 - |ptCoord q sr.1 sr.2|))
    let T₂ : Finset (Option ((I ⊕ J) × (I ⊕ J))) :=
      insert none ((Finset.univ : Finset (I ⊕ J)).offDiag.image Option.some)
    have hT₂ : T₂.Nonempty := Finset.insert_nonempty _ _
    let δ₂ (q : Y) : ℝ :=
      T₂.inf' hT₂ (Option.elim' (1 : ℝ) (fun ss ↦ distInf q ss.1 ss.2 / 2))
    let δ (q : Y) : ℝ := min (δ₁ q) (δ₂ q)
    have hδ_cont : Continuous δ := by
      refine Continuous.min ?_ ?_
      · refine continuous_finset_inf' T₁ hT₁ _ ?_
        rintro (_ | ⟨s, r⟩) _
        · exact continuous_const
        · exact continuous_const.sub (hptCoord_cont s r).abs
      · refine continuous_finset_inf' T₂ hT₂ _ ?_
        rintro (_ | ⟨s₁, s₂⟩) _
        · exact continuous_const
        · exact (hdistInf_cont s₁ s₂).div_const 2
    have hδ_pos (q : Y) : 0 < δ q := by
      refine lt_min ?_ ?_
      · refine (Finset.lt_inf'_iff hT₁).2 ?_
        rintro (_ | ⟨s, r⟩) _
        · norm_num
        · have ⟨h₁, h₂⟩ := hptCoord_mem q s r
          have habs : |ptCoord q s r| < 1 := abs_lt.2 ⟨h₁, h₂⟩
          change 0 < 1 - |ptCoord q s r|
          linarith
      · refine (Finset.lt_inf'_iff hT₂).2 ?_
        rintro (_ | ⟨s₁, s₂⟩) hmem
        · norm_num
        · simp only [T₂, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
            Option.some.injEq, false_or] at hmem
          obtain ⟨⟨t₁, t₂⟩, ht, hEq⟩ := hmem
          have hne : s₁ ≠ s₂ := by
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact (Finset.mem_offDiag.1 ht).2.2
          exact half_pos (hdistInf_pos q hne)
    have hδ_bdry (q : Y) (s : I ⊕ J) (r : Fin k) :
        -1 ≤ ptCoord q s r - δ q ∧ ptCoord q s r + δ q ≤ 1 := by
      have hle : δ q ≤ 1 - |ptCoord q s r| :=
        (min_le_left _ _).trans (Finset.inf'_le
          (Option.elim' (1 : ℝ) (fun sr : (I ⊕ J) × Fin k ↦ 1 - |ptCoord q sr.1 sr.2|))
          (Finset.mem_univ (some (s, r))))
      have h1 : -ptCoord q s r ≤ |ptCoord q s r| := neg_le_abs _
      have h2 : ptCoord q s r ≤ |ptCoord q s r| := le_abs_self _
      constructor <;> linarith
    have hδ_sep (q : Y) {s₁ s₂ : I ⊕ J} (hne : s₁ ≠ s₂) :
        ∃ r : Fin k, 2 * δ q ≤ |ptCoord q s₁ r - ptCoord q s₂ r| := by
      have hmem : some (s₁, s₂) ∈ T₂ :=
        Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨(s₁, s₂),
            Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩)
      have hle : δ q ≤ distInf q s₁ s₂ / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le
          (Option.elim' (1 : ℝ) (fun ss : (I ⊕ J) × (I ⊕ J) ↦ distInf q ss.1 ss.2 / 2)) hmem)
      obtain ⟨r, _, hr⟩ :=
        Finset.exists_mem_eq_sup' hFin (fun r : Fin k ↦ |ptCoord q s₁ r - ptCoord q s₂ r|)
      exact ⟨r, by linarith⟩
    -- Section `sec : C(Y, X)` placing cubes of half-width `δ q` centered at `pts q`.
    let secEmb (q : Y) : RectilinearEmbedding k (I ⊕ J) :=
      ⟨fun s r ↦ (δ q, ptCoord q s r),
        fun s r ↦ ⟨hδ_pos q, (hδ_bdry q s r).1, (hδ_bdry q s r).2⟩, by
          rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
          have hs : s₁ = s₂ := by
            by_contra hne
            obtain ⟨r, hr⟩ := hδ_sep q hne
            have hEq : δ q * (x₁ r).1 + ptCoord q s₁ r = δ q * (x₂ r).1 + ptCoord q s₂ r :=
              congrFun h r
            have ⟨hx₁l, hx₁r⟩ := (x₁ r).2
            have ⟨hx₂l, hx₂r⟩ := (x₂ r).2
            have hδ' := hδ_pos q
            have hdiff : |ptCoord q s₁ r - ptCoord q s₂ r| < 2 * δ q := by
              rw [abs_lt]
              constructor <;> nlinarith
            linarith
          subst hs
          refine Prod.ext (funext fun r ↦ Subtype.ext ?_) rfl
          have hEq : δ q * (x₁ r).1 + ptCoord q s₁ r = δ q * (x₂ r).1 + ptCoord q s₁ r :=
            congrFun h r
          have hδ' := hδ_pos q
          nlinarith⟩
    let secFun (q : Y) : X :=
      ⟨secEmb q, fun j ↦ ⟨openCubeOrigin k, funext fun r ↦ Subtype.ext (by
        change δ q * 0 + (p j r).1 = (p j r).1
        ring)⟩⟩
    let sec : C(Y, X) :=
      ⟨secFun, Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s ↦
        continuous_pi fun r ↦ hδ_cont.prodMk (hptCoord_cont s r)) _) _⟩
    have hright : ev.comp sec = ContinuousMap.id Y := by
      ext q i r
      change δ q * 0 + ((q.1 i).1 r).1 = ((q.1 i).1 r).1
      ring
    -- Helper coordinates for `f : X`.
    let a (f : X) (s : I ⊕ J) (r : Fin k) : ℝ := (f.1.1 s r).1
    let b (f : X) (s : I ⊕ J) (r : Fin k) : ℝ := (f.1.1 s r).2
    let c (f : X) (s : I ⊕ J) (r : Fin k) : ℝ := ptCoord (ev f) s r
    have ha_cont (s : I ⊕ J) (r : Fin k) : Continuous (fun f : X ↦ a f s r) :=
      (continuous_rectCoord_fst s r).comp continuous_subtype_val
    have hb_cont (s : I ⊕ J) (r : Fin k) : Continuous (fun f : X ↦ b f s r) :=
      (continuous_rectCoord_snd s r).comp continuous_subtype_val
    have hc_cont (s : I ⊕ J) (r : Fin k) : Continuous (fun f : X ↦ c f s r) :=
      (hptCoord_cont s r).comp ev.continuous
    have hc_in_box (f : X) (s : I ⊕ J) (r : Fin k) :
        b f s r - a f s r < c f s r ∧ c f s r < b f s r + a f s r := by
      cases s with
      | inl i =>
        have ha' : 0 < a f (Sum.inl i) r := (f.1.2.1 (Sum.inl i) r).1
        have hcb : c f (Sum.inl i) r = b f (Sum.inl i) r := by
          change a f (Sum.inl i) r * 0 + b f (Sum.inl i) r = b f (Sum.inl i) r
          ring
        rw [hcb]
        constructor <;> linarith
      | inr j =>
        exact (exists_rectilinearEval_eq_iff f.1 (Sum.inr j) (p j)).1 (f.2 j) r
    -- Continuous positive shrunk half-width `ρ : X → ℝ` fitting inside every box of `f`
    -- centered at `c f` and bounded by `δ (ev f)`.
    let ρ (f : X) : ℝ :=
      T₁.inf' hT₁ (Option.elim' (δ (ev f)) (fun sr ↦ a f sr.1 sr.2 - |c f sr.1 sr.2 - b f sr.1 sr.2|))
    have hρ_cont : Continuous ρ := by
      refine continuous_finset_inf' T₁ hT₁ _ ?_
      rintro (_ | ⟨s, r⟩) _
      · exact hδ_cont.comp ev.continuous
      · exact (ha_cont s r).sub ((hc_cont s r).sub (hb_cont s r)).abs
    have hρ_pos (f : X) : 0 < ρ f := by
      refine (Finset.lt_inf'_iff hT₁).2 ?_
      rintro (_ | ⟨s, r⟩) _
      · exact hδ_pos (ev f)
      · have ⟨h₁, h₂⟩ := hc_in_box f s r
        have habs : |c f s r - b f s r| < a f s r := abs_lt.2 ⟨by linarith, by linarith⟩
        change 0 < a f s r - |c f s r - b f s r|
        linarith
    have hρ_le_δ (f : X) : ρ f ≤ δ (ev f) :=
      Finset.inf'_le
        (Option.elim' (δ (ev f)) (fun sr : (I ⊕ J) × Fin k ↦
          a f sr.1 sr.2 - |c f sr.1 sr.2 - b f sr.1 sr.2|))
        (Finset.mem_univ none)
    have hρ_subbox (f : X) (s : I ⊕ J) (r : Fin k) :
        b f s r - a f s r ≤ c f s r - ρ f ∧ c f s r + ρ f ≤ b f s r + a f s r := by
      have hle : ρ f ≤ a f s r - |c f s r - b f s r| :=
        Finset.inf'_le
          (Option.elim' (δ (ev f)) (fun sr : (I ⊕ J) × Fin k ↦
            a f sr.1 sr.2 - |c f sr.1 sr.2 - b f sr.1 sr.2|))
          (Finset.mem_univ (some (s, r)))
      have h1 : -(c f s r - b f s r) ≤ |c f s r - b f s r| := neg_le_abs _
      have h2 : c f s r - b f s r ≤ |c f s r - b f s r| := le_abs_self _
      constructor <;> linarith
    -- Intermediate map `midMap : C(X, X)` placing cubes of half-width `ρ f` centered at `c f`.
    let midEmb (f : X) : RectilinearEmbedding k (I ⊕ J) :=
      rectilinearEmbeddingOfSubbox (secEmb (ev f)) (fun s r ↦ (ρ f, c f s r))
        (fun _ _ ↦ hρ_pos f)
        (fun s r ↦ by change c f s r - δ (ev f) ≤ c f s r - ρ f; linarith [hρ_le_δ f])
        (fun s r ↦ by change c f s r + ρ f ≤ c f s r + δ (ev f); linarith [hρ_le_δ f])
    let midMap : C(X, X) :=
      ⟨fun f ↦ ⟨midEmb f, fun j ↦ ⟨openCubeOrigin k, funext fun r ↦ Subtype.ext (by
          change ρ f * 0 + (p j r).1 = (p j r).1
          ring)⟩⟩,
        Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s ↦
          continuous_pi fun r ↦ hρ_cont.prodMk (hc_cont s r)) _) _⟩
    -- Stage 1 homotopy: linearly shrink `f` inside itself to `midMap f`.
    let H₁Emb (p' : unitInterval × X) : RectilinearEmbedding k (I ⊕ J) :=
      rectilinearEmbeddingOfSubbox p'.2.1
        (fun s r ↦ ((1 - (p'.1 : ℝ)) * a p'.2 s r + (p'.1 : ℝ) * ρ p'.2,
                    (1 - (p'.1 : ℝ)) * b p'.2 s r + (p'.1 : ℝ) * c p'.2 s r))
        (fun s r ↦ convex_pos p'.1.2.1 p'.1.2.2 (p'.2.1.2.1 s r).1 (hρ_pos p'.2))
        (fun s r ↦ by
          have ht0 : 0 ≤ (p'.1 : ℝ) := p'.1.2.1
          have hlo := (hρ_subbox p'.2 s r).1
          change b p'.2 s r - a p'.2 s r ≤
            ((1 - (p'.1 : ℝ)) * b p'.2 s r + (p'.1 : ℝ) * c p'.2 s r) -
            ((1 - (p'.1 : ℝ)) * a p'.2 s r + (p'.1 : ℝ) * ρ p'.2)
          nlinarith)
        (fun s r ↦ by
          have ht0 : 0 ≤ (p'.1 : ℝ) := p'.1.2.1
          have hhi := (hρ_subbox p'.2 s r).2
          change ((1 - (p'.1 : ℝ)) * b p'.2 s r + (p'.1 : ℝ) * c p'.2 s r) +
            ((1 - (p'.1 : ℝ)) * a p'.2 s r + (p'.1 : ℝ) * ρ p'.2) ≤
            b p'.2 s r + a p'.2 s r
          nlinarith)
    let H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) midMap :=
      { toFun := fun p' ↦ ⟨H₁Emb p', fun j ↦ (exists_rectilinearEval_eq_iff _ (Sum.inr j) (p j)).2
          fun r ↦ by
            have ht0 : 0 ≤ (p'.1 : ℝ) := p'.1.2.1
            have ht1 : (p'.1 : ℝ) ≤ 1 := p'.1.2.2
            have ⟨h₁, h₂⟩ := hc_in_box p'.2 (Sum.inr j) r
            have hρ' := hρ_pos p'.2
            change ((1 - (p'.1 : ℝ)) * b p'.2 (Sum.inr j) r + (p'.1 : ℝ) * c p'.2 (Sum.inr j) r) -
                ((1 - (p'.1 : ℝ)) * a p'.2 (Sum.inr j) r + (p'.1 : ℝ) * ρ p'.2) <
                c p'.2 (Sum.inr j) r ∧
              c p'.2 (Sum.inr j) r <
                ((1 - (p'.1 : ℝ)) * b p'.2 (Sum.inr j) r + (p'.1 : ℝ) * c p'.2 (Sum.inr j) r) +
                ((1 - (p'.1 : ℝ)) * a p'.2 (Sum.inr j) r + (p'.1 : ℝ) * ρ p'.2)
            constructor
            · have h := convex_lt ht0 ht1 h₁ (show c p'.2 (Sum.inr j) r - ρ p'.2 <
                c p'.2 (Sum.inr j) r by linarith)
              linarith
            · have h := lt_convex ht0 ht1 h₂ (show c p'.2 (Sum.inr j) r <
                c p'.2 (Sum.inr j) r + ρ p'.2 by linarith)
              linarith⟩
        continuous_toFun := by
          have ht : Continuous (fun p' : unitInterval × X ↦ (p'.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s ↦
            continuous_pi fun r ↦ Continuous.prodMk ?_ ?_) _) _
          · exact ((continuous_const.sub ht).mul ((ha_cont s r).comp continuous_snd)).add
              (ht.mul (hρ_cont.comp continuous_snd))
          · exact ((continuous_const.sub ht).mul ((hb_cont s r).comp continuous_snd)).add
              (ht.mul ((hc_cont s r).comp continuous_snd))
        map_zero_left := fun f ↦ Subtype.ext (Subtype.ext (funext fun s ↦ funext fun r ↦
          Prod.ext (by change (1 - 0) * a f s r + 0 * ρ f = a f s r; ring)
                   (by change (1 - 0) * b f s r + 0 * c f s r = b f s r; ring)))
        map_one_left := fun f ↦ Subtype.ext (Subtype.ext (funext fun s ↦ funext fun r ↦
          Prod.ext (by change (1 - 1) * a f s r + 1 * ρ f = ρ f; ring)
                   (by change (1 - 1) * b f s r + 1 * c f s r = c f s r; ring))) }
    -- Stage 2 homotopy: linearly expand half-widths from `ρ f` to `δ (ev f)` inside `sec (ev f)`.
    let H₂Emb (p' : unitInterval × X) : RectilinearEmbedding k (I ⊕ J) :=
      rectilinearEmbeddingOfSubbox (secEmb (ev p'.2))
        (fun s r ↦ ((1 - (p'.1 : ℝ)) * ρ p'.2 + (p'.1 : ℝ) * δ (ev p'.2), c p'.2 s r))
        (fun _ _ ↦ convex_pos p'.1.2.1 p'.1.2.2 (hρ_pos p'.2) (hδ_pos (ev p'.2)))
        (fun s r ↦ by
          have ht1 : (p'.1 : ℝ) ≤ 1 := p'.1.2.2
          have hle := hρ_le_δ p'.2
          change c p'.2 s r - δ (ev p'.2) ≤
            c p'.2 s r - ((1 - (p'.1 : ℝ)) * ρ p'.2 + (p'.1 : ℝ) * δ (ev p'.2))
          nlinarith)
        (fun s r ↦ by
          have ht1 : (p'.1 : ℝ) ≤ 1 := p'.1.2.2
          have hle := hρ_le_δ p'.2
          change c p'.2 s r + ((1 - (p'.1 : ℝ)) * ρ p'.2 + (p'.1 : ℝ) * δ (ev p'.2)) ≤
            c p'.2 s r + δ (ev p'.2)
          nlinarith)
    let H₂ : ContinuousMap.Homotopy midMap (sec.comp ev) :=
      { toFun := fun p' ↦ ⟨H₂Emb p', fun j ↦ ⟨openCubeOrigin k, funext fun r ↦ Subtype.ext (by
          change ((1 - (p'.1 : ℝ)) * ρ p'.2 + (p'.1 : ℝ) * δ (ev p'.2)) * 0 + (p j r).1 = (p j r).1
          ring)⟩⟩
        continuous_toFun := by
          have ht : Continuous (fun p' : unitInterval × X ↦ (p'.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s ↦
            continuous_pi fun r ↦ Continuous.prodMk ?_ ?_) _) _
          · exact ((continuous_const.sub ht).mul (hρ_cont.comp continuous_snd)).add
              (ht.mul ((hδ_cont.comp ev.continuous).comp continuous_snd))
          · exact (hc_cont s r).comp continuous_snd
        map_zero_left := fun f ↦ Subtype.ext (Subtype.ext (funext fun s ↦ funext fun r ↦
          Prod.ext (by change (1 - 0) * ρ f + 0 * δ (ev f) = ρ f; ring) rfl))
        map_one_left := fun f ↦ Subtype.ext (Subtype.ext (funext fun s ↦ funext fun r ↦
          Prod.ext (by change (1 - 1) * ρ f + 1 * δ (ev f) = δ (ev f); ring) rfl)) }
    refine ⟨⟨ev, sec, ⟨(H₁.trans H₂).symm⟩, ?_⟩, rfl⟩
    rw [hright]

/-- Higher Algebra, Lemma 5.1.1.3: openness of the covering rectilinear embedding space and the
homotopy equivalence onto the punctured configuration space via evaluation at the origin. -/
theorem rectilinearEvaluation_homotopyEquiv :
    ∀ (k : ℕ) (I J : Type u) [Finite I] [Finite J] (p : J → OpenCube k),
      Function.Injective p →
      IsOpen (rectilinearCoveringSet (I := I) p) ∧
      ∃ (ev : C(rectilinearCoveringSet (I := I) p,
          ConfigurationSpace I { x : OpenCube k // x ∉ Set.range p })),
        (⇑ev = rectilinearOriginEval (I := I) p) ∧
        ∃ e : ContinuousMap.HomotopyEquiv (rectilinearCoveringSet (I := I) p)
            (ConfigurationSpace I { x : OpenCube k // x ∉ Set.range p }),
          e.toFun = ev := by
  intro k I J _ _ p hp
  refine ⟨isOpen_rectilinearCoveringSet p,
    ⟨rectilinearOriginEval (I := I) p, continuous_rectilinearOriginEval p⟩, rfl,
    rectilinearOriginEval_homotopyEquiv p hp⟩

end HigherAlgebra.Topology
