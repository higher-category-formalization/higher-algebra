module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

universe u

namespace HASpec

/-- Higher Algebra, Lemma 5.1.1.3. Let `k ≥ 0`, let `I` and `J` be finite sets, and let
`p : J → □^k` be an injective map into the open `k`-cube `□^k = (-1, 1)^k`. Let
`U ⊆ Rect(□^k × (I ⨿ J), □^k)` be the subset of rectilinear embeddings `f : □^k × (I ⨿ J) → □^k`
such that `p(j) ∈ f(□^k × {j})` for every `j ∈ J`. Then `U` is open in
`Rect(□^k × (I ⨿ J), □^k)`, and evaluation at the origin `0 ∈ □^k` determines a homotopy
equivalence `U → Conf(I; □^k \ p(J))`.

A rectilinear embedding `□^k × S → □^k` (Definition 5.1.0.1) is encoded by its affine parameters
`(a_{s,i}, b_{s,i}) ∈ ℝ × ℝ` with `a_{s,i} > 0` and `-1 ≤ b_{s,i} - a_{s,i}`,
`b_{s,i} + a_{s,i} ≤ 1` (ensuring each component maps `□^k` into `□^k`) such that the resulting
map `(x, s) ↦ (a_{s,i} x_i + b_{s,i})_i` on `□^k × S` is injective (equivalently, an open
embedding). `Rect(□^k × S, □^k)` carries the subspace topology from `(ℝ × ℝ)^(S × Fin k) ≅ (ℝ^{2k})^S`.
Evaluating at the origin `0 ∈ □^k` sends `f` to `i ↦ (b_{inl i, r})_r ∈ □^k \ p(J)`. -/
def rectilinearEvaluationHomotopyEquiv : Prop :=
  let Cube (k : ℕ) : Type := Fin k → Set.Ioo (-1 : ℝ) 1
  let Rect (k : ℕ) (S : Type u) : Type u :=
    { c : S → Fin k → ℝ × ℝ //
      (∀ s i, 0 < (c s i).1 ∧ -1 ≤ (c s i).2 - (c s i).1 ∧ (c s i).2 + (c s i).1 ≤ 1) ∧
      Function.Injective (fun q : Cube k × S ↦
        fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) }
  let rectEval {k : ℕ} {S : Type u} (f : Rect k S) (x : Cube k) (s : S) : Cube k :=
    fun i ↦ ⟨(f.1 s i).1 * (x i).1 + (f.1 s i).2, by
      have h := f.2.1 s i
      have ⟨hx₁, hx₂⟩ := (x i).2
      constructor <;> nlinarith⟩
  let origin (k : ℕ) : Cube k := fun _ ↦ ⟨0, by norm_num⟩
  let Conf (I : Type u) (M : Type) [TopologicalSpace M] : Type u :=
    { f : I → M // Function.Injective f }
  ∀ (k : ℕ) (I J : Type u) [Finite I] [Finite J] (p : J → Cube k),
    Function.Injective p →
    let USet : Set (Rect k (I ⊕ J)) :=
      { f | ∀ j : J, ∃ x : Cube k, rectEval f x (Sum.inr j) = p j }
    let evalFun (f : USet) : Conf I { x : Cube k // x ∉ Set.range p } :=
      ⟨fun i ↦ ⟨rectEval f.1 (origin k) (Sum.inl i), by
          rintro ⟨j, hj⟩
          obtain ⟨x, hx⟩ := f.2 j
          have heq : (fun r : Fin k ↦
              (f.1.1 (Sum.inl i) r).1 * ((origin k) r).1 + (f.1.1 (Sum.inl i) r).2) =
              (fun r : Fin k ↦
              (f.1.1 (Sum.inr j) r).1 * (x r).1 + (f.1.1 (Sum.inr j) r).2) := by
            funext r
            exact congrArg (fun y : Cube k ↦ (y r).1) (hj.symm.trans hx.symm)
          have hpair := @f.1.2.2 (origin k, Sum.inl i) (x, Sum.inr j) heq
          exact Sum.inl_ne_inr (congrArg Prod.snd hpair)⟩,
        by
          intro i₁ i₂ h
          have heq : (fun r : Fin k ↦
              (f.1.1 (Sum.inl i₁) r).1 * ((origin k) r).1 + (f.1.1 (Sum.inl i₁) r).2) =
              (fun r : Fin k ↦
              (f.1.1 (Sum.inl i₂) r).1 * ((origin k) r).1 + (f.1.1 (Sum.inl i₂) r).2) := by
            funext r
            exact congrArg (fun y : { x : Cube k // x ∉ Set.range p } ↦ (y.1 r).1) h
          exact Sum.inl.inj (congrArg Prod.snd
            (@f.1.2.2 (origin k, Sum.inl i₁) (origin k, Sum.inl i₂) heq))⟩
    IsOpen USet ∧
    ∃ (ev : C(USet, Conf I { x : Cube k // x ∉ Set.range p })),
      (⇑ev = evalFun) ∧
      ∃ e : ContinuousMap.HomotopyEquiv USet (Conf I { x : Cube k // x ∉ Set.range p }),
        e.toFun = ev

end HASpec
