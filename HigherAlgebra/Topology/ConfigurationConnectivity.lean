module

import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import Mathlib.Topology.MetricSpace.Thickening
public import HigherAlgebra.Topology.RectilinearEmbeddings
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Connectivity of configurations in an open cube

For HA 5.1.1.4 we contract smooth families by coning to a point outside the
union of the lines from the family through the forbidden linear subspaces.
-/

open Set Module MeasureTheory
open scoped Topology

universe u v

namespace HigherAlgebra.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type v} [Finite ι] {k : ℕ} {V : Set E} (L : ι → Submodule ℝ E)

private def regularPart (V : Set E) : Set E := {x | x ∈ V ∧ ∀ i, x ∉ L i}

/-- A common cone vertex for finitely many differentiable families. -/
private theorem coneVertex (hV : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (hL : ∀ i, finrank ℝ (L i) + k ≤ finrank ℝ E)
    {m : ℕ} (hm : m + 1 < k) (g : Bool → (Fin m → ℝ) → E)
    (hg : ∀ b, Differentiable ℝ (g b)) :
    ∃ p ∈ V, ∀ b t, g b t ∈ regularPart L V → ∀ s : unitInterval,
      (1 - (s : ℝ)) • g b t + (s : ℝ) • p ∈ regularPart L V := by
  let A (i : ι) (b : Bool) (q : (Fin m → ℝ) × ℝ × L i) :=
    g b q.1 + q.2.1 • ((L i).subtypeL q.2.2 - g b q.1)
  have hd : Dense (⋃ i, ⋃ b, range (A i b))ᶜ := by
    cases isEmpty_or_nonempty ι with
    | inl h => simp
    | inr h =>
      have hi := hL h.some
      apply dense_compl_of_dimH_lt_finrank
      simp only [dimH_iUnion]
      refine iSup_lt_iff.mpr ⟨↑(finrank ℝ E - 1), Nat.cast_lt.mpr (by omega), fun i ↦
        iSup_le fun b ↦ ?_⟩
      have ha : Differentiable ℝ (A i b) := by
        unfold A
        fun_prop
      refine ha.dimH_range_le.trans (Nat.cast_le.mpr ?_)
      simp only [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self]
      have := hL i
      omega
  obtain ⟨p, hp, hp'⟩ := hd.inter_open_nonempty V hV hn
  refine ⟨p, hp, fun b t ht s ↦ ⟨hc ht.1 hp (sub_nonneg.mpr s.2.2) s.2.1
    (sub_add_cancel _ _), fun i hi ↦ ?_⟩⟩
  by_cases hs : (s : ℝ) = 0
  · exact ht.2 i (by simpa [hs] using hi)
  apply hp'
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, ⟨(t, (s : ℝ)⁻¹, ⟨_, hi⟩), ?_⟩⟩⟩
  change g b t + (s : ℝ)⁻¹ • ((1 - (s : ℝ)) • g b t + (s : ℝ) • p - g b t) = p
  rw [show (1 - (s : ℝ)) • g b t + (s : ℝ) • p - g b t =
    (s : ℝ) • (p - g b t) by module, inv_smul_smul₀ hs, add_sub_cancel]

open Metric
open scoped unitInterval

private theorem regularJoined (hV : IsOpen V) (hc : Convex ℝ V)
    (hL : ∀ i, finrank ℝ (L i) + k ≤ finrank ℝ E) (hk : 1 < k)
    (x y : regularPart L V) : Joined x y := by
  let z (b : Bool) := if b then x else y
  obtain ⟨p, _, hp⟩ := coneVertex L hV hc ⟨_, x.property.1⟩ hL (m := 0) hk
    (fun b _ ↦ (z b).val) (fun _ ↦ differentiable_const _)
  have line (b : Bool) (s : I) := hp b 0 (z b).property s
  have h : p ∈ regularPart L V := by simpa using line true 1
  have path (b : Bool) : Joined (z b) (⟨p, h⟩ : regularPart L V) := by
    exact ⟨{ toFun := fun s ↦ ⟨_, line b s⟩
             continuous_toFun := by fun_prop
             source' := Subtype.ext (by simp)
             target' := Subtype.ext (by simp) }⟩
  exact (path true).trans (path false).symm

private abbrev Box (m : ℕ) := Fin m → I

private def coords {m : ℕ} (t : Box m) (i : Fin m) : ℝ := t i

omit [FiniteDimensional ℝ E] in
/-- Cut the displacement off near zero before smoothing. Support control
then makes the approximation constant wherever the second cutoff is below one. -/
private theorem smoothFamily {m : ℕ} (f : Box m → E) (hf : Continuous f)
    (x : E) {δ : ℝ} (hd : 0 < δ) :
    ∃ (g : (Fin m → ℝ) → E) (β : Box m → I), Differentiable ℝ g ∧ Continuous β ∧
      (∀ t, dist (g (coords t)) (f t) < δ) ∧ (∀ t, f t = x → β t = 0) ∧
      ∀ t, β t = 1 ∨ g (coords t) = x := by
  obtain ⟨a, ha, ha', haI⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closedBall (x := x) (ε := δ / 4))
    (isOpen_ball (x := x) (ε := δ / 2)).isClosed_compl
    (disjoint_compl_right.mono_left (closedBall_subset_ball (by linarith)))
  obtain ⟨b, hb, hb', hbI⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isOpen_ball (x := x) (ε := δ / 4)).isClosed_compl
    (disjoint_compl_right.mono_left (singleton_subset_iff.mpr (mem_ball_self (by positivity))))
  let clamp (r : Fin m → ℝ) : Box m := fun i ↦ projIcc 0 1 zero_le_one (r i)
  have hcl : Continuous clamp := continuous_pi fun i ↦ continuous_projIcc.comp (continuous_apply i)
  have hct (t : Box m) : clamp (coords t) = t := funext fun i ↦ projIcc_of_mem _ (t i).property
  let d (y : E) := a y • (y - x)
  have hdc : Continuous (fun r ↦ d (f (clamp r))) := by unfold d; fun_prop
  obtain ⟨q, hq, hdist, hsup⟩ := hdc.exists_contDiff_approx 1
    (ε := fun _ ↦ δ / 2) continuous_const (fun _ ↦ by positivity)
  refine ⟨fun r ↦ q r + x, fun t ↦ ⟨b (f t), hbI _⟩,
    (hq.differentiable (by simp)).add (differentiable_const _),
    ((map_continuous b).comp hf).subtype_mk _, fun t ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have h₁ := hdist (coords t)
    rw [hct] at h₁
    have h₂ : dist (d (f t) + x) (f t) < δ / 2 := by
      by_cases ht : f t ∈ ball x (δ / 2)
      · have he : d (f t) + x = (1 - a (f t)) • x + a (f t) • f t := by unfold d; module
        rw [he]
        exact convex_ball (f t) (δ / 2) (mem_ball'.mpr ht) (mem_ball_self (by positivity))
          (sub_nonneg.mpr (haI _).2) (haI _).1 (sub_add_cancel _ _)
      · have he : a (f t) = 1 := ha' ht
        simp [d, he, hd]
    exact (dist_triangle _ (d (f t) + x) _).trans_lt (by rw [dist_add_right]; linarith)
  · exact Subtype.ext (hb (show f t ∈ ({x} : Set E) from ht))
  · by_cases ht : f t ∈ ball x (δ / 4)
    · right
      have he : a (f t) = 0 := ha (ball_subset_closedBall ht)
      have hz : q (coords t) = 0 := by
        by_contra hn
        have hh := hsup (show coords t ∈ Function.support q from hn)
        exact hh (by simp [hct, d, he])
      simp [hz]
    · exact Or.inl (Subtype.ext (hb' ht))

omit [FiniteDimensional ℝ E] in
private theorem straight {U : Set E} {m : ℕ} {x : U} (f g : GenLoop (Fin m) U x)
    (h : ∀ t (s : I), (1 - (s : ℝ)) • (f t).val + (s : ℝ) • (g t).val ∈ U) :
    GenLoop.Homotopic f g := by
  refine ⟨{ toFun := fun z ↦ ⟨_, h z.2 z.1⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun t ↦ Subtype.ext (by simp)
            map_one_left := fun t ↦ Subtype.ext (by simp)
            prop' := fun s t ht ↦ Subtype.ext ?_ }⟩
  change (1 - (s : ℝ)) • (f t).val + (s : ℝ) • (g t).val = (f t).val
  rw [GenLoop.boundary f t ht, GenLoop.boundary g t ht, ← add_smul, sub_add_cancel, one_smul]

private theorem regularNull (hV : IsOpen V) (hc : Convex ℝ V)
    (hL : ∀ i, finrank ℝ (L i) + k ≤ finrank ℝ E)
    {m : ℕ} (hm : m + 1 < k) {x : regularPart L V}
    (f : GenLoop (Fin m) (regularPart L V) x) : GenLoop.Homotopic f GenLoop.const := by
  have ho : IsOpen (regularPart L V) := by
    have he : regularPart L V = V ∩ ⋂ i, (L i : Set E)ᶜ := by ext; simp [regularPart]
    rw [he]
    exact hV.inter (isOpen_iInter_of_finite fun i ↦ (L i).isClosed_of_finiteDimensional.isOpen_compl)
  have hf : Continuous (fun t ↦ (f t).val) := continuous_subtype_val.comp f.1.continuous
  obtain ⟨δ, hd, hδ⟩ := (isCompact_range hf).exists_thickening_subset_open ho
    (range_subset_iff.mpr fun t ↦ (f t).property)
  obtain ⟨g, β, hg, hb, hgf, hb0, hb1⟩ := smoothFamily _ hf x.val hd
  have hball (t : Box m) : ball (f t).val δ ⊆ regularPart L V :=
    fun _ hy ↦ hδ (mem_thickening_iff.mpr ⟨_, mem_range_self t, hy⟩)
  have hzero (t) (ht : t ∈ Cube.boundary (Fin m)) : β t = 0 :=
    hb0 t (congrArg Subtype.val (GenLoop.boundary f t ht))
  have hbd (t) (ht : t ∈ Cube.boundary (Fin m)) : g (coords t) = x.val :=
    (hb1 t).resolve_left (by rw [hzero t ht]; exact zero_ne_one)
  have hcoords : Continuous (@coords m) := by unfold coords; fun_prop
  let G : GenLoop (Fin m) (regularPart L V) x :=
    ⟨⟨fun t ↦ ⟨_, hball t (hgf t)⟩, (hg.continuous.comp hcoords).subtype_mk _⟩,
      fun t ht ↦ Subtype.ext (hbd t ht)⟩
  have hfg : GenLoop.Homotopic f G := straight f G fun t s ↦
    hball t (convex_ball _ _ (mem_ball_self hd) (hgf t)
      (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _))
  obtain ⟨p, _, hp⟩ := coneVertex L hV hc ⟨_, x.property.1⟩ hL hm
    (fun b ↦ if b then g else fun _ ↦ x.val) (by intro b; cases b; exact differentiable_const _; exact hg)
  have hx (s : I) := hp false 0 x.property s
  let y (t : Box m) := (1 - (β t : ℝ)) • x.val + (β t : ℝ) • p
  have hy (t) : y t = (1 - (β t : ℝ)) • (G t).val + (β t : ℝ) • p := by
    unfold y
    rcases hb1 t with h | h
    · simp [h]
    · rw [show (G t).val = x.val from h]
  let Y : GenLoop (Fin m) (regularPart L V) x :=
    ⟨⟨fun t ↦ ⟨y t, hx (β t)⟩, by unfold y; fun_prop⟩,
      fun t ht ↦ Subtype.ext (by simp [y, hzero t ht])⟩
  refine hfg.trans ((straight G Y ?_).trans (GenLoop.Homotopic.symm (straight GenLoop.const Y ?_)))
  · intro t s
    change (1 - (s : ℝ)) • (G t).val + (s : ℝ) • y t ∈ _
    rw [hy, show (1 - (s : ℝ)) • (G t).val + (s : ℝ) •
      ((1 - (β t : ℝ)) • (G t).val + (β t : ℝ) • p) =
      (1 - (s : ℝ) * (β t : ℝ)) • (G t).val + ((s : ℝ) * (β t : ℝ)) • p by module]
    exact hp true (coords t) (G t).property (s * β t)
  · intro t s
    change (1 - (s : ℝ)) • x.val + (s : ℝ) • y t ∈ _
    rw [show (1 - (s : ℝ)) • x.val + (s : ℝ) • y t =
      (1 - (s : ℝ) * (β t : ℝ)) • x.val + ((s : ℝ) * (β t : ℝ)) • p by unfold y; module]
    exact hx (s * β t)

private theorem regularSubsingleton (hV : IsOpen V) (hc : Convex ℝ V)
    (hL : ∀ i, finrank ℝ (L i) + k ≤ finrank ℝ E)
    (j : ℕ) (hj : j + 2 < k) (x : regularPart L V) :
    Subsingleton (π_ (j + 1) (regularPart L V) x) := by
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun f g ↦ Quotient.sound ?_⟩
  exact (regularNull L hV hc hL hj f).trans (regularNull L hV hc hL hj g).symm

private abbrev Pairs (S : Type u) := {p : S × S // p.1 ≠ p.2}

private def difference {S : Type u} (k : ℕ) (p : Pairs S) :
    (S → Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ Fin k → ℝ) p.val.1 -
    LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ Fin k → ℝ) p.val.2

private theorem diagonalRank {S : Type u} [Fintype S] (k : ℕ) (p : Pairs S) :
    finrank ℝ (difference k p).ker + k ≤ finrank ℝ (S → Fin k → ℝ) := by
  classical
  have hs : Function.Surjective (difference k p) := by
    intro w
    refine ⟨fun i ↦ if i = p.val.1 then w else 0, ?_⟩
    simp [difference, Ne.symm p.property]
  have h := (difference k p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, Fintype.card_fin, add_comm] at h
  exact h.le

private def families (k : ℕ) (S : Type u) : Set (S → Fin k → ℝ) :=
  {f | ∀ s i, f s i ∈ Ioo (-1 : ℝ) 1}

private def configurationModel (k : ℕ) (S : Type u) [Fintype S] :
    ConfigurationSpace S (OpenCube k) ≃ₜ
      regularPart (fun p : Pairs S ↦ (difference k p).ker) (families k S) where
  toFun f := ⟨fun s i ↦ f.val s i, fun s i ↦ (f.val s i).property, by
    intro p hp
    change (fun i ↦ (f.val p.val.1 i).val) - (fun i ↦ (f.val p.val.2 i).val) = 0 at hp
    exact p.property (f.property (funext fun i ↦ Subtype.ext (congrFun (sub_eq_zero.mp hp) i)))⟩
  invFun f := ⟨fun s i ↦ ⟨_, f.property.1 s i⟩, by
    intro a b h
    by_contra hn
    apply f.property.2 ⟨(a, b), hn⟩
    change f.val a - f.val b = 0
    exact sub_eq_zero.mpr (funext fun i ↦ congrArg Subtype.val (congrFun h i))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun s ↦ continuous_pi fun i ↦
    continuous_subtype_val.comp ((continuous_apply i).comp
      ((continuous_apply s).comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun s ↦ continuous_pi fun i ↦ ?_
    apply Continuous.subtype_mk
    exact (continuous_apply i).comp ((continuous_apply s).comp continuous_subtype_val)

/-- Configurations of finitely many labelled points in the open k-cube are
path connected for k ≥ 2 and have trivial positive homotopy groups below k − 1. -/
public theorem openCube_configurationConnectivity (k : ℕ) (S : Type u) [Finite S] :
    (1 < k → ∀ x y : ConfigurationSpace S (OpenCube k), Joined x y) ∧
    (∀ (j : ℕ), j + 2 < k → ∀ x : ConfigurationSpace S (OpenCube k),
      Subsingleton (π_ (j + 1) (ConfigurationSpace S (OpenCube k)) x)) := by
  let := Fintype.ofFinite S
  have ho : IsOpen (families k S) := by
    unfold families
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (show Continuous (fun x : S → Fin k → ℝ ↦ x s i) by fun_prop)
  have hc : Convex ℝ (families k S) := by
    intro f hf g hg a b ha hb hab s i
    exact convex_Ioo (-1 : ℝ) 1 (hf s i) (hg s i) ha hb hab
  let e := configurationModel k S
  constructor
  · intro hk x y
    have h := regularJoined _ ho hc (diagonalRank k) hk (e x) (e y)
    simpa using h.map e.symm.continuous
  · intro j hj x
    let d := e.toHomotopyEquiv
    have hw := HigherToposTheory.isWeakHomotopyEquivalence_of_homotopyInverse
      d.toFun d.invFun d.left_inv.some d.right_inv.some
    exact (hw.groupIso x j).toEquiv.subsingleton_congr.mpr
      (regularSubsingleton _ ho hc (diagonalRank k) j hj (e x))

end HigherAlgebra.Topology
