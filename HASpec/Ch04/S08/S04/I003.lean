module

public import HASpec.Ch04.S08.S04.I010
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.ConeCylinderComparison
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Universal Property of the Relative Tensor Product in `Cat_∞(𝒦)`

Formalization of the statement of Higher Algebra, Lemma 4.8.4.3
(September 18, 2017, printed pp. 733–734):
for a small collection of simplicial sets `𝒦`, a monoidal ∞-category `𝒞^⊗`, an ∞-category `ℳ`
right-tensored over `𝒞`, and an ∞-category `𝒩` left-tensored over `𝒞` such that `𝒞`, `ℳ`, `𝒩`
admit `𝒦`-indexed colimits and the tensor/action functors preserve `𝒦`-indexed colimits separately
in each variable, the natural transformation
`Bar^∅_𝒞(ℳ, 𝒩)_• → Bar^𝒦_𝒞(ℳ, 𝒩)_•` induces, for every ∞-category `ℰ` admitting `𝒦`-indexed
colimits, an equivalence of ∞-categories from `Fun^𝒦(ℳ ⊗_𝒞 𝒩, ℰ)` to the full subcategory of
`Fun(ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛, ℰ)` spanned by those functors `F` which:
(i) carry `q`-coCartesian edges to equivalences in `ℰ` (for `q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op`), and
(ii) restrict on each fiber `q⁻¹{[n]} ≃ ℳ × 𝒞^n × 𝒩` to a functor preserving `𝒦`-indexed colimits
separately in each variable.

## Main Definitions

* `Ch04S08S04I003Helpers.rcutFunctor`, `Ch04S08S04I003Helpers.rGammaNerve`:
  `RCut : Δ^op ⥤ RM^⊗` and `γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)` (HA Construction 4.8.4.4 / Remark 4.2.2.8).
* `Ch04S08S04I003Helpers.rCircObj`: `ℳ^⊛` for a right-tensored ∞-category `ℳ^⊗ → RM^⊗`.
* `Ch04S08S04I003Helpers.barTotal`, `Ch04S08S04I003Helpers.barProj`:
  `q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ N(Δ)^op`.
* `Ch04S08S04I003Helpers.BarComparisonDatum`, `Ch04S08S04I003Helpers.IsBarComparisonDatum`:
  the comparison `θ : Bar^∅_𝒞(ℳ, 𝒩)_• → Bar^𝒦_𝒞(ℳ, 𝒩)_•`, colimit `ℳ ⊗_𝒞 𝒩` in `Cat_∞(𝒦)`, and
  induced universal functor `μ : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ ℳ ⊗_𝒞 𝒩`.
* `HASpec.relativeTensorUniversalProperty`: statement of HA Lemma 4.8.4.3.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra
open HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories
open Ch04S08S04I002Helpers Ch04S08S04I001Helpers Ch04S08S04I010Helpers
open scoped Simplicial

universe u

namespace Ch04S08S04I003Helpers

/-! ### Right-action operators in `RM^⊗` -/

/-- Pair `(m, a)` in `RM^⊗` (index `0` has color `mod`, index `1` has color `alg`). -/
abbrev rmActPair : RMOperators.{u} :=
  ⟨FinitePointed.obj 2, fun i ↦ if i.down.1 = 0 then .mod else .alg⟩

/-- Target object of the `i`-th inert projection out of `(m, a)` in `RM^⊗`. -/
abbrev rmActTarget (i : ULift.{u} (Fin 2)) : RMOperators.{u} :=
  ⟨FinitePointed.obj 1, fun _ ↦ if i.down.1 = 0 then .mod else .alg⟩

/-- Active binary right action `(m, a) → m` in `RM^⊗` (with `m` minimal at index `0`). -/
def rmActMul : rmActPair.{u} ⟶ RMOperators.modObj.{u} :=
  ⟨(⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩, fun a b ↦ a.down.1 ≤ b.down.1),
    ⟨fun _ _ _ ↦ ⟨⟨0⟩, rfl, rfl⟩, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
      fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1 h2)),
      fun a b _ _ _ ↦ le_total a.down.1 b.down.1⟩,
    fun _ ↦ ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
      ⟨ULift.up ⟨0, by decide⟩, congrArg some (ULift.ext (Subsingleton.elim _ _)), rfl,
       fun i _ hi ↦ by
        rcases i with ⟨⟨k, hk⟩⟩
        match k, hk with
        | 0, _ => rfl
        | 1, _ => exact ModuleColor.noConfusion hi,
       fun _ _ ↦ Nat.zero_le _⟩⟩⟩

/-- Inert projection `ρ^i : (m, a) → rmActTarget i` in `RM^⊗`. -/
def rmActProj (i : ULift.{u} (Fin 2)) : rmActPair.{u} ⟶ rmActTarget i :=
  ⟨(ρFin (FinitePointed.obj 2) i, fun a b ↦ a = i ∧ b = i),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = i := by by_contra hne; simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = i := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = i := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩,
    fun _ ↦ by
      rcases i with ⟨⟨k, hk⟩⟩
      match k, hk with
      | 0, _ =>
        refine ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
          ⟨ULift.up ⟨0, by decide⟩,
           by simp only [ρFin, ↓reduceIte]; exact congrArg some (ULift.ext (Subsingleton.elim _ _)),
           rfl,
           fun a ha _ ↦ (by simpa [ρFin] using ha : a = ULift.up ⟨0, by decide⟩ ∧ _).1,
           fun a ha ↦ ⟨rfl, (by simpa [ρFin] using ha : a = ULift.up ⟨0, by decide⟩ ∧ _).1⟩⟩⟩
      | 1, _ =>
        refine ⟨fun _ a ha ↦ ?_, fun h ↦ ModuleColor.noConfusion h⟩
        have ha' : a = ULift.up ⟨1, by decide⟩ :=
          (by simpa [ρFin] using ha : a = ULift.up ⟨1, by decide⟩ ∧ _).1
        subst ha'; rfl⟩

/-! ### `RCut : Δ^op ⥤ RM^⊗`, `γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)`, and `ℳ^⊛` -/

/-- Object `RCut([k]) = (⟨k + 1⟩, {0})` of `RM^⊗` (HA Construction 4.8.4.4, p. 734):
element `0` has color `mod` (minimal), and elements `1, ..., k` have color `alg`. -/
abbrev rcutObj (k : SimplexCategory) : RMOperators.{u} :=
  ⟨FinitePointed.obj (k.len + 1), fun i ↦ if i.down.1 = 0 then .mod else .alg⟩

/-- Gap predicate for `RCut(f)`: `j = 0` takes `[0, f(0)]`; `j = j₀ + 1` takes `(f(j₀), f(j₀ + 1)]`. -/
def rcutInGap {l k : SimplexCategory} (f : l ⟶ k) (i : ℕ) (j : Fin (l.len + 1)) : Prop :=
  if h : j.1 = 0 then
    i ≤ (f.toOrderHom 0).1
  else
    (f.toOrderHom ⟨j.1 - 1, by omega⟩).1 < i ∧ i ≤ (f.toOrderHom j).1

theorem rcutInGap_unique {l k : SimplexCategory} (f : l ⟶ k) {i : ℕ}
    {j₁ j₂ : Fin (l.len + 1)} (h₁ : rcutInGap f i j₁) (h₂ : rcutInGap f i j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2ne : j₂.1 ≠ 0 := by omega
    simp only [rcutInGap, h2ne, ↓reduceDIte] at h₂
    by_cases h1z : j₁.1 = 0
    · simp only [rcutInGap, h1z, ↓reduceDIte] at h₁
      have hle : (f.toOrderHom 0).1 ≤ (f.toOrderHom ⟨j₂.1 - 1, by omega⟩).1 :=
        f.toOrderHom.monotone (Nat.zero_le _)
      exact Nat.not_lt_of_ge (h₁.trans hle) h₂.1
    · simp only [rcutInGap, h1z, ↓reduceDIte] at h₁
      have hle : (f.toOrderHom j₁).1 ≤ (f.toOrderHom ⟨j₂.1 - 1, by omega⟩).1 :=
        f.toOrderHom.monotone (show j₁ ≤ ⟨j₂.1 - 1, by omega⟩ from Nat.le_sub_one_of_lt hlt)
      exact Nat.not_lt_of_ge (h₁.2.trans hle) h₂.1
  · have h1ne : j₁.1 ≠ 0 := by omega
    simp only [rcutInGap, h1ne, ↓reduceDIte] at h₁
    by_cases h2z : j₂.1 = 0
    · simp only [rcutInGap, h2z, ↓reduceDIte] at h₂
      have hle : (f.toOrderHom 0).1 ≤ (f.toOrderHom ⟨j₁.1 - 1, by omega⟩).1 :=
        f.toOrderHom.monotone (Nat.zero_le _)
      exact Nat.not_lt_of_ge (h₂.trans hle) h₁.1
    · simp only [rcutInGap, h2z, ↓reduceDIte] at h₂
      have hle : (f.toOrderHom j₂).1 ≤ (f.toOrderHom ⟨j₁.1 - 1, by omega⟩).1 :=
        f.toOrderHom.monotone (show j₂ ≤ ⟨j₁.1 - 1, by omega⟩ from Nat.le_sub_one_of_lt hlt)
      exact Nat.not_lt_of_ge (h₂.2.trans hle) h₁.1

/-- Monotone upper-inclusive interval partition: for monotone `φ : Fin (n + 1) →o ℕ` and
`φ 0 < i ≤ φ n`, there exists `j : Fin n` with `φ j < i ≤ φ (j + 1)`. -/
private theorem exists_upper_gap_of_mono {n : ℕ} (φ : Fin (n + 1) →o ℕ) {i : ℕ}
    (h0 : φ 0 < i) (h1 : i ≤ φ (Fin.last n)) :
    ∃ j : Fin n, φ j.castSucc < i ∧ i ≤ φ j.succ := by
  induction n with
  | zero => exact (Nat.not_lt_of_ge h1 h0).elim
  | succ n ih =>
    by_cases hle : i ≤ φ (Fin.last n).castSucc
    · let φ' : Fin (n + 1) →o ℕ := ⟨fun k ↦ φ k.castSucc, fun _ _ hab ↦ φ.monotone hab⟩
      obtain ⟨j, hj1, hj2⟩ := ih φ' h0 hle
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last n, Nat.lt_of_not_ge hle, h1⟩

/-- Pointed map `RCut(f) : ⟨k + 1⟩ ⟶ ⟨l + 1⟩` for `f : [l] ⟶ [k]` in `Δ`. -/
noncomputable def rcutMapFun {l k : SimplexCategory} (f : l ⟶ k) :
    FinitePointed.obj (k.len + 1) ⟶ FinitePointed.obj (l.len + 1) where
  toFun
    | none => none
    | some i => by
      classical
      exact if h : ∃ j : Fin (l.len + 1), rcutInGap f i.down.1 j then
        some ⟨Classical.choose h⟩ else none
  map_point := rfl

theorem rcutMapFun_eq_some {l k : SimplexCategory} (f : l ⟶ k)
    (i : ULift.{u} (Fin (k.len + 1))) (j : ULift.{u} (Fin (l.len + 1))) :
    (rcutMapFun f).toFun (some i) = some j ↔ rcutInGap f i.down.1 j.down := by
  classical
  dsimp only [rcutMapFun]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      have hj : Classical.choose h = j.down := congrArg ULift.down heq
      exact hj ▸ Classical.choose_spec h
    · intro hj
      exact ULift.ext (rcutInGap_unique f (Classical.choose_spec h) hj)
  · constructor
    · intro heq; cases heq
    · intro hj; exact (h ⟨j.down, hj⟩).elim

/-- Fiberwise linear order on `RCut(f)`: natural order `a ≤ b` on each fiber. -/
noncomputable def rcutMapLe {l k : SimplexCategory} (f : l ⟶ k)
    (a b : ULift.{u} (Fin (k.len + 1))) : Prop :=
  (∃ j, (rcutMapFun f).toFun (some a) = some j ∧ (rcutMapFun f).toFun (some b) = some j) ∧
    a.down.1 ≤ b.down.1

theorem rcutMap_isValidHom {l k : SimplexCategory} (f : l ⟶ k) :
    RMOperators.IsValidHom (rcutObj.{u} k) (rcutObj.{u} l)
      (rcutMapFun.{u} f) (rcutMapLe.{u} f) := by
  refine ⟨⟨fun _ _ h ↦ h.1, fun _ j ha ↦ ⟨⟨j, ha, ha⟩, le_rfl⟩,
    fun _ _ _ ⟨⟨j₁, ha, hb⟩, h1⟩ ⟨⟨_, hb', hc⟩, h2⟩ ↦
      ⟨⟨j₁, ha, Option.some.inj (hb.symm.trans hb') ▸ hc⟩, h1.trans h2⟩,
    fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1.2 h2.2)),
    fun a b j ha hb ↦ (le_total a.down.1 b.down.1).imp
      (fun h ↦ ⟨⟨j, ha, hb⟩, h⟩) (fun h ↦ ⟨⟨j, hb, ha⟩, h⟩)⟩, fun j ↦ ?_⟩
  by_cases hj : j.down.1 = 0
  · refine ⟨fun hbad ↦ by simp [hj] at hbad, fun _ ↦ ?_⟩
    let i₀ : ULift.{u} (Fin (k.len + 1)) := ⟨0⟩
    have hi₀ : (rcutMapFun.{u} f).toFun (some i₀) = some j := by
      refine (rcutMapFun_eq_some.{u} f i₀ j).2 ?_
      simp only [rcutInGap, hj, ↓reduceDIte]
      exact Nat.zero_le _
    refine ⟨i₀, hi₀, by simp [i₀], fun i _ hci ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' : i.down.1 = 0 := by
        by_contra hne
        simp [hne] at hci
      exact ULift.ext (Fin.ext hi')
    · exact ⟨⟨j, hi₀, hi⟩, Nat.zero_le _⟩
  · refine ⟨fun _ i hi ↦ ?_, fun hbad ↦ by simp [hj] at hbad⟩
    have hgap := (rcutMapFun_eq_some.{u} f i j).1 hi
    simp only [rcutInGap, hj, ↓reduceDIte] at hgap
    have hine : i.down.1 ≠ 0 := by omega
    simp [hine]

/-- `RCut : Δ^op ⥤ RM^⊗` (HA Construction 4.8.4.4, p. 734). -/
noncomputable def rcutFunctor : DeltaOp.{u} ⥤ RMOperators.{u} where
  obj k := rcutObj (deltaObj k)
  map α := ⟨(rcutMapFun (deltaHom α), rcutMapLe (deltaHom α)), rcutMap_isValidHom (deltaHom α)⟩
  map_id k := RMOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some i =>
        refine (rcutMapFun_eq_some (𝟙 (deltaObj k)) i i).2 ?_
        dsimp only [rcutInGap]
        split_ifs with h
        · show i.down.1 ≤ 0; omega
        · show i.down.1 - 1 < i.down.1 ∧ i.down.1 ≤ i.down.1; omega))
    fun a b ↦ by
      dsimp only [rcutMapLe]
      constructor
      · rintro ⟨⟨j, ha, hb⟩, -⟩
        have h1 := (rcutMapFun_eq_some (𝟙 (deltaObj k)) a j).1 ha
        have h2 := (rcutMapFun_eq_some (𝟙 (deltaObj k)) b j).1 hb
        dsimp only [rcutInGap] at h1 h2
        split_ifs at h1 h2 with hj
        · have ha0 : a.down.1 ≤ 0 := h1
          have hb0 : b.down.1 ≤ 0 := h2
          exact ULift.ext (Fin.ext (by omega))
        · have ha1 : j.down.1 - 1 < a.down.1 := h1.1
          have ha2 : a.down.1 ≤ j.down.1 := h1.2
          have hb1 : j.down.1 - 1 < b.down.1 := h2.1
          have hb2 : b.down.1 ≤ j.down.1 := h2.2
          exact ULift.ext (Fin.ext (by omega))
      · rintro rfl
        have hself : (rcutMapFun (𝟙 (deltaObj k))).toFun (some a) = some a := by
          refine (rcutMapFun_eq_some (𝟙 (deltaObj k)) a a).2 ?_
          dsimp only [rcutInGap]
          split_ifs with h
          · show a.down.1 ≤ 0; omega
          · show a.down.1 - 1 < a.down.1 ∧ a.down.1 ≤ a.down.1; omega
        exact ⟨⟨a, hself, hself⟩, le_rfl⟩
  map_comp {k l m} α β := by
    let f : deltaObj l ⟶ deltaObj k := deltaHom α
    let g : deltaObj m ⟶ deltaObj l := deltaHom β
    have hcomp_iff : ∀ (i : ULift.{u} (Fin ((deltaObj k).len + 1)))
        (r : ULift.{u} (Fin ((deltaObj m).len + 1))),
        rcutInGap (g ≫ f) i.down.1 r.down ↔
          ∃ j : ULift.{u} (Fin ((deltaObj l).len + 1)),
            rcutInGap f i.down.1 j.down ∧ rcutInGap g j.down.1 r.down := by
      intro i r
      by_cases hr : r.down.1 = 0
      · simp only [rcutInGap, hr, ↓reduceDIte]
        constructor
        · intro hhi
          by_cases hf0 : i.down.1 ≤ (f.toOrderHom 0).1
          · refine ⟨⟨0⟩, ?_, Nat.zero_le _⟩
            simp only [Fin.val_zero, ↓reduceDIte]
            exact hf0
          · have hgt : (f.toOrderHom 0).1 < i.down.1 := Nat.lt_of_not_ge hf0
            let b : ℕ := (g.toOrderHom 0).1
            let φ : Fin (b + 1) →o ℕ :=
              ⟨fun t ↦ (f.toOrderHom ⟨t.1, by omega⟩).1,
               fun _ _ ht ↦ f.toOrderHom.monotone ht⟩
            have h1 : i.down.1 ≤ φ (Fin.last b) := by
              have hfb : (⟨b, by omega⟩ : Fin ((deltaObj l).len + 1)) = g.toOrderHom 0 :=
                Fin.ext rfl
              show i.down.1 ≤ (f.toOrderHom ⟨b, by omega⟩).1
              rw [hfb]; exact hhi
            obtain ⟨t, ht1, ht2⟩ := exists_upper_gap_of_mono φ hgt h1
            have hblt : b ≤ (deltaObj l).len := Nat.le_of_lt_succ (g.toOrderHom 0).2
            have htlt : t.1 < b := t.2
            refine ⟨⟨⟨t.1 + 1, by omega⟩⟩, ?_, by show t.1 + 1 ≤ b; omega⟩
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel]
            exact ⟨ht1, ht2⟩
        · rintro ⟨j, hfj, hgj⟩
          by_cases hjz : j.down.1 = 0
          · simp only [hjz, ↓reduceDIte] at hfj
            have hle : (f.toOrderHom 0).1 ≤ (f.toOrderHom (g.toOrderHom 0)).1 :=
              f.toOrderHom.monotone (Nat.zero_le _)
            exact hfj.trans hle
          · simp only [hjz, ↓reduceDIte] at hfj
            have hle : (f.toOrderHom j.down).1 ≤ (f.toOrderHom (g.toOrderHom 0)).1 :=
              f.toOrderHom.monotone hgj
            exact hfj.2.trans hle
      · simp only [rcutInGap, hr, ↓reduceDIte]
        constructor
        · intro ⟨hlo, hhi⟩
          let a : ℕ := (g.toOrderHom ⟨r.down.1 - 1, by omega⟩).1
          let b : ℕ := (g.toOrderHom r.down).1
          have hab : a ≤ b := g.toOrderHom.monotone (show ⟨r.down.1 - 1, by omega⟩ ≤ r.down from
            Nat.sub_le _ _)
          let d : ℕ := b - a
          let φ : Fin (d + 1) →o ℕ :=
            ⟨fun t ↦ (f.toOrderHom ⟨a + t.1, by omega⟩).1,
             fun _ _ ht ↦ f.toOrderHom.monotone (Nat.add_le_add_left ht a)⟩
          have h1 : i.down.1 ≤ φ (Fin.last d) := by
            have hfd : (⟨a + d, by omega⟩ : Fin ((deltaObj l).len + 1)) = g.toOrderHom r.down :=
              Fin.ext (Nat.add_sub_of_le hab)
            show i.down.1 ≤ (f.toOrderHom ⟨a + d, by omega⟩).1
            rw [hfd]; exact hhi
          obtain ⟨t, ht1, ht2⟩ := exists_upper_gap_of_mono φ hlo h1
          have hblt : b ≤ (deltaObj l).len := Nat.le_of_lt_succ (g.toOrderHom r.down).2
          have htlt : t.1 < d := t.2
          refine ⟨⟨⟨a + t.1 + 1, by omega⟩⟩, ?_, ⟨by show a < a + t.1 + 1; omega,
            by show a + t.1 + 1 ≤ b; omega⟩⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          exact ⟨ht1, ht2⟩
        · rintro ⟨j, hfj, hgj⟩
          have hjne : j.down.1 ≠ 0 := by omega
          simp only [hjne, ↓reduceDIte] at hfj
          have hle1 : (f.toOrderHom (g.toOrderHom ⟨r.down.1 - 1, by omega⟩)).1 ≤
              (f.toOrderHom ⟨j.down.1 - 1, by omega⟩).1 :=
            f.toOrderHom.monotone (show g.toOrderHom ⟨r.down.1 - 1, by omega⟩ ≤
              ⟨j.down.1 - 1, by omega⟩ from Nat.le_sub_one_of_lt hgj.1)
          have hle2 : (f.toOrderHom j.down).1 ≤ (f.toOrderHom (g.toOrderHom r.down)).1 :=
            f.toOrderHom.monotone hgj.2
          exact ⟨Nat.lt_of_le_of_lt hle1 hfj.1, hfj.2.trans hle2⟩
    refine RMOperators.hom_ext
      (Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some i =>
          change (rcutMapFun (g ≫ f)).toFun (some i) =
            (rcutMapFun g).toFun ((rcutMapFun f).toFun (some i))
          cases h1 : (rcutMapFun (g ≫ f)).toFun (some i) with
          | some r =>
            obtain ⟨j, hj, hr⟩ := (hcomp_iff i r).1 ((rcutMapFun_eq_some (g ≫ f) i r).1 h1)
            rw [(rcutMapFun_eq_some f i j).2 hj, (rcutMapFun_eq_some g j r).2 hr]
          | none =>
            symm
            cases hf : (rcutMapFun f).toFun (some i) with
            | none => rfl
            | some j =>
              cases hg : (rcutMapFun g).toFun (some j) with
              | none => rfl
              | some r =>
                have hbad := (rcutMapFun_eq_some (g ≫ f) i r).2
                  ((hcomp_iff i r).2 ⟨j, (rcutMapFun_eq_some f i j).1 hf,
                    (rcutMapFun_eq_some g j r).1 hg⟩)
                rw [h1] at hbad; cases hbad))
      fun a b ↦ by
        dsimp only [rcutMapLe]
        have hmono : ∀ {a b : ULift.{u} (Fin ((deltaObj k).len + 1))}
            {j₁ j₂ : ULift.{u} (Fin ((deltaObj l).len + 1))},
            rcutInGap f a.down.1 j₁.down → rcutInGap f b.down.1 j₂.down →
            j₁.down.1 < j₂.down.1 → a.down.1 < b.down.1 := by
          intro a b j₁ j₂ h₁ h₂ hlt
          have h2ne : j₂.down.1 ≠ 0 := by omega
          simp only [rcutInGap, h2ne, ↓reduceDIte] at h₂
          by_cases h1z : j₁.down.1 = 0
          · simp only [rcutInGap, h1z, ↓reduceDIte] at h₁
            have hle : (f.toOrderHom 0).1 ≤ (f.toOrderHom ⟨j₂.down.1 - 1, by omega⟩).1 :=
              f.toOrderHom.monotone (Nat.zero_le _)
            exact Nat.lt_of_le_of_lt (h₁.trans hle) h₂.1
          · simp only [rcutInGap, h1z, ↓reduceDIte] at h₁
            have hle : (f.toOrderHom j₁.down).1 ≤ (f.toOrderHom ⟨j₂.down.1 - 1, by omega⟩).1 :=
              f.toOrderHom.monotone (show j₁.down ≤ ⟨j₂.down.1 - 1, by omega⟩ from
                Nat.le_sub_one_of_lt hlt)
            exact Nat.lt_of_le_of_lt (h₁.2.trans hle) h₂.1
        constructor
        · rintro ⟨⟨r, ha, hb⟩, hab⟩
          obtain ⟨j₁, hfa, hga⟩ := (hcomp_iff a r).1 ((rcutMapFun_eq_some (g ≫ f) a r).1 ha)
          obtain ⟨j₂, hfb, hgb⟩ := (hcomp_iff b r).1 ((rcutMapFun_eq_some (g ≫ f) b r).1 hb)
          refine ⟨j₁, j₂, (rcutMapFun_eq_some f a j₁).2 hfa, (rcutMapFun_eq_some f b j₂).2 hfb,
            ⟨⟨r, (rcutMapFun_eq_some g j₁ r).2 hga, (rcutMapFun_eq_some g j₂ r).2 hgb⟩, ?_⟩,
            fun hjj ↦ ⟨⟨j₁, (rcutMapFun_eq_some f a j₁).2 hfa,
              hjj ▸ (rcutMapFun_eq_some f b j₂).2 hfb⟩, hab⟩⟩
          by_contra hgt
          exact Nat.not_lt_of_ge hab (hmono hfb hfa (Nat.lt_of_not_ge hgt))
        · rintro ⟨j₁, j₂, ha, hb, ⟨⟨r, hga, hgb⟩, hjle⟩, hsame⟩
          have hfa := (rcutMapFun_eq_some f a j₁).1 ha
          have hfb := (rcutMapFun_eq_some f b j₂).1 hb
          have ha' := (rcutMapFun_eq_some (g ≫ f) a r).2
            ((hcomp_iff a r).2 ⟨j₁, hfa, (rcutMapFun_eq_some g j₁ r).1 hga⟩)
          have hb' := (rcutMapFun_eq_some (g ≫ f) b r).2
            ((hcomp_iff b r).2 ⟨j₂, hfb, (rcutMapFun_eq_some g j₂ r).1 hgb⟩)
          refine ⟨⟨r, ha', hb'⟩, ?_⟩
          rcases Nat.eq_or_lt_of_le hjle with heq | hlt
          · exact (hsame (ULift.ext (Fin.ext heq))).2
          · exact Nat.le_of_lt (hmono hfa hfb hlt)

/-- `N(RCut) : N(Δ)^op ⟶ N(RM^⊗)`. -/
noncomputable abbrev rcutNerve : deltaOpNerve.{u} ⟶ rmNerve.{u} :=
  nerveMap rcutFunctor

/-- Underlying pointed map of `γ_{R,[k]} : RCut([k]) ⟶ ofAssoc(Cut([k]))`. -/
def rGammaComponentFun (k : SimplexCategory) :
    FinitePointed.obj (k.len + 1) ⟶ FinitePointed.obj k.len where
  toFun
    | none => none
    | some i =>
      if h : i.down.1 = 0 then none
      else some ⟨⟨i.down.1 - 1, by have := i.down.2; dsimp [FinitePointed.obj] at this ⊢; omega⟩⟩
  map_point := rfl

/-- Inert component `γ_{R,[k]} : RCut([k]) ⟶ ofAssoc(Cut([k]))` (HA Construction 4.8.4.4). -/
def rGammaComponent (k : SimplexCategory) :
    rcutObj.{u} k ⟶ RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj k.len)) :=
  ⟨(rGammaComponentFun k, fun a b ↦ a = b ∧ a.down.1 ≠ 0),
    ⟨fun a b ⟨hab, ha⟩ ↦
        ⟨⟨⟨a.down.1 - 1, by have := a.down.2; dsimp [rcutObj, RMOperators.ofAssoc, FinitePointed.obj] at this ⊢; omega⟩⟩,
         by simp only [rGammaComponentFun, ha, ↓reduceDIte]; rfl,
         by subst hab; simp only [rGammaComponentFun, ha, ↓reduceDIte]; rfl⟩,
     fun a _ ha ↦ by
       by_cases hz : a.down.1 = 0
       · simp only [rGammaComponentFun, hz, ↓reduceDIte] at ha; cases ha
       · exact ⟨rfl, hz⟩,
     fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2⟩,
     fun _ _ h1 _ ↦ h1.1,
     fun a b _ ha hb ↦ by
       by_cases ha' : a.down.1 = 0 <;> by_cases hb' : b.down.1 = 0
       · simp only [rGammaComponentFun, ha', ↓reduceDIte] at ha; cases ha
       · simp only [rGammaComponentFun, ha', ↓reduceDIte] at ha; cases ha
       · simp only [rGammaComponentFun, hb', ↓reduceDIte] at hb; cases hb
       · simp only [rGammaComponentFun, ha', hb', ↓reduceDIte] at ha hb
         have ha1 := Option.some.inj ha
         have hb1 := Option.some.inj hb
         have hsub : a.down.1 - 1 = b.down.1 - 1 :=
           congrArg (fun z : ULift.{u} (Fin k.len) ↦ z.down.1) (ha1.trans hb1.symm)
         exact .inl ⟨ULift.ext (Fin.ext (by omega)), ha'⟩⟩,
    fun _ ↦ ⟨fun _ i hi ↦ by
      by_cases hz : i.down.1 = 0
      · simp only [rGammaComponentFun, hz, ↓reduceDIte] at hi; cases hi
      · simp [hz],
      fun hbad ↦ ModuleColor.noConfusion hbad⟩⟩

/-- Natural transformation `γ_R : RCut ⟶ Cut ⋙ RMOperators.ofAssoc`. -/
noncomputable def rGammaNat : rcutFunctor.{u} ⟶ cutFunctor.{u} ⋙ RMOperators.ofAssoc where
  app k := rGammaComponent (deltaObj k)
  naturality {k l} α := by
    let f : deltaObj l ⟶ deltaObj k := deltaHom α
    have hgap_iff : ∀ (i : ULift.{u} (Fin ((deltaObj k).len + 1))) (hi : i.down.1 ≠ 0)
        (j : ULift.{u} (Fin (deltaObj l).len)),
        rcutInGap f i.down.1 j.down.succ ↔ cutInGap f (i.down.1 - 1) j.down := by
      intro i hi j
      simp only [rcutInGap, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, cutInGap]
      change (f.toOrderHom j.down.castSucc).1 < i.down.1 ∧ i.down.1 ≤ (f.toOrderHom j.down.succ).1 ↔
        (f.toOrderHom j.down.castSucc).1 ≤ i.down.1 - 1 ∧ i.down.1 - 1 < (f.toOrderHom j.down.succ).1
      omega
    refine RMOperators.hom_ext
      (Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some i =>
          have hilt : i.down.1 < (deltaObj k).len + 1 := i.down.2
          change (rGammaComponentFun (deltaObj l)).toFun ((rcutMapFun f).toFun (some i)) =
            (cutMapFun f).toFun ((rGammaComponentFun (deltaObj k)).toFun (some i))
          cases h1 : (rcutMapFun f).toFun (some i) with
          | none =>
            by_cases hz : i.down.1 = 0
            · simp only [rGammaComponentFun, hz, ↓reduceDIte]; rfl
            · simp only [rGammaComponentFun, hz, ↓reduceDIte]
              symm
              have hi' : i.down.1 - 1 < (deltaObj k).len := by omega
              cases h2 : (cutMapFun f).toFun (some ⟨⟨i.down.1 - 1, hi'⟩⟩) with
              | none => rfl
              | some j =>
                have hgap := (cutMapFun_eq_some f ⟨⟨i.down.1 - 1, hi'⟩⟩ j).1 h2
                have hbad : (rcutMapFun f).toFun (some i) = some ⟨j.down.succ⟩ :=
                  (rcutMapFun_eq_some f i ⟨j.down.succ⟩).2 ((hgap_iff i hz j).2 hgap)
                rw [h1] at hbad; cases hbad
          | some j =>
            have hjlt : j.down.1 < (deltaObj l).len + 1 := j.down.2
            have hgap := (rcutMapFun_eq_some f i j).1 h1
            by_cases hjz : j.down.1 = 0
            · simp only [rGammaComponentFun, hjz, ↓reduceDIte]
              simp only [rcutInGap, hjz, ↓reduceDIte] at hgap
              by_cases hz : i.down.1 = 0
              · simp only [hz, ↓reduceDIte]; rfl
              · simp only [hz, ↓reduceDIte]
                symm
                have hi' : i.down.1 - 1 < (deltaObj k).len := by omega
                cases h2 : (cutMapFun f).toFun (some ⟨⟨i.down.1 - 1, hi'⟩⟩) with
                | none => rfl
                | some j' =>
                  have hg2 := (cutMapFun_eq_some f ⟨⟨i.down.1 - 1, hi'⟩⟩ j').1 h2
                  have hle : (f.toOrderHom 0).1 ≤ (f.toOrderHom j'.down.castSucc).1 :=
                    f.toOrderHom.monotone (Nat.zero_le _)
                  have hg1 : (f.toOrderHom j'.down.castSucc).1 ≤ i.down.1 - 1 := hg2.1
                  exact (by omega : False).elim
            · simp only [rGammaComponentFun, hjz, ↓reduceDIte]
              have hgap' := hgap
              simp only [rcutInGap, hjz, ↓reduceDIte] at hgap'
              have hz : i.down.1 ≠ 0 := by omega
              simp only [hz, ↓reduceDIte]
              symm
              have hi' : i.down.1 - 1 < (deltaObj k).len := by omega
              have hj' : j.down.1 - 1 < (deltaObj l).len := by omega
              refine (cutMapFun_eq_some f ⟨⟨i.down.1 - 1, hi'⟩⟩
                ⟨⟨j.down.1 - 1, hj'⟩⟩).2 ?_
              have hjsucc : (⟨j.down.1 - 1, hj'⟩ : Fin (deltaObj l).len).succ = j.down :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              exact (hgap_iff i hz ⟨⟨j.down.1 - 1, hj'⟩⟩).1 (hjsucc.symm ▸ hgap)))
      fun a b ↦ by
        have halt : a.down.1 < (deltaObj k).len + 1 := a.down.2
        have hblt : b.down.1 < (deltaObj k).len + 1 := b.down.2
        constructor
        · rintro ⟨i, j, ha, hb, ⟨rfl, hiz⟩, hab⟩
          have hilt : i.down.1 < (deltaObj l).len + 1 := i.down.2
          have hga := (rcutMapFun_eq_some f a i).1 ha
          have hgb := (rcutMapFun_eq_some f b i).1 hb
          have hga' := hga; have hgb' := hgb
          simp only [rcutInGap, hiz, ↓reduceDIte] at hga' hgb'
          have haz : a.down.1 ≠ 0 := by omega
          have hbz : b.down.1 ≠ 0 := by omega
          have ha' : a.down.1 - 1 < (deltaObj k).len := by omega
          have hb' : b.down.1 - 1 < (deltaObj k).len := by omega
          have hi' : i.down.1 - 1 < (deltaObj l).len := by omega
          have hisucc : (⟨i.down.1 - 1, hi'⟩ : Fin (deltaObj l).len).succ = i.down :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          refine ⟨⟨⟨a.down.1 - 1, ha'⟩⟩, ⟨⟨b.down.1 - 1, hb'⟩⟩,
            by show (rGammaComponentFun _).toFun (some a) = _; simp only [rGammaComponentFun, haz, ↓reduceDIte]; rfl,
            by show (rGammaComponentFun _).toFun (some b) = _; simp only [rGammaComponentFun, hbz, ↓reduceDIte]; rfl,
            ⟨⟨⟨⟨i.down.1 - 1, hi'⟩⟩,
              (cutMapFun_eq_some f ⟨⟨a.down.1 - 1, ha'⟩⟩ ⟨⟨i.down.1 - 1, hi'⟩⟩).2
                ((hgap_iff a haz ⟨⟨i.down.1 - 1, hi'⟩⟩).1 (hisucc.symm ▸ hga)),
              (cutMapFun_eq_some f ⟨⟨b.down.1 - 1, hb'⟩⟩ ⟨⟨i.down.1 - 1, hi'⟩⟩).2
                ((hgap_iff b hbz ⟨⟨i.down.1 - 1, hi'⟩⟩).1 (hisucc.symm ▸ hgb))⟩,
              Nat.sub_le_sub_right (hab rfl).2 1⟩,
            fun heq ↦ ⟨ULift.ext (Fin.ext (by
              have := congrArg (fun z : ULift.{u} (Fin (deltaObj k).len) ↦ z.down.1) heq
              dsimp at this
              omega)), haz⟩⟩
        · rintro ⟨i, j, ha, hb, ⟨⟨r, hra, hrb⟩, hij⟩, -⟩
          by_cases haz : a.down.1 = 0
          · change (rGammaComponentFun _).toFun (some a) = some i at ha
            simp only [rGammaComponentFun, haz, ↓reduceDIte] at ha; cases ha
          · by_cases hbz : b.down.1 = 0
            · change (rGammaComponentFun _).toFun (some b) = some j at hb
              simp only [rGammaComponentFun, hbz, ↓reduceDIte] at hb; cases hb
            · change (rGammaComponentFun _).toFun (some a) = some i at ha
              change (rGammaComponentFun _).toFun (some b) = some j at hb
              simp only [rGammaComponentFun, haz, hbz, ↓reduceDIte] at ha hb
              have ha1 := Option.some.inj ha
              have hb1 := Option.some.inj hb
              subst ha1 hb1
              have hij' : a.down.1 - 1 ≤ b.down.1 - 1 := hij
              have hga := (cutMapFun_eq_some f _ r).1 hra
              have hgb := (cutMapFun_eq_some f _ r).1 hrb
              have ha' : (rcutMapFun f).toFun (some a) = some ⟨r.down.succ⟩ :=
                (rcutMapFun_eq_some f a ⟨r.down.succ⟩).2 ((hgap_iff a haz r).2 hga)
              have hb' : (rcutMapFun f).toFun (some b) = some ⟨r.down.succ⟩ :=
                (rcutMapFun_eq_some f b ⟨r.down.succ⟩).2 ((hgap_iff b hbz r).2 hgb)
              exact ⟨⟨r.down.succ⟩, ⟨r.down.succ⟩, ha', hb', ⟨rfl, Nat.succ_ne_zero _⟩,
                fun _ ↦ ⟨⟨⟨r.down.succ⟩, ha', hb'⟩, by omega⟩⟩

/-- Underlying functor `DeltaOp × Fin 2 ⥤ RMOperators` of `γ_R`. -/
noncomputable def rGammaFunctor : DeltaOp.{u} × Fin 2 ⥤ RMOperators.{u} where
  obj p :=
    match p.2 with
    | ⟨0, _⟩ => rcutFunctor.obj p.1
    | ⟨1, _⟩ => RMOperators.ofAssoc.obj (cutFunctor.obj p.1)
  map {p q} φ :=
    match p, q, φ with
    | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => rcutFunctor.map φ.1
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨1, _⟩⟩, φ => RMOperators.ofAssoc.map (cutFunctor.map φ.1)
    | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨1, _⟩⟩, φ => rcutFunctor.map φ.1 ≫ rGammaNat.app y
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
  map_id p := by
    rcases p with ⟨x, ⟨kp, hkp⟩⟩
    match kp, hkp with
    | 0, _ => exact rcutFunctor.map_id x
    | 1, _ =>
      change RMOperators.ofAssoc.map (cutFunctor.map (𝟙 x)) = 𝟙 _
      rw [cutFunctor.map_id, RMOperators.ofAssoc.map_id]
  map_comp {p q r} φ ψ := by
    rcases p with ⟨x, ⟨kp, hkp⟩⟩
    rcases q with ⟨y, ⟨kq, hkq⟩⟩
    rcases r with ⟨z, ⟨kr, hkr⟩⟩
    match kp, hkp, kq, hkq, kr, hkr with
    | 0, _, 0, _, 0, _ => exact rcutFunctor.map_comp φ.1 ψ.1
    | 1, _, 1, _, 1, _ =>
      change RMOperators.ofAssoc.map (cutFunctor.map (φ.1 ≫ ψ.1)) =
        RMOperators.ofAssoc.map (cutFunctor.map φ.1) ≫ RMOperators.ofAssoc.map (cutFunctor.map ψ.1)
      rw [cutFunctor.map_comp, RMOperators.ofAssoc.map_comp]
    | 0, _, 0, _, 1, _ =>
      change rcutFunctor.map (φ.1 ≫ ψ.1) ≫ rGammaNat.app z =
        rcutFunctor.map φ.1 ≫ rcutFunctor.map ψ.1 ≫ rGammaNat.app z
      rw [rcutFunctor.map_comp, Category.assoc]
    | 0, _, 1, _, 1, _ =>
      change rcutFunctor.map (φ.1 ≫ ψ.1) ≫ rGammaNat.app z =
        (rcutFunctor.map φ.1 ≫ rGammaNat.app y) ≫ (cutFunctor ⋙ RMOperators.ofAssoc).map ψ.1
      rw [rcutFunctor.map_comp, Category.assoc, rGammaNat.naturality ψ.1, Category.assoc]
    | 1, _, 0, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 1, _, 0, _, 1, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 0, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)
    | 1, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)

/-- The functor `γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)` restricting to `RCut` at `0` and `Cut` at `1`. -/
noncomputable def rGammaNerve : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ rmNerve.{u} where
  app n := ↾fun p ↦
    let e : Fin (n.unop.len + 1) ⥤ Fin 2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone.functor
    (Functor.prod' p.1 e ⋙ rGammaFunctor.{u} : ComposableArrows RMOperators.{u} n.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

/-- Vertex `0` of `Δ[1]`, as a 0-simplex. -/
noncomputable abbrev deltaOneVertex0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))

theorem rGammaNerve_at_one :
    lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) ≫ rGammaNerve =
      cutNerve ≫ inclAssocRM := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change RMOperators.ofAssoc.map (cutFunctor.map (σ.map' i (i + 1))) =
    𝟙 _ ≫ RMOperators.ofAssoc.map (cutFunctor.map (σ.map' i (i + 1))) ≫ 𝟙 _
  simp

theorem rGammaNerve_at_zero :
    lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) ≫ rGammaNerve = rcutNerve := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change rcutFunctor.map (σ.map' i (i + 1)) =
    𝟙 _ ≫ rcutFunctor.map (σ.map' i (i + 1)) ≫ 𝟙 _
  simp

theorem gammaNerve_at_zero :
    lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) ≫ gammaNerve = lcutNerve := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change lcutFunctor.map (σ.map' i (i + 1)) =
    𝟙 _ ≫ lcutFunctor.map (σ.map' i (i + 1)) ≫ 𝟙 _
  simp

/-- `n`-simplex of the right-tensored ambient simplicial set `ℳ̄` (dual of HA Notation 4.2.2.17). -/
structure RCircAmbientSimplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (n : SimplexCategory) where
  base : (stdSimplex.obj n : SSet.{u}) ⟶ deltaOpNerve.{u}
  hom : (stdSimplex.obj n : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ M_tens
  over_rgamma : hom ≫ q_M = (base ▷ (Δ[1] : SSet.{u})) ≫ rGammaNerve

theorem RCircAmbientSimplex.ext {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {n : SimplexCategory} {x y : RCircAmbientSimplex q_M n}
    (hb : x.base = y.base) (hh : x.hom = y.hom) : x = y := by
  cases x; cases y; subst hb hh; rfl

noncomputable abbrev rCircAmbient {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) : SSet.{u} where
  obj n := RCircAmbientSimplex q_M n.unop
  map {m n} s := ↾fun x ↦
    { base := stdSimplex.map s.unop ≫ x.base
      hom := (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom
      over_rgamma := by
        rw [Category.assoc, x.over_rgamma, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight] }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ RCircAmbientSimplex.ext (by simp) (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    RCircAmbientSimplex.ext (by simp) (by
      change (stdSimplex.map (f ≫ g).unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom =
        (stdSimplex.map g.unop ▷ (Δ[1] : SSet.{u})) ≫
          (stdSimplex.map f.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- Full simplicial subset `ℳ^⊛ ⊆ ℳ̄` for a right-tensored ∞-category `q_M : M_tens ⟶ N(RM^⊗)`. -/
noncomputable def rCircSubcomplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    (rCircAmbient q_M).Subcomplex where
  obj n := { x | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    IsInertEdge (q_M ≫ rmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.hom) }
  map s x hx v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫
        (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) =
        lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (v ≫ stdSimplex.map s.unop))
          (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change IsInertEdge (q_M ≫ rmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫
        (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom)
    rw [← Category.assoc, hlift]
    exact hx (v ≫ stdSimplex.map s.unop)

/-- The simplicial set `ℳ^⊛` for a right-tensored ∞-category. -/
noncomputable abbrev rCircObj {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) : SSet.{u} :=
  (rCircSubcomplex q_M : SSet.{u})

noncomputable def rCircAmbientToBase {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircAmbient q_M ⟶ pullback q_M (cutNerve ≫ inclAssocRM) :=
  pullback.lift
    { app n := match n with
        | op k => ↾fun (x : RCircAmbientSimplex q_M k) ↦
          SSet.yonedaEquiv
            (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫ x.hom)
      naturality m n s := by
        cases m with | op m =>
        cases n with | op n =>
        let f : n ⟶ m := s.unop
        have hs : s = f.op := rfl
        rw [hs]
        refine ConcreteCategory.hom_ext _ _ fun (x : RCircAmbientSimplex q_M m) ↦ ?_
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
            (stdSimplex.map f ▷ (Δ[1] : SSet.{u})) ≫ x.hom) =
          M_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫ x.hom))
        rw [SSet.yonedaEquiv_naturality]
        congr 1 }
    { app n := match n with
        | op k => ↾fun (x : RCircAmbientSimplex q_M k) ↦ SSet.yonedaEquiv x.base
      naturality m n s := by
        cases m with | op m =>
        cases n with | op n =>
        exact ConcreteCategory.hom_ext _ _ fun (x : RCircAmbientSimplex q_M m) ↦
          (SSet.yonedaEquiv_naturality _ _).symm }
    (by
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      cases n with | op k =>
      change q_M.app (op k) (SSet.yonedaEquiv
          (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫ x.hom)) =
        (cutNerve ≫ inclAssocRM).app (op k) (SSet.yonedaEquiv x.base)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [Category.assoc, x.over_rgamma, ← Category.assoc]
      have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫
          (x.base ▷ (Δ[1] : SSet.{u})) =
          x.base ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd]
          exact (SSet.comp_const _ _).symm
      rw [hfac, Category.assoc, rGammaNerve_at_one])

/-- Canonical projection `ℳ^⊛ ⟶ (ℳ^⊗ ×_{RM^⊗} Assoc^⊗)^⊛`. -/
noncomputable def rCircToCCirc {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircObj q_M ⟶ cCircObj (pullback.snd q_M inclAssocRM) :=
  (rCircSubcomplex q_M).ι ≫ rCircAmbientToBase q_M ≫
    pullback.lift
      (pullback.lift (pullback.fst q_M (cutNerve ≫ inclAssocRM))
        (pullback.snd q_M (cutNerve ≫ inclAssocRM) ≫ cutNerve)
        (by rw [pullback.condition, Category.assoc]))
      (pullback.snd q_M (cutNerve ≫ inclAssocRM))
      (by simp)

/-- Evaluation of `ℳ^⊛` at vertex `0 ∈ Δ¹`, landing in `ℳ^⊗` over `RCut`. -/
noncomputable def rCircAtZero {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircObj q_M ⟶ M_tens where
  app n := match n with
    | op k => ↾fun x ↦
      SSet.yonedaEquiv
        (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫ x.1.hom)
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
        (stdSimplex.map f ▷ (Δ[1] : SSet.{u})) ≫ x.1.hom) =
      M_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫ x.1.hom))
    rw [SSet.yonedaEquiv_naturality]
    congr 1

/-- Evaluation of `𝒩^⊛` at vertex `0 ∈ Δ¹`, landing in `𝒩^⊗` over `LCut`. -/
noncomputable def mCircAtZero {N_tens : SSet.{u}} (q_N : N_tens ⟶ lmNerve.{u}) :
    mCircObj q_N ⟶ N_tens where
  app n := match n with
    | op k => ↾fun x ↦
      SSet.yonedaEquiv
        (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫ x.1.hom)
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
        (stdSimplex.map f ▷ (Δ[1] : SSet.{u})) ≫ x.1.hom) =
      N_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫ x.1.hom))
    rw [SSet.yonedaEquiv_naturality]
    congr 1

theorem rCircToCCirc_comp_proj {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircToCCirc q_M ≫ cCircProj (pullback.snd q_M inclAssocRM) =
      { app := fun n ↦ match n with | op k => ↾fun x ↦ SSet.yonedaEquiv x.1.base
        naturality := fun m n s ↦ by
          cases m with | op m =>
          cases n with | op n =>
          exact ConcreteCategory.hom_ext _ _ fun x ↦ (SSet.yonedaEquiv_naturality _ _).symm } := by
  dsimp only [rCircToCCirc, cCircProj]
  rw [Category.assoc, Category.assoc, pullback.lift_snd, rCircAmbientToBase, pullback.lift_snd]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  rfl

theorem mCircToCCirc_comp_proj {N_tens : SSet.{u}} (q_N : N_tens ⟶ lmNerve.{u}) :
    mCircToCCirc q_N ≫ cCircProj (pullback.snd q_N inclAssocLM) =
      { app := fun n ↦ match n with | op k => ↾fun x ↦ SSet.yonedaEquiv x.1.base
        naturality := fun m n s ↦ by
          cases m with | op m =>
          cases n with | op n =>
          exact ConcreteCategory.hom_ext _ _ fun x ↦ (SSet.yonedaEquiv_naturality _ _).symm } := by
  dsimp only [mCircToCCirc, cCircProj]
  rw [Category.assoc, Category.assoc, pullback.lift_snd, mCircAmbientToBase, pullback.lift_snd]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  rfl

theorem rCircAtZero_comp {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircAtZero q_M ≫ q_M = rCircToCCirc q_M ≫ cCircProj (pullback.snd q_M inclAssocRM) ≫ rcutNerve := by
  rw [← Category.assoc, rCircToCCirc_comp_proj]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change q_M.app (op k) (SSet.yonedaEquiv
      (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫ x.1.hom)) =
    rcutNerve.app (op k) (SSet.yonedaEquiv x.1.base)
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  congr 1
  rw [Category.assoc, x.1.over_rgamma, ← Category.assoc]
  have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫
      (x.1.base ▷ (Δ[1] : SSet.{u})) =
      x.1.base ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
      exact (SSet.comp_const _ _).symm
  rw [hfac, Category.assoc, rGammaNerve_at_zero]

theorem mCircAtZero_comp {N_tens : SSet.{u}} (q_N : N_tens ⟶ lmNerve.{u}) :
    mCircAtZero q_N ≫ q_N = mCircToCCirc q_N ≫ cCircProj (pullback.snd q_N inclAssocLM) ≫ lcutNerve := by
  rw [← Category.assoc, mCircToCCirc_comp_proj]
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  cases n with | op k =>
  change q_N.app (op k) (SSet.yonedaEquiv
      (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫ x.1.hom)) =
    lcutNerve.app (op k) (SSet.yonedaEquiv x.1.base)
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  congr 1
  rw [Category.assoc, x.1.over_gamma, ← Category.assoc]
  have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫
      (x.1.base ▷ (Δ[1] : SSet.{u})) =
      x.1.base ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
      exact (SSet.comp_const _ _).symm
  rw [hfac, Category.assoc, gammaNerve_at_zero]

/-- Functoriality of `𝒞^⊛` for a map over `N(Assoc^⊗)`. -/
noncomputable def cCircMap {C₁ C₂ : SSet.{u}} {p₁ : C₁ ⟶ assocNerve.{u}}
    {p₂ : C₂ ⟶ assocNerve.{u}} (π : C₁ ⟶ C₂) (hπ : π ≫ p₂ = p₁) :
    cCircObj p₁ ⟶ cCircObj p₂ :=
  pullback.lift (pullback.fst p₁ cutNerve ≫ π) (pullback.snd p₁ cutNerve)
    (by rw [Category.assoc, hπ, pullback.condition])

theorem cCircMap_comp_proj {C₁ C₂ : SSet.{u}} {p₁ : C₁ ⟶ assocNerve.{u}}
    {p₂ : C₂ ⟶ assocNerve.{u}} (π : C₁ ⟶ C₂) (hπ : π ≫ p₂ = p₁) :
    cCircMap π hπ ≫ cCircProj p₂ = cCircProj p₁ :=
  pullback.lift_snd _ _ _

/-- Trivial Kan fibration (right lifting property against all boundary inclusions `∂Δ[n] ↪ Δ[n]`). -/
def IsTrivialKanFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p

/-! ### The fiber product `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op` and its fibers `ℳ × 𝒞^n × 𝒩` -/

/-- Projection `ℳ^⊛ ⟶ 𝒞^⊛` induced by `π_M : ℳ^⊗ ×_{RM^⊗} Assoc^⊗ ⟶ 𝒞^⊗`. -/
noncomputable def rCircToCCircVia {C_tens M_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM) :
    rCircObj q_M ⟶ cCircObj p_C :=
  rCircToCCirc q_M ≫ cCircMap π_M hπ_M

/-- Projection `𝒩^⊛ ⟶ 𝒞^⊛` induced by `π_N : 𝒩^⊗ ×_{LM^⊗} Assoc^⊗ ⟶ 𝒞^⊗`. -/
noncomputable def mCircToCCircVia {C_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) :
    mCircObj q_N ⟶ cCircObj p_C :=
  mCircToCCirc q_N ≫ cCircMap π_N hπ_N

/-- Total simplicial set `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛`. -/
noncomputable abbrev barTotal {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) : SSet.{u} :=
  pullback (rCircToCCircVia q_M π_M hπ_M) (mCircToCCircVia q_N π_N hπ_N)

/-- Canonical projection `q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ N(Δ)^op`. -/
noncomputable def barProj {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) :
    barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶ deltaOpNerve.{u} :=
  pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M ≫ cCircProj p_C

/-- Vertex `[n]` of `N(Δ)^op`. -/
noncomputable abbrev deltaOpVertex (n : ℕ) : deltaOpNerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌))

/-- The `(n + 2)`-tuple of ∞-categories `(ℳ, 𝒞, ..., 𝒞, 𝒩)` indexing `q⁻¹{[n]} ≃ ℳ × 𝒞^n × 𝒩`. -/
abbrev barFactors (M C N : SSet.{u}) (n : ℕ) : ULift.{u} (Fin (n + 2)) → SSet.{u} :=
  fun i ↦ if i.down.1 = 0 then M else if i.down.1 = n + 1 then N else C

/-- Coordinate slice `X i₀ ⟶ ∏ᶜ X` fixing all other coordinates at vertices `x j`. -/
noncomputable def coordSliceSmall {I : Type u} (X : I → SSet.{u}) (i₀ : I)
    (x : ∀ i : I, (X i) _⦋0⦌) : X i₀ ⟶ ∏ᶜ X := by
  classical
  exact Limits.Pi.lift fun i ↦
    if h : i = i₀ then eqToHom (congrArg X h.symm)
    else SSet.const (x i)

/-- A functor `F : ∏ᶜ X ⟶ E` preserves `𝒦`-indexed colimits separately in each variable. -/
def PreservesColimitsSeparatelyInFactors (𝒦 : ObjectProperty SSet.{u}) {I : Type u}
    {X : I → SSet.{u}} {E : SSet.{u}} (F : (∏ᶜ X) ⟶ E) : Prop :=
  ∀ (i₀ : I) (x : ∀ i : I, (X i) _⦋0⦌),
    PreservesColimitsIndexedBy 𝒦 (coordSliceSmall X i₀ x ≫ F)

/-- Inert projection `ρ^0 : RCut([n]) ⟶ m_R` in `RM^⊗`. -/
def rcutModProj (n : ℕ) : rcutObj.{u} ⦋n⦌ ⟶ RMOperators.modObj.{u} :=
  ⟨(ρFin (FinitePointed.obj (n + 1)) ⟨0⟩, fun a b ↦ a = ⟨0⟩ ∧ b = ⟨0⟩),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = ⟨0⟩ := by by_contra hne; simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = ⟨0⟩ := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = ⟨0⟩ := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩,
    fun _ ↦ ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
      ⟨⟨0⟩, by simp only [ρFin, ↓reduceIte]; exact congrArg some (ULift.ext (Subsingleton.elim _ _)),
       rfl,
       fun a ha _ ↦ by by_contra hne; simp [ρFin, hne] at ha,
       fun a ha ↦ ⟨rfl, by by_contra hne; simp [ρFin, hne] at ha⟩⟩⟩⟩

/-- Inert projection `ρ^n : LCut([n]) ⟶ m_L` in `LM^⊗`. -/
def lcutModProj (n : ℕ) : lcutObj.{u} ⦋n⦌ ⟶ LMOperators.modObj.{u} :=
  ⟨(ρFin (FinitePointed.obj (n + 1)) ⟨Fin.last n⟩, fun a b ↦ a = ⟨Fin.last n⟩ ∧ b = ⟨Fin.last n⟩),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = ⟨Fin.last n⟩ := by by_contra hne; simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = ⟨Fin.last n⟩ := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = ⟨Fin.last n⟩ := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩,
    fun _ ↦ ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
      ⟨⟨Fin.last n⟩,
       by simp only [ρFin, ↓reduceIte]; exact congrArg some (ULift.ext (Subsingleton.elim _ _)),
       by simp,
       fun a ha _ ↦ by by_contra hne; simp [ρFin, hne] at ha,
       fun a ha ↦ ⟨by by_contra hne; simp [ρFin, hne] at ha, rfl⟩⟩⟩⟩

/-- Inert projection `ρ^j : Cut([n]) ⟶ ⟨1⟩` in `Assoc^⊗`. -/
def cutFactorProj (n : ℕ) (j : ULift.{u} (Fin n)) :
    AssocOperators.of (FinitePointed.obj n) ⟶ AssocOperators.of (FinitePointed.obj 1) :=
  ⟨(ρFin (FinitePointed.obj n) j, fun a b ↦ a = j ∧ b = j),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = j := by by_contra hne; simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = j := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = j := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩⟩

/-- Canonical map `q⁻¹{[n]} ⟶ (ℳ^⊗)_{RCut([n])}`. -/
noncomputable def barFiberToRCut {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n) ⟶
      strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ rCircAtZero q_M)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, Category.assoc, rCircAtZero_comp, ← Category.assoc (rCircToCCirc q_M),
        ← cCircMap_comp_proj π_M hπ_M]
      change pullback.fst _ _ ≫ barProj q_M π_M hπ_M q_N π_N hπ_N ≫ rcutNerve = _
      rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp]
      exact congrArg (_ ≫ SSet.const ·) (ComposableArrows.ext₀ rfl))

/-- Canonical map `q⁻¹{[n]} ⟶ (𝒞^⊗)_{⟨n⟩}`. -/
noncomputable def barFiberToCut {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n) ⟶
      strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ rCircToCCircVia q_M π_M hπ_M ≫ pullback.fst p_C cutNerve)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition]
      change pullback.fst _ _ ≫ barProj q_M π_M hπ_M q_N π_N hπ_N ≫ cutNerve = _
      rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp]
      exact congrArg (_ ≫ SSet.const ·) (ComposableArrows.ext₀ rfl))

/-- Canonical map `q⁻¹{[n]} ⟶ (𝒩^⊗)_{LCut([n])}`. -/
noncomputable def barFiberToLCut {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ) :
    strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n) ⟶
      strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.snd _ _ ≫ mCircAtZero q_N)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, Category.assoc, mCircAtZero_comp, ← Category.assoc (mCircToCCirc q_N),
        ← cCircMap_comp_proj π_N hπ_N]
      have hproj : pullback.snd (rCircToCCircVia q_M π_M hπ_M) (mCircToCCircVia q_N π_N hπ_N) ≫
          (mCircToCCirc q_N ≫ cCircMap π_N hπ_N ≫ cCircProj p_C) =
          barProj q_M π_M hπ_M q_N π_N hπ_N := by
        dsimp only [barProj]
        rw [← Category.assoc, ← Category.assoc]
        calc (pullback.snd (rCircToCCircVia q_M π_M hπ_M) (mCircToCCircVia q_N π_N hπ_N) ≫
              mCircToCCirc q_N ≫ cCircMap π_N hπ_N) ≫ cCircProj p_C
            = (pullback.snd (rCircToCCircVia q_M π_M hπ_M) (mCircToCCircVia q_N π_N hπ_N) ≫
                mCircToCCircVia q_N π_N hπ_N) ≫ cCircProj p_C := by
              simp only [mCircToCCircVia, Category.assoc]
          _ = (pullback.fst (rCircToCCircVia q_M π_M hπ_M) (mCircToCCircVia q_N π_N hπ_N) ≫
                rCircToCCircVia q_M π_M hπ_M) ≫ cCircProj p_C := by
              rw [pullback.condition]
          _ = _ := Category.assoc _ _ _
      calc pullback.fst _ _ ≫ pullback.snd _ _ ≫
            (mCircToCCirc q_N ≫ cCircMap π_N hπ_N ≫ cCircProj p_C) ≫ lcutNerve
          = (pullback.fst _ _ ≫ (pullback.snd _ _ ≫
              (mCircToCCirc q_N ≫ cCircMap π_N hπ_N ≫ cCircProj p_C))) ≫ lcutNerve := by
            simp only [Category.assoc]
        _ = (pullback.fst _ _ ≫ barProj q_M π_M hπ_M q_N π_N hπ_N) ≫ lcutNerve := by rw [hproj]
        _ = (pullback.snd _ _ ≫ SSet.const (deltaOpVertex n)) ≫ lcutNerve := by rw [pullback.condition]
        _ = pullback.snd _ _ ≫ SSet.const (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) := by
            rw [Category.assoc, SSet.const_comp]
            exact congrArg (_ ≫ SSet.const ·) (ComposableArrows.ext₀ rfl))

/-- `e_n : ∏ (ℳ, 𝒞^n, 𝒩) ⟶ q⁻¹{[n]}` is a canonical fiber decomposition when it is a categorical
equivalence compatible with the `(n + 2)` inert projections to `ℳ`, `𝒞`, ..., `𝒞`, `𝒩`. -/
def IsBarFiberDecomposition {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (n : ℕ)
    (e_n : (∏ᶜ barFactors
        (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
        (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
        (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n) ⟶
      strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n)) : Prop :=
  let M := strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)
  let C := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
  let N := strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)
  IsCategoricalEquivalence e_n ∧
  (∀ fM : strictFiber q_M (ComposableArrows.mk₀ (rcutObj ⦋n⦌)) ⟶ M,
    IsEdgeTransport q_M (nerve.edgeMk (rcutModProj n)) fM →
    AreHomotopic (e_n ≫ barFiberToRCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fM)
      (Limits.Pi.π (barFactors M C N n) ⟨0⟩)) ∧
  (∀ (j : Fin n) (fC : strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj n))) ⟶ C),
    IsEdgeTransport p_C (nerve.edgeMk (cutFactorProj n ⟨j⟩)) fC →
    AreHomotopic (e_n ≫ barFiberToCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fC)
      (Limits.Pi.π (barFactors M C N n) ⟨⟨j.1 + 1, by omega⟩⟩ ≫
        eqToHom (by simp [barFactors]; exact fun h ↦ absurd h (Nat.ne_of_lt j.2)))) ∧
  (∀ fN : strictFiber q_N (ComposableArrows.mk₀ (lcutObj ⦋n⦌)) ⟶ N,
    IsEdgeTransport q_N (nerve.edgeMk (lcutModProj n)) fN →
    AreHomotopic (e_n ≫ barFiberToLCut q_M π_M hπ_M q_N π_N hπ_N n ≫ fN)
      (Limits.Pi.π (barFactors M C N n) ⟨Fin.last (n + 1)⟩ ≫
        eqToHom (by simp [barFactors])))

/-! ### Functor simplicial sets and full subcategories -/

/-- The functor simplicial set `Fun(A, E)` with `n`-simplices `Δ[n] ⊗ A ⟶ E`. -/
noncomputable abbrev functorSSet (A E : SSet.{u}) : SSet.{u} where
  obj n := (stdSimplex.obj n.unop : SSet.{u}) ⊗ A ⟶ E
  map {m n} s := ↾fun F ↦ (stdSimplex.map s.unop ▷ A) ≫ F
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun F ↦ by
    change (stdSimplex.map (f ≫ g).unop ▷ A) ≫ F =
      (stdSimplex.map g.unop ▷ A) ≫ (stdSimplex.map f.unop ▷ A) ≫ F
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
    rfl

/-- Functor `A ⟶ E` associated to a vertex `v : Δ[0] ⟶ Δ[n]` of an `n`-simplex of `Fun(A, E)`. -/
noncomputable abbrev evalFunctorVertex {A E : SSet.{u}} {n : SimplexCategory}
    (F : (stdSimplex.obj n : SSet.{u}) ⊗ A ⟶ E)
    (v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n) : A ⟶ E :=
  lift (stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) ≫ F

/-- Precomposition `μ^* : Fun(Y, E) ⟶ Fun(X, E)`. -/
noncomputable def precompFun {X Y : SSet.{u}} (μ : X ⟶ Y) (E : SSet.{u}) :
    functorSSet Y E ⟶ functorSSet X E where
  app n := ↾fun F ↦ (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ μ) ≫ F
  naturality _ _ s := ConcreteCategory.hom_ext _ _ fun F ↦ by
    change (𝟙 _ ⊗ₘ μ) ≫ (stdSimplex.map s.unop ▷ Y) ≫ F =
      (stdSimplex.map s.unop ▷ X) ≫ (𝟙 _ ⊗ₘ μ) ≫ F
    rw [← Category.assoc, ← Category.assoc]
    congr 1

/-- Full simplicial subset `Fun^𝒦(A, E) ⊆ Fun(A, E)` spanned by `𝒦`-colimit-preserving functors. -/
noncomputable def funColimSubcomplex (𝒦 : ObjectProperty SSet.{u}) (A E : SSet.{u}) :
    (functorSSet A E).Subcomplex where
  obj n := { F | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    PreservesColimitsIndexedBy 𝒦 (evalFunctorVertex F v) }
  map s F hF v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) ≫
        (stdSimplex.map s.unop ▷ A) =
        lift (stdSimplex.isTerminalObj₀.from A ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change PreservesColimitsIndexedBy 𝒦
      (lift (stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) ≫ (stdSimplex.map s.unop ▷ A) ≫ F)
    rw [← Category.assoc, hlift]
    exact hF (v ≫ stdSimplex.map s.unop)

/-- Full simplicial subset of `Fun(A, E)` spanned by functors whose composition with
`e : (∏ᶜ X) ⟶ A` preserves `𝒦`-indexed colimits separately in each variable. -/
noncomputable def funSepColimSubcomplex (𝒦 : ObjectProperty SSet.{u}) {I : Type u}
    {X : I → SSet.{u}} {A : SSet.{u}} (e : (∏ᶜ X) ⟶ A) (E : SSet.{u}) :
    (functorSSet A E).Subcomplex where
  obj n := { F | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    PreservesColimitsSeparatelyInFactors 𝒦 (e ≫ evalFunctorVertex F v) }
  map s F hF v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) ≫
        (stdSimplex.map s.unop ▷ A) =
        lift (stdSimplex.isTerminalObj₀.from A ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change PreservesColimitsSeparatelyInFactors 𝒦
      (e ≫ lift (stdSimplex.isTerminalObj₀.from A ≫ v) (𝟙 A) ≫ (stdSimplex.map s.unop ▷ A) ≫ F)
    rw [← Category.assoc (lift _ _), hlift]
    exact hF (v ≫ stdSimplex.map s.unop)

/-- The target full simplicial subset of `Fun(ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛, ℰ)` in HA Lemma 4.8.4.3, spanned
by functors satisfying conditions (i) and (ii). -/
noncomputable def funBarTargetSubcomplex (𝒦 : ObjectProperty SSet.{u})
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) (E : SSet.{u}) :
    (functorSSet (barTotal q_M π_M hπ_M q_N π_N hπ_N) E).Subcomplex where
  obj n :=
    let X := barTotal q_M π_M hπ_M q_N π_N hπ_N
    let q := barProj q_M π_M hπ_M q_N π_N hπ_N
    { F | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
      let Fv := evalFunctorVertex F v
      (∀ e : (Δ[1] : SSet.{u}) ⟶ X,
        HigherToposTheory.IsCocartesianEdge q e → IsEquivalenceEdge (e ≫ Fv)) ∧
      (∀ (k : ℕ)
        (e_k : (∏ᶜ barFactors
          (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
          (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
          (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) k) ⟶
          strictFiber q (deltaOpVertex k)),
        IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N k e_k →
        PreservesColimitsSeparatelyInFactors 𝒦 (e_k ≫ pullback.fst _ _ ≫ Fv)) }
  map s F hF v := by
    let X := barTotal q_M π_M hπ_M q_N π_N hπ_N
    have hlift : lift (stdSimplex.isTerminalObj₀.from X ≫ v) (𝟙 X) ≫
        (stdSimplex.map s.unop ▷ X) =
        lift (stdSimplex.isTerminalObj₀.from X ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hEq : evalFunctorVertex ((stdSimplex.map s.unop ▷ X) ≫ F) v =
        evalFunctorVertex F (v ≫ stdSimplex.map s.unop) := by
      change lift (stdSimplex.isTerminalObj₀.from X ≫ v) (𝟙 X) ≫
        (stdSimplex.map s.unop ▷ X) ≫ F = _
      rw [← Category.assoc, hlift]
    change (∀ e, _ → IsEquivalenceEdge (e ≫ evalFunctorVertex ((stdSimplex.map s.unop ▷ X) ≫ F) v)) ∧
      (∀ k e_k, _ → PreservesColimitsSeparatelyInFactors 𝒦
        (e_k ≫ pullback.fst _ _ ≫ evalFunctorVertex ((stdSimplex.map s.unop ▷ X) ≫ F) v))
    rw [hEq]
    exact hF (v ≫ stdSimplex.map s.unop)

/-! ### `Bar^∅_𝒞(ℳ, 𝒩)_• → Bar^𝒦_𝒞(ℳ, 𝒩)_•`, colimit `ℳ ⊗_𝒞 𝒩`, and `μ` -/

/-- Canonical edge `Δ[1] ⟶ catInfinity` obtained by evaluating a homotopy `θ : S ⊗ Δ[1] ⟶ catInfinity`
at a vertex `s : S _⦋0⦌`. -/
noncomputable def homotopyVertexEdge {S : SSet.{u + 1}} {f g : S ⟶ catInfinity.{u}}
    (θ : SSet.Homotopy f g) (s : S _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
  lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ θ.h

/-- Canonical cone edge `Δ[1] ⟶ simplicialRightCone S` from a vertex `s : S _⦋0⦌` to the cone point. -/
noncomputable def rightConeLegEdge {S : SSet.{u + 1}} (s : S _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone S :=
  lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const s) ≫ coneCylinderCollapse S

/-- Lifted vertex `[n]` of `ulift(N(Δ)^op)`. -/
noncomputable abbrev uliftDeltaOpVertex (n : ℕ) :
    ((SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u}) _⦋0⦌ :=
  ULift.up (deltaOpVertex n)

/-- Bundled data for the Bar comparison `θ : Bar^∅_𝒞(ℳ, 𝒩)_• → Bar^𝒦_𝒞(ℳ, 𝒩)_•`, the colimit
`ℳ ⊗_𝒞 𝒩` in `Cat_∞(𝒦)`, and the induced universal functor `μ : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ ℳ ⊗_𝒞 𝒩`. -/
structure BarComparisonDatum (𝒦 : ObjectProperty SSet.{u})
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM) where
  /-- Classifier `χ = Bar^∅_𝒞(ℳ, 𝒩)_• : N(Δ)^op ⟶ Cat_∞` of `q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op`. -/
  chi : (SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u} ⟶ catInfinity.{u}
  /-- Simplicial object `Bar^𝒦_𝒞(ℳ, 𝒩)_• : N(Δ)^op ⟶ Cat_∞(𝒦)`. -/
  barK : (SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u} ⟶ catInfinityColimit.{u} 𝒦
  /-- Natural transformation `θ : Bar^∅_𝒞(ℳ, 𝒩)_• ⟶ Bar^𝒦_𝒞(ℳ, 𝒩)_•` in `Cat_∞`. -/
  theta : SSet.Homotopy chi (barK ≫ catInfinityColimitToCatInfinity 𝒦)
  /-- Colimit cocone for `Bar^𝒦_𝒞(ℳ, 𝒩)_•` in `Cat_∞(𝒦)`, whose cone point is `ℳ ⊗_𝒞 𝒩`. -/
  colimBarK : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u}) ⟶
    catInfinityColimit.{u} 𝒦
  /-- Homotopy of cocones composing `θ` with `colimBarK ≫ ι_𝒦`. -/
  coneHomotopy : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u}) ⊗
    (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}
  /-- CoCartesian fibration over `N(Δ)^op ⋆ Δ⁰` classifying the composite cocone on `χ`. -/
  X_cone : SSet.{u}
  [qcat_X_cone : X_cone.Quasicategory]
  q_cone : X_cone ⟶ simplicialRightCone deltaOpNerve.{u}
  /-- Identification of `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛` with the base restriction of `X_cone`. -/
  e_X : barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶
    pullback q_cone (simplicialRightConeDiagram.app deltaOpNerve.{u})
  /-- Identification of the cone point `ℳ ⊗_𝒞 𝒩` with the cone-point fiber of `X_cone`. -/
  e_T : (catInfinity.vertexEquiv ((catInfinityColimitToCatInfinity 𝒦).app (op ⦋0⦌)
      (colimBarK.app (op ⦋0⦌) (simplicialRightConeVertex _)))).1 ⟶
    strictFiber q_cone (simplicialRightConeVertex deltaOpNerve.{u})
  /-- Fiber classification equivalences `q⁻¹{[n]} ≃ Bar^∅_n`. -/
  fiberEquiv : ∀ n : ℕ,
    strictFiber (barProj q_M π_M hπ_M q_N π_N hπ_N) (deltaOpVertex n) ⟶
      (catInfinityEdgeSource (homotopyVertexEdge theta (uliftDeltaOpVertex n))).1
  /-- The induced universal map `μ : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ ℳ ⊗_𝒞 𝒩`. -/
  mu : barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶
    (catInfinity.vertexEquiv ((catInfinityColimitToCatInfinity 𝒦).app (op ⦋0⦌)
      (colimBarK.app (op ⦋0⦌) (simplicialRightConeVertex _)))).1
  /-- CoCartesian pushforward cylinder realizing `μ` inside `X_cone`. -/
  pushforward : (Δ[1] : SSet.{u}) ⊗ barTotal q_M π_M hπ_M q_N π_N hπ_N ⟶ X_cone

/-- The relative tensor product `ℳ ⊗_𝒞 𝒩` (as a small quasicategory) extracted from a
`BarComparisonDatum`. -/
noncomputable abbrev BarComparisonDatum.tensorObj {𝒦 : ObjectProperty SSet.{u}}
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {q_M : M_tens ⟶ rmNerve.{u}} {π_M : pullback q_M inclAssocRM ⟶ C_tens}
    {hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM}
    {q_N : N_tens ⟶ lmNerve.{u}} {π_N : pullback q_N inclAssocLM ⟶ C_tens}
    {hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM}
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N) : SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv ((catInfinityColimitToCatInfinity 𝒦).app (op ⦋0⦌)
    (D.colimBarK.app (op ⦋0⦌) (simplicialRightConeVertex _)))

/-- Predicate asserting that a `BarComparisonDatum` faithfully realizes `Bar^∅ → Bar^𝒦`
(satisfying universal property `(*)` of HA p. 733), its colimit `ℳ ⊗_𝒞 𝒩` in `Cat_∞(𝒦)`, and the
induced functor `μ : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ ℳ ⊗_𝒞 𝒩`. -/
def IsBarComparisonDatum (𝒦 : ObjectProperty SSet.{u})
    {C_tens M_tens N_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    (q_M : M_tens ⟶ rmNerve.{u}) (π_M : pullback q_M inclAssocRM ⟶ C_tens)
    (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM)
    (q_N : N_tens ⟶ lmNerve.{u}) (π_N : pullback q_N inclAssocLM ⟶ C_tens)
    (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM)
    (D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N) : Prop :=
  let X := barTotal q_M π_M hπ_M q_N π_N hπ_N
  let q := barProj q_M π_M hπ_M q_N π_N hπ_N
  let S_up := (SSet.uliftFunctor.{u + 1, u}).obj deltaOpNerve.{u}
  let coneZero : simplicialRightCone S_up ⟶ catInfinity.{u} :=
    lift (𝟙 (simplicialRightCone S_up)) (SSet.const deltaOneVertex0) ≫ D.coneHomotopy
  let coneOne : simplicialRightCone S_up ⟶ catInfinity.{u} :=
    lift (𝟙 (simplicialRightCone S_up)) (SSet.const deltaOneVertex1) ≫ D.coneHomotopy
  -- 1. `χ` classifies `q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ ⟶ N(Δ)^op`.
  ClassifiesCocartesianFibration q D.chi ∧
  -- 2. `colimBarK` is a colimit diagram extending `Bar^𝒦` in `Cat_∞(𝒦)`.
  simplicialRightConeDiagram.app S_up ≫ D.colimBarK = D.barK ∧
  IsColimitDiagram D.colimBarK ∧
  -- 3. `θ` satisfies universal property `(*)` (HA p. 733) at every degree `n ≥ 0`.
  (∀ n : ℕ, IsCategoricalEquivalence (D.fiberEquiv n)) ∧
  (∀ (n : ℕ)
    (e_n : (∏ᶜ barFactors
      (strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj))
      (strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))))
      (strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)) n) ⟶
      strictFiber q (deltaOpVertex n)),
    IsBarFiberDecomposition q_M π_M hπ_M q_N π_N hπ_N n e_n →
    ∀ (E : SSet.{u}) [E.Quasicategory], AdmitsColimitsIndexedBy 𝒦 E →
      let θn := catInfinityEdgeFunctor (homotopyVertexEdge D.theta (uliftDeltaOpVertex n))
      ∃ φ : (funColimSubcomplex 𝒦 _ E : SSet.{u}) ⟶
          (funSepColimSubcomplex 𝒦 (e_n ≫ D.fiberEquiv n) E : SSet.{u}),
        φ ≫ (funSepColimSubcomplex 𝒦 (e_n ≫ D.fiberEquiv n) E).ι =
          (funColimSubcomplex 𝒦 _ E).ι ≫ precompFun θn E ∧
        IsCategoricalEquivalence φ) ∧
  -- 4. `coneHomotopy` composes `θ` with `colimBarK ≫ ι_𝒦` keeping the cone point constant.
  (simplicialRightConeDiagram.app S_up ▷ (Δ[1] : SSet.{u + 1})) ≫ D.coneHomotopy = D.theta.h ∧
  coneOne = D.colimBarK ≫ catInfinityColimitToCatInfinity 𝒦 ∧
  (simplicialRightConePoint.app S_up ▷ (Δ[1] : SSet.{u + 1})) ≫ D.coneHomotopy =
    SSet.const ((catInfinityColimitToCatInfinity 𝒦).app (op ⦋0⦌)
      (D.colimBarK.app (op ⦋0⦌) (simplicialRightConeVertex S_up))) ∧
  -- 5. `q_cone` is classified by `coneZero` and `pushforward` realizes `μ : X ⟶ ℳ ⊗_𝒞 𝒩`.
  ClassifiesCocartesianFibration D.q_cone
    ((uliftRightConeIso.{u, u + 1} deltaOpNerve.{u}).hom ≫ coneZero) ∧
  D.e_X ≫ pullback.snd D.q_cone (simplicialRightConeDiagram.app deltaOpNerve.{u}) = q ∧
  IsCategoricalEquivalence D.e_X ∧
  IsCategoricalEquivalence D.e_T ∧
  D.pushforward ≫ D.q_cone = (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ q) ≫ coneCylinderCollapse deltaOpNerve.{u} ∧
  lift (SSet.const deltaOneVertex0) (𝟙 X) ≫ D.pushforward = D.e_X ≫ pullback.fst _ _ ∧
  lift (SSet.const deltaOneVertex1) (𝟙 X) ≫ D.pushforward = D.mu ≫ D.e_T ≫ pullback.fst _ _ ∧
  (∀ x : X _⦋0⦌,
    HigherToposTheory.IsCocartesianEdge D.q_cone
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ D.pushforward)) ∧
  -- 6. Compatibility of `fiberEquiv n` with `θ_n`, `colimBarK`, and `μ`.
  (∀ n : ℕ,
    let leg : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      rightConeLegEdge (uliftDeltaOpVertex n) ≫ D.colimBarK ≫ catInfinityColimitToCatInfinity 𝒦
    let θe : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      homotopyVertexEdge D.theta (uliftDeltaOpVertex n)
    ∃ (hmid : catInfinityEdgeTarget θe = catInfinityEdgeSource leg)
      (htgt : catInfinityEdgeTarget leg = D.tensorObj),
      AreHomotopic
        (D.fiberEquiv n ≫ catInfinityEdgeFunctor θe ≫
          eqToHom (congrArg (fun C : SmallQuasicategory.{u} ↦ C.1) hmid) ≫
          catInfinityEdgeFunctor leg ≫
          eqToHom (congrArg (fun C : SmallQuasicategory.{u} ↦ C.1) htgt))
        (pullback.fst q _ ≫ D.mu))

end Ch04S08S04I003Helpers

namespace HASpec

open Ch04S08S04I003Helpers

/-- Higher Algebra, Lemma 4.8.4.3 (September 18, 2017, printed pp. 733–734). Let `𝒦` be a small
collection of simplicial sets, let `𝒞^⊗` be a monoidal ∞-category, let `ℳ` be an ∞-category
right-tensored over `𝒞`, and let `𝒩` be an ∞-category left-tensored over `𝒞`. Assume that `𝒞`,
`ℳ`, and `𝒩` admit `𝒦`-indexed colimits, and that the tensor product functors `ℳ × 𝒞 → ℳ`,
`𝒞 × 𝒞 → 𝒞`, and `𝒞 × 𝒩 → 𝒩` preserve `𝒦`-indexed colimits separately in each variable. Let
`ℳ^⊛ → 𝒞^⊛ ← 𝒩^⊛` be as in Notation 4.2.2.17. Then for every ∞-category `ℰ` which admits
`𝒦`-indexed colimits, the natural transformation `Bar^∅_𝒞(ℳ, 𝒩)_• → Bar^𝒦_𝒞(ℳ, 𝒩)_•` induces an
equivalence of ∞-categories from the full subcategory of `Fun(ℳ ⊗_𝒞 𝒩, ℰ)` spanned by those
functors which preserve `𝒦`-indexed colimits to the full subcategory of
`Fun(ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛, ℰ)` spanned by those functors `F` with the following properties:
(i) `F` carries `q`-coCartesian morphisms to equivalences in `ℰ`, where
`q : ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op` denotes the canonical projection;
(ii) for each `n ≥ 0`, the functor `ℳ × 𝒞^n × 𝒩 ≃ q⁻¹{[n]} → ℰ` preserves `𝒦`-indexed colimits
separately in each variable.

Both existence of the Bar comparison datum (making the universal quantification non-vacuous) and
the categorical equivalence for every such datum and every `ℰ` admitting `𝒦`-indexed colimits are
asserted. -/
def relativeTensorUniversalProperty : Prop :=
  ∀ (I : Type u) (K : I → SSet.{u}),
    let 𝒦 : ObjectProperty SSet.{u} := fun S ↦ ∃ i, S = K i
    ∀ (C_tens : SSet.{u}) [C_tens.Quasicategory] (p_C : C_tens ⟶ assocNerve.{u}),
      IsOperadCocartesianFibration assocNerveProj p_C →
      ∀ (M_tens : SSet.{u}) [M_tens.Quasicategory] (q_M : M_tens ⟶ rmNerve.{u}),
        IsOperadCocartesianFibration rmNerveProj q_M →
        ∀ (π_M : pullback q_M inclAssocRM ⟶ C_tens)
          (hπ_M : π_M ≫ p_C = pullback.snd q_M inclAssocRM),
          IsTrivialKanFibration π_M →
          ∀ (N_tens : SSet.{u}) [N_tens.Quasicategory] (q_N : N_tens ⟶ lmNerve.{u}),
            IsOperadCocartesianFibration lmNerveProj q_N →
            ∀ (π_N : pullback q_N inclAssocLM ⟶ C_tens)
              (hπ_N : π_N ≫ p_C = pullback.snd q_N inclAssocLM),
              IsTrivialKanFibration π_N →
              let C := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
              let M := strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)
              let N := strictFiber q_N (ComposableArrows.mk₀ LMOperators.modObj)
              let cProjEdges : ∀ _ : ULift.{u} (Fin 2),
                  Edge (X := assocNerve.{u})
                    (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 2)))
                    (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))) :=
                fun i ↦ nerve.edgeMk (cutFactorProj 2 i)
              let cMulEdge :
                  Edge (X := assocNerve.{u})
                    (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 2)))
                    (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1))) :=
                nerve.edgeMk (lmToAssoc.map LMOperators.algMul)
              let rProjEdges : ∀ i : ULift.{u} (Fin 2),
                  Edge (X := rmNerve.{u})
                    (ComposableArrows.mk₀ rmActPair)
                    (ComposableArrows.mk₀ (rmActTarget i)) :=
                fun i ↦ nerve.edgeMk (rmActProj i)
              let rMulEdge :
                  Edge (X := rmNerve.{u})
                    (ComposableArrows.mk₀ rmActPair)
                    (ComposableArrows.mk₀ RMOperators.modObj) :=
                nerve.edgeMk rmActMul
              let lProjEdges : ∀ i : ULift.{u} (Fin 2),
                  Edge (X := lmNerve.{u})
                    (ComposableArrows.mk₀ LMOperators.actPair)
                    (ComposableArrows.mk₀ (LMOperators.actTarget i)) :=
                fun i ↦ nerve.edgeMk (LMOperators.actProj i)
              let lMulEdge :
                  Edge (X := lmNerve.{u})
                    (ComposableArrows.mk₀ LMOperators.actPair)
                    (ComposableArrows.mk₀ LMOperators.modObj) :=
                nerve.edgeMk LMOperators.actMul
              AdmitsColimitsIndexedBy 𝒦 C →
              AdmitsColimitsIndexedBy 𝒦 M →
              AdmitsColimitsIndexedBy 𝒦 N →
              (∀ T_C : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ⟶ C,
                IsTensorFunctor p_C cProjEdges cMulEdge T_C →
                PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_C)) →
              (∀ T_M : (∏ᶜ fun i : ULift.{u} (Fin 2) ↦
                  strictFiber q_M (ComposableArrows.mk₀ (rmActTarget i))) ⟶ M,
                IsTensorFunctor q_M rProjEdges rMulEdge T_M →
                PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_M)) →
              (∀ T_N : (∏ᶜ fun i : ULift.{u} (Fin 2) ↦
                  strictFiber q_N (ComposableArrows.mk₀ (LMOperators.actTarget i))) ⟶ N,
                IsTensorFunctor q_N lProjEdges lMulEdge T_N →
                PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_N)) →
              (∃ D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N,
                IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D) ∧
              (∀ D : BarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N,
                IsBarComparisonDatum 𝒦 q_M π_M hπ_M q_N π_N hπ_N D →
                ∀ (E : SSet.{u}) [E.Quasicategory],
                  AdmitsColimitsIndexedBy 𝒦 E →
                  ∃ θ_E : (funColimSubcomplex 𝒦 D.tensorObj.1 E : SSet.{u}) ⟶
                      (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E : SSet.{u}),
                    θ_E ≫ (funBarTargetSubcomplex 𝒦 q_M π_M hπ_M q_N π_N hπ_N E).ι =
                      (funColimSubcomplex 𝒦 D.tensorObj.1 E).ι ≫ precompFun D.mu E ∧
                    IsCategoricalEquivalence θ_E)

end HASpec
