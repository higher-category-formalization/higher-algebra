module

public import HASpec.Ch04.S08.S04.I001
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Relative Left Adjoint of the Right-Module Forgetful Functor

Formalization of the statement of Higher Algebra, Lemma 4.8.4.10
(September 18, 2017, printed pp. 738–739):
for a monoidal ∞-category `𝒞^⊗` containing an algebra object `A`, with `𝒩 = 𝒞` regarded as
left-tensored over `𝒞`, the forgetful functor `G : RMod_A(𝒞)^⊛ ⟶ 𝒩^⊛` over `𝒞^⊛` admits a left
adjoint `F : 𝒩^⊛ ⟶ RMod_A(𝒞)^⊛` relative to `𝒞^⊛` (HA Definition 7.3.2.2 and Remark 7.3.2.3),
and `F` determines a `𝒞`-linear functor `𝒞 → RMod_A(𝒞)` (characterized by preserving locally
coCartesian edges over `𝒞^⊛`, HA Lemma 4.8.4.12).

Note on source notation (HA September 18, 2017, p. 738): the diagram in Lemma 4.8.4.10 prints
`G^⊗` and `RMod_A^{A_∞}(𝒞)^⊛`, whereas the sentence immediately below refers to `G` and
`RMod_A(𝒞)^⊛`. The proof on p. 739 states that the projections are locally coCartesian fibrations
(Lemma 4.2.2.20), agreeing with Lemma 4.8.4.12 and with the Lean formalization below.

## Main Definitions

* `Ch04S08S04I010Helpers.cutFunctor`: `Cut : Δ^op ⥤ Assoc^⊗` (HA Construction 4.1.2.9).
* `Ch04S08S04I010Helpers.lcutFunctor`: `LCut : Δ^op ⥤ LM^⊗` (HA Construction 4.2.2.6).
* `Ch04S08S04I010Helpers.gammaNerve`: `γ : N(Δ)^op × Δ¹ ⟶ N(LM^⊗)` (HA Remark 4.2.2.8).
* `Ch04S08S04I010Helpers.cCircObj`, `Ch04S08S04I010Helpers.mCircObj`: `𝒞^⊛` and `ℳ^⊛`
  (HA Notation 4.2.2.17).
* `Ch04S08S04I010Helpers.rModAForget`: the `𝒞`-linear forgetful functor
  `RMod_A(𝒞)^⊗ ⟶ 𝒞^⊗ ×_{Assoc^⊗} LM^⊗` induced by evaluation at `𝔪 ∈ RM^⊗`.
* `HASpec.rightModuleForgetfulRelativeLeftAdjoint`: statement of HA Lemma 4.8.4.10.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra
open HigherToposTheory
open LeanFormalizations.Quasicategories
open Ch04S08S04I002Helpers Ch04S08S04I001Helpers
open scoped Simplicial

universe u

namespace Ch04S08S04I010Helpers

/-! ### `Cut : Δ^op ⥤ Assoc^⊗`, `LCut : Δ^op ⥤ LM^⊗`, and `γ : N(Δ)^op × Δ¹ ⟶ N(LM^⊗)` -/

/-- Universe-lifted `Δ^op`. -/
abbrev DeltaOp : Type u := AsSmall.{u} SimplexCategoryᵒᵖ

/-- The nerve `N(Δ)^op`. -/
abbrev deltaOpNerve : SSet.{u} := nerve DeltaOp.{u}

/-- Forgetful functor `LM^⊗ ⥤ Assoc^⊗` forgetting colors. -/
def lmToAssoc : LMOperators.{u} ⥤ AssocOperators.{u} where
  obj A := AssocOperators.of A.1
  map f := ⟨f.1, f.2.1⟩
  map_id _ := AssocOperators.hom_ext rfl fun _ _ ↦ Iff.rfl
  map_comp _ _ := AssocOperators.hom_ext rfl fun _ _ ↦ Iff.rfl

/-- Simplicial map `N(LM^⊗) ⟶ N(Assoc^⊗)` forgetting colors. -/
noncomputable abbrev lmForgetNerve : lmNerve.{u} ⟶ assocNerve.{u} :=
  nerveMap lmToAssoc

/-- Underlying simplex of an object of `DeltaOp`. -/
abbrev deltaObj (k : DeltaOp.{u}) : SimplexCategory := (AsSmall.down.obj k).unop

/-- Underlying order-preserving map of a morphism in `DeltaOp`. -/
abbrev deltaHom {k l : DeltaOp.{u}} (α : k ⟶ l) : deltaObj l ⟶ deltaObj k :=
  (AsSmall.down.map α).unop

/-- Monotone interval partition: for monotone `φ : Fin (n + 1) →o ℕ` and `φ 0 ≤ i < φ n`, there
exists `j : Fin n` with `φ j ≤ i < φ (j + 1)`. -/
private theorem exists_gap_of_mono {n : ℕ} (φ : Fin (n + 1) →o ℕ) {i : ℕ}
    (h0 : φ 0 ≤ i) (h1 : i < φ (Fin.last n)) :
    ∃ j : Fin n, φ j.castSucc ≤ i ∧ i < φ j.succ := by
  induction n with
  | zero => exact (Nat.not_lt_of_ge h0 h1).elim
  | succ n ih =>
    by_cases hlt : i < φ (Fin.last n).castSucc
    · let φ' : Fin (n + 1) →o ℕ :=
        ⟨fun k ↦ φ k.castSucc, fun a b hab ↦ φ.monotone hab⟩
      obtain ⟨j, hj1, hj2⟩ := ih φ' h0 hlt
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last n, Nat.le_of_not_lt hlt, h1⟩

/-- Gap predicate for `Cut(f)` (HA Construction 4.1.2.9): `i` lies in `[f(j), f(j + 1))`. -/
def cutInGap {l k : SimplexCategory} (f : l ⟶ k) (i : ℕ) (j : Fin l.len) : Prop :=
  (f.toOrderHom j.castSucc).1 ≤ i ∧ i < (f.toOrderHom j.succ).1

theorem cutInGap_unique {l k : SimplexCategory} (f : l ⟶ k) {i : ℕ} {j₁ j₂ : Fin l.len}
    (h₁ : cutInGap f i j₁) (h₂ : cutInGap f i j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (f.toOrderHom j₁.succ).1 ≤ (f.toOrderHom j₂.castSucc).1 :=
      f.toOrderHom.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
    exact Nat.not_lt_of_ge (hle.trans h₂.1) h₁.2
  · have hle : (f.toOrderHom j₂.succ).1 ≤ (f.toOrderHom j₁.castSucc).1 :=
      f.toOrderHom.monotone (show j₂.succ ≤ j₁.castSucc from hlt)
    exact Nat.not_lt_of_ge (hle.trans h₁.1) h₂.2

/-- Pointed map `Cut(f) : ⟨k⟩ ⟶ ⟨l⟩` for `f : [l] ⟶ [k]` in `Δ` (HA Construction 4.1.2.9). -/
noncomputable def cutMapFun {l k : SimplexCategory} (f : l ⟶ k) :
    FinitePointed.obj k.len ⟶ FinitePointed.obj l.len where
  toFun
    | none => none
    | some i => by
      classical
      exact if h : ∃ j : Fin l.len, cutInGap f i.down.1 j then some ⟨Classical.choose h⟩ else none
  map_point := rfl

theorem cutMapFun_eq_some {l k : SimplexCategory} (f : l ⟶ k)
    (i : ULift.{u} (Fin k.len)) (j : ULift.{u} (Fin l.len)) :
    (cutMapFun f).toFun (some i) = some j ↔ cutInGap f i.down.1 j.down := by
  classical
  dsimp only [cutMapFun]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      have hj : Classical.choose h = j.down := congrArg ULift.down heq
      exact hj ▸ Classical.choose_spec h
    · intro hj
      exact ULift.ext (cutInGap_unique f (Classical.choose_spec h) hj)
  · constructor
    · intro heq; cases heq
    · intro hj; exact (h ⟨j.down, hj⟩).elim

/-- Fiberwise linear order on `Cut(f)`: natural order `a ≤ b` on each fiber. -/
noncomputable def cutMapLe {l k : SimplexCategory} (f : l ⟶ k)
    (a b : ULift.{u} (Fin k.len)) : Prop :=
  (∃ j, (cutMapFun f).toFun (some a) = some j ∧ (cutMapFun f).toFun (some b) = some j) ∧
    a.down.1 ≤ b.down.1

theorem cutMap_isFiberwiseOrder {l k : SimplexCategory} (f : l ⟶ k) :
    IsFiberwiseOrder (cutMapFun f) (cutMapLe f) :=
  ⟨fun _ _ h ↦ h.1, fun _ j ha ↦ ⟨⟨j, ha, ha⟩, le_rfl⟩,
    fun _ _ _ ⟨⟨j₁, ha, hb⟩, h1⟩ ⟨⟨_, hb', hc⟩, h2⟩ ↦
      ⟨⟨j₁, ha, Option.some.inj (hb.symm.trans hb') ▸ hc⟩, h1.trans h2⟩,
    fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1.2 h2.2)),
    fun a b j ha hb ↦ (le_total a.down.1 b.down.1).imp
      (fun h ↦ ⟨⟨j, ha, hb⟩, h⟩) (fun h ↦ ⟨⟨j, hb, ha⟩, h⟩)⟩

/-- `Cut : Δ^op ⥤ Assoc^⊗` (HA Construction 4.1.2.9). -/
noncomputable def cutFunctor : DeltaOp.{u} ⥤ AssocOperators.{u} where
  obj k := AssocOperators.of (FinitePointed.obj (deltaObj k).len)
  map α := ⟨(cutMapFun (deltaHom α), cutMapLe (deltaHom α)), cutMap_isFiberwiseOrder (deltaHom α)⟩
  map_id k := AssocOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some i =>
        exact (cutMapFun_eq_some (𝟙 (deltaObj k)) i i).2 ⟨le_rfl, Nat.lt_succ_self _⟩))
    fun a b ↦ by
      dsimp only [cutMapLe]
      constructor
      · rintro ⟨⟨j, ha, hb⟩, -⟩
        have h1 := (cutMapFun_eq_some (𝟙 (deltaObj k)) a j).1 ha
        have h2 := (cutMapFun_eq_some (𝟙 (deltaObj k)) b j).1 hb
        have ha' : a.down.1 = j.down.1 := Nat.le_antisymm (Nat.le_of_lt_succ h1.2) h1.1
        have hb' : b.down.1 = j.down.1 := Nat.le_antisymm (Nat.le_of_lt_succ h2.2) h2.1
        exact ULift.ext (Fin.ext (ha'.trans hb'.symm))
      · rintro rfl
        exact ⟨⟨a, (cutMapFun_eq_some (𝟙 (deltaObj k)) a a).2 ⟨le_rfl, Nat.lt_succ_self _⟩,
          (cutMapFun_eq_some (𝟙 (deltaObj k)) a a).2 ⟨le_rfl, Nat.lt_succ_self _⟩⟩, le_rfl⟩
  map_comp {k l m} α β := by
    let f : deltaObj l ⟶ deltaObj k := deltaHom α
    let g : deltaObj m ⟶ deltaObj l := deltaHom β
    have hcomp_iff : ∀ (i : ULift.{u} (Fin (deltaObj k).len)) (r : ULift.{u} (Fin (deltaObj m).len)),
        cutInGap (g ≫ f) i.down.1 r.down ↔
          ∃ j : ULift.{u} (Fin (deltaObj l).len),
            cutInGap f i.down.1 j.down ∧ cutInGap g j.down.1 r.down := by
      intro i r
      constructor
      · intro ⟨hlo, hhi⟩
        let a : ℕ := (g.toOrderHom r.down.castSucc).1
        let b : ℕ := (g.toOrderHom r.down.succ).1
        have hab : a ≤ b := g.toOrderHom.monotone (Nat.le_succ _)
        let d : ℕ := b - a
        let φ : Fin (d + 1) →o ℕ :=
          ⟨fun t ↦ (f.toOrderHom ⟨a + t.1, by omega⟩).1,
           fun t₁ t₂ ht ↦ f.toOrderHom.monotone (show (⟨a + t₁.1, _⟩ : Fin _) ≤ ⟨a + t₂.1, _⟩ from
             Nat.add_le_add_left ht a)⟩
        have h0 : φ 0 ≤ i.down.1 := hlo
        have h1 : i.down.1 < φ (Fin.last d) := by
          have hfd : (⟨a + d, by omega⟩ : Fin ((deltaObj l).len + 1)) = g.toOrderHom r.down.succ :=
            Fin.ext (Nat.add_sub_of_le hab)
          show i.down.1 < (f.toOrderHom ⟨a + d, by omega⟩).1
          rw [hfd]
          exact hhi
        obtain ⟨t, ht1, ht2⟩ := exists_gap_of_mono φ h0 h1
        have hblt : b ≤ (deltaObj l).len := Nat.le_of_lt_succ (g.toOrderHom r.down.succ).2
        have htlt : t.1 < d := t.2
        have hjlt : a + t.1 < (deltaObj l).len := by omega
        refine ⟨⟨⟨a + t.1, hjlt⟩⟩, ⟨ht1, ht2⟩, ⟨Nat.le_add_right a t.1, ?_⟩⟩
        show a + t.1 < b
        omega
      · rintro ⟨j, ⟨hj1, hj2⟩, ⟨hr1, hr2⟩⟩
        have hle1 : (f.toOrderHom (g.toOrderHom r.down.castSucc)).1 ≤
            (f.toOrderHom j.down.castSucc).1 :=
          f.toOrderHom.monotone hr1
        have hle2 : (f.toOrderHom j.down.succ).1 ≤
            (f.toOrderHom (g.toOrderHom r.down.succ)).1 :=
          f.toOrderHom.monotone (show j.down.succ ≤ g.toOrderHom r.down.succ from hr2)
        exact ⟨hle1.trans hj1, Nat.lt_of_lt_of_le hj2 hle2⟩
    refine AssocOperators.hom_ext
      (Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some i =>
          change (cutMapFun (g ≫ f)).toFun (some i) =
            (cutMapFun g).toFun ((cutMapFun f).toFun (some i))
          cases h1 : (cutMapFun (g ≫ f)).toFun (some i) with
          | some r =>
            obtain ⟨j, hj, hr⟩ := (hcomp_iff i r).1 ((cutMapFun_eq_some (g ≫ f) i r).1 h1)
            rw [(cutMapFun_eq_some f i j).2 hj, (cutMapFun_eq_some g j r).2 hr]
          | none =>
            symm
            cases hf : (cutMapFun f).toFun (some i) with
            | none => rfl
            | some j =>
              cases hg : (cutMapFun g).toFun (some j) with
              | none => rfl
              | some r =>
                have hbad := (cutMapFun_eq_some (g ≫ f) i r).2
                  ((hcomp_iff i r).2 ⟨j, (cutMapFun_eq_some f i j).1 hf,
                    (cutMapFun_eq_some g j r).1 hg⟩)
                rw [h1] at hbad; cases hbad))
      fun a b ↦ by
        dsimp only [cutMapLe]
        constructor
        · rintro ⟨⟨r, ha, hb⟩, hab⟩
          obtain ⟨j₁, hfa, hga⟩ := (hcomp_iff a r).1 ((cutMapFun_eq_some (g ≫ f) a r).1 ha)
          obtain ⟨j₂, hfb, hgb⟩ := (hcomp_iff b r).1 ((cutMapFun_eq_some (g ≫ f) b r).1 hb)
          refine ⟨j₁, j₂, (cutMapFun_eq_some f a j₁).2 hfa, (cutMapFun_eq_some f b j₂).2 hfb,
            ⟨⟨r, (cutMapFun_eq_some g j₁ r).2 hga, (cutMapFun_eq_some g j₂ r).2 hgb⟩, ?_⟩,
            fun hjj ↦ ⟨⟨j₁, (cutMapFun_eq_some f a j₁).2 hfa,
              hjj ▸ (cutMapFun_eq_some f b j₂).2 hfb⟩, hab⟩⟩
          by_contra hgt
          have hlt : j₂.down < j₁.down := Nat.lt_of_not_ge hgt
          have hle : (f.toOrderHom j₂.down.succ).1 ≤ (f.toOrderHom j₁.down.castSucc).1 :=
            f.toOrderHom.monotone (show j₂.down.succ ≤ j₁.down.castSucc from hlt)
          exact Nat.not_lt_of_ge (hab.trans' (hle.trans hfa.1)) hfb.2
        · rintro ⟨j₁, j₂, ha, hb, ⟨⟨r, hga, hgb⟩, hjle⟩, hsame⟩
          have hfa := (cutMapFun_eq_some f a j₁).1 ha
          have hfb := (cutMapFun_eq_some f b j₂).1 hb
          have ha' := (cutMapFun_eq_some (g ≫ f) a r).2
            ((hcomp_iff a r).2 ⟨j₁, hfa, (cutMapFun_eq_some g j₁ r).1 hga⟩)
          have hb' := (cutMapFun_eq_some (g ≫ f) b r).2
            ((hcomp_iff b r).2 ⟨j₂, hfb, (cutMapFun_eq_some g j₂ r).1 hgb⟩)
          refine ⟨⟨r, ha', hb'⟩, ?_⟩
          rcases Nat.eq_or_lt_of_le hjle with heq | hlt
          · exact (hsame (ULift.ext (Fin.ext heq))).2
          · have hle : (f.toOrderHom j₁.down.succ).1 ≤ (f.toOrderHom j₂.down.castSucc).1 :=
              f.toOrderHom.monotone (show j₁.down.succ ≤ j₂.down.castSucc from hlt)
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfa.2 (hle.trans hfb.1))

/-- `N(Cut) : N(Δ)^op ⟶ N(Assoc^⊗)`. -/
noncomputable abbrev cutNerve : deltaOpNerve.{u} ⟶ assocNerve.{u} :=
  nerveMap cutFunctor

/-- Gap predicate for `LCut(f)` (HA Construction 4.2.2.6): for `j < l`, `[f(j), f(j+1))`;
for `j = l` (color `mod`), `[f(l), k]`. -/
def lcutInGap {l k : SimplexCategory} (f : l ⟶ k) (i : ℕ) (j : Fin (l.len + 1)) : Prop :=
  if h : j.1 < l.len then
    cutInGap f i ⟨j.1, h⟩
  else
    (f.toOrderHom (Fin.last l.len)).1 ≤ i

theorem lcutInGap_unique {l k : SimplexCategory} (f : l ⟶ k) {i : ℕ}
    {j₁ j₂ : Fin (l.len + 1)} (h₁ : lcutInGap f i j₁) (h₂ : lcutInGap f i j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1lt : j₁.1 < l.len := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₂.2)
    simp only [lcutInGap, h1lt, ↓reduceDIte] at h₁
    by_cases h2lt : j₂.1 < l.len
    · simp only [lcutInGap, h2lt, ↓reduceDIte] at h₂
      exact hne (Fin.ext (congrArg (fun x : Fin l.len ↦ x.1) (cutInGap_unique f h₁ h₂)))
    · simp only [lcutInGap, h2lt, ↓reduceDIte] at h₂
      have hle : (f.toOrderHom (⟨j₁.1, h1lt⟩ : Fin l.len).succ).1 ≤
          (f.toOrderHom (Fin.last l.len)).1 :=
        f.toOrderHom.monotone (show (⟨j₁.1, h1lt⟩ : Fin l.len).succ ≤ Fin.last l.len from
          Nat.le_of_lt_succ (Nat.succ_lt_succ h1lt))
      exact Nat.not_lt_of_ge (hle.trans h₂) h₁.2
  · have h2lt : j₂.1 < l.len := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₁.2)
    simp only [lcutInGap, h2lt, ↓reduceDIte] at h₂
    by_cases h1lt : j₁.1 < l.len
    · simp only [lcutInGap, h1lt, ↓reduceDIte] at h₁
      exact hne (Fin.ext (congrArg (fun x : Fin l.len ↦ x.1) (cutInGap_unique f h₁ h₂)))
    · simp only [lcutInGap, h1lt, ↓reduceDIte] at h₁
      have hle : (f.toOrderHom (⟨j₂.1, h2lt⟩ : Fin l.len).succ).1 ≤
          (f.toOrderHom (Fin.last l.len)).1 :=
        f.toOrderHom.monotone (show (⟨j₂.1, h2lt⟩ : Fin l.len).succ ≤ Fin.last l.len from
          Nat.le_of_lt_succ (Nat.succ_lt_succ h2lt))
      exact Nat.not_lt_of_ge (hle.trans h₁) h₂.2

/-- Object `LCut([k]) = (⟨k + 1⟩, {k + 1})` of `LM^⊗` (0-indexed: `k` has color `mod`). -/
abbrev lcutObj (k : SimplexCategory) : LMOperators.{u} :=
  ⟨FinitePointed.obj (k.len + 1), fun i ↦ if i.down.1 = k.len then .mod else .alg⟩

/-- Pointed map `LCut(f) : ⟨k + 1⟩ ⟶ ⟨l + 1⟩` for `f : [l] ⟶ [k]` in `Δ`. -/
noncomputable def lcutMapFun {l k : SimplexCategory} (f : l ⟶ k) :
    FinitePointed.obj (k.len + 1) ⟶ FinitePointed.obj (l.len + 1) where
  toFun
    | none => none
    | some i => by
      classical
      exact if h : ∃ j : Fin (l.len + 1), lcutInGap f i.down.1 j then
        some ⟨Classical.choose h⟩ else none
  map_point := rfl

theorem lcutMapFun_eq_some {l k : SimplexCategory} (f : l ⟶ k)
    (i : ULift.{u} (Fin (k.len + 1))) (j : ULift.{u} (Fin (l.len + 1))) :
    (lcutMapFun f).toFun (some i) = some j ↔ lcutInGap f i.down.1 j.down := by
  classical
  dsimp only [lcutMapFun]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      have hj : Classical.choose h = j.down := congrArg ULift.down heq
      exact hj ▸ Classical.choose_spec h
    · intro hj
      exact ULift.ext (lcutInGap_unique f (Classical.choose_spec h) hj)
  · constructor
    · intro heq; cases heq
    · intro hj; exact (h ⟨j.down, hj⟩).elim

/-- Fiberwise linear order on `LCut(f)`. -/
noncomputable def lcutMapLe {l k : SimplexCategory} (f : l ⟶ k)
    (a b : ULift.{u} (Fin (k.len + 1))) : Prop :=
  (∃ j, (lcutMapFun f).toFun (some a) = some j ∧ (lcutMapFun f).toFun (some b) = some j) ∧
    a.down.1 ≤ b.down.1

theorem lcutMap_isValidHom {l k : SimplexCategory} (f : l ⟶ k) :
    LMOperators.IsValidHom (lcutObj.{u} k) (lcutObj.{u} l)
      (lcutMapFun.{u} f) (lcutMapLe.{u} f) := by
  refine ⟨⟨fun _ _ h ↦ h.1, fun _ j ha ↦ ⟨⟨j, ha, ha⟩, le_rfl⟩,
    fun _ _ _ ⟨⟨j₁, ha, hb⟩, h1⟩ ⟨⟨_, hb', hc⟩, h2⟩ ↦
      ⟨⟨j₁, ha, Option.some.inj (hb.symm.trans hb') ▸ hc⟩, h1.trans h2⟩,
    fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1.2 h2.2)),
    fun a b j ha hb ↦ (le_total a.down.1 b.down.1).imp
      (fun h ↦ ⟨⟨j, ha, hb⟩, h⟩) (fun h ↦ ⟨⟨j, hb, ha⟩, h⟩)⟩, fun j ↦ ?_⟩
  by_cases hj : j.down.1 = l.len
  · refine ⟨fun hbad ↦ by simp [hj] at hbad, fun _ ↦ ?_⟩
    let i₀ : ULift.{u} (Fin (k.len + 1)) := ⟨Fin.last k.len⟩
    have hi₀ : (lcutMapFun.{u} f).toFun (some i₀) = some j := by
      refine (lcutMapFun_eq_some.{u} f i₀ j).2 ?_
      simp only [lcutInGap, show ¬ j.down.1 < l.len by omega, ↓reduceDIte]
      exact Nat.le_of_lt_succ (f.toOrderHom (Fin.last l.len)).2
    refine ⟨i₀, hi₀, by simp [i₀], fun i _ hci ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' : i.down.1 = k.len := by
        by_contra hne
        simp [hne] at hci
      exact ULift.ext (Fin.ext hi')
    · exact ⟨⟨j, hi, hi₀⟩, Nat.le_of_lt_succ i.down.2⟩
  · refine ⟨fun _ i hi ↦ ?_, fun hbad ↦ by simp [hj] at hbad⟩
    have hlt : j.down.1 < l.len := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.down.2) hj
    have hgap := (lcutMapFun_eq_some.{u} f i j).1 hi
    simp only [lcutInGap, hlt, ↓reduceDIte] at hgap
    have hilt : i.down.1 < k.len :=
      Nat.lt_of_lt_of_le hgap.2 (Nat.le_of_lt_succ (f.toOrderHom _).2)
    simp [Nat.ne_of_lt hilt]

/-- `LCut : Δ^op ⥤ LM^⊗` (HA Construction 4.2.2.6). -/
noncomputable def lcutFunctor : DeltaOp.{u} ⥤ LMOperators.{u} where
  obj k := lcutObj (deltaObj k)
  map α := ⟨(lcutMapFun (deltaHom α), lcutMapLe (deltaHom α)), lcutMap_isValidHom (deltaHom α)⟩
  map_id k := LMOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some i =>
        refine (lcutMapFun_eq_some (𝟙 (deltaObj k)) i i).2 ?_
        dsimp only [lcutInGap]
        split_ifs with h
        · exact ⟨le_rfl, Nat.lt_succ_self _⟩
        · have : i.down.1 = (deltaObj k).len := by omega
          exact le_of_eq this.symm))
    fun a b ↦ by
      dsimp only [lcutMapLe]
      constructor
      · rintro ⟨⟨j, ha, hb⟩, -⟩
        have h1 := (lcutMapFun_eq_some (𝟙 (deltaObj k)) a j).1 ha
        have h2 := (lcutMapFun_eq_some (𝟙 (deltaObj k)) b j).1 hb
        dsimp only [lcutInGap] at h1 h2
        split_ifs at h1 h2 with hj
        · exact ULift.ext (Fin.ext (by
            have ha1 : j.down.1 ≤ a.down.1 := h1.1
            have ha2 : a.down.1 < j.down.1 + 1 := h1.2
            have hb1 : j.down.1 ≤ b.down.1 := h2.1
            have hb2 : b.down.1 < j.down.1 + 1 := h2.2
            omega))
        · have h1' : (deltaObj k).len ≤ a.down.1 := h1
          have h2' : (deltaObj k).len ≤ b.down.1 := h2
          have ha' : a.down.1 = (deltaObj k).len := Nat.le_antisymm (Nat.le_of_lt_succ a.down.2) h1'
          have hb' : b.down.1 = (deltaObj k).len := Nat.le_antisymm (Nat.le_of_lt_succ b.down.2) h2'
          exact ULift.ext (Fin.ext (ha'.trans hb'.symm))
      · rintro rfl
        have hself : (lcutMapFun (𝟙 (deltaObj k))).toFun (some a) = some a := by
          refine (lcutMapFun_eq_some (𝟙 (deltaObj k)) a a).2 ?_
          dsimp only [lcutInGap]
          split_ifs with h
          · exact ⟨le_rfl, Nat.lt_succ_self _⟩
          · show (deltaObj k).len ≤ a.down.1
            omega
        exact ⟨⟨a, hself, hself⟩, le_rfl⟩
  map_comp {k l m} α β := by
    let f : deltaObj l ⟶ deltaObj k := deltaHom α
    let g : deltaObj m ⟶ deltaObj l := deltaHom β
    have hcomp_iff : ∀ (i : ULift.{u} (Fin ((deltaObj k).len + 1)))
        (r : ULift.{u} (Fin ((deltaObj m).len + 1))),
        lcutInGap (g ≫ f) i.down.1 r.down ↔
          ∃ j : ULift.{u} (Fin ((deltaObj l).len + 1)),
            lcutInGap f i.down.1 j.down ∧ lcutInGap g j.down.1 r.down := by
      intro i r
      by_cases hr : r.down.1 < (deltaObj m).len
      · simp only [lcutInGap, hr, ↓reduceDIte]
        constructor
        · intro ⟨hlo, hhi⟩
          let a : ℕ := (g.toOrderHom ⟨r.down.1, by omega⟩).1
          let b : ℕ := (g.toOrderHom ⟨r.down.1 + 1, by omega⟩).1
          have hab : a ≤ b := g.toOrderHom.monotone (Nat.le_succ _)
          let d : ℕ := b - a
          let φ : Fin (d + 1) →o ℕ :=
            ⟨fun t ↦ (f.toOrderHom ⟨a + t.1, by omega⟩).1,
             fun t₁ t₂ ht ↦ f.toOrderHom.monotone (Nat.add_le_add_left ht a)⟩
          have h1 : i.down.1 < φ (Fin.last d) := by
            have hfd : (⟨a + d, by omega⟩ : Fin ((deltaObj l).len + 1)) =
                g.toOrderHom ⟨r.down.1 + 1, by omega⟩ := Fin.ext (Nat.add_sub_of_le hab)
            show i.down.1 < (f.toOrderHom ⟨a + d, by omega⟩).1
            rw [hfd]; exact hhi
          obtain ⟨t, ht1, ht2⟩ := exists_gap_of_mono φ hlo h1
          have hblt : b ≤ (deltaObj l).len :=
            Nat.le_of_lt_succ (g.toOrderHom ⟨r.down.1 + 1, by omega⟩).2
          have htlt : t.1 < d := t.2
          have hjlt : a + t.1 < (deltaObj l).len := by omega
          refine ⟨⟨⟨a + t.1, by omega⟩⟩, ?_, ⟨Nat.le_add_right a t.1, ?_⟩⟩
          · simp only [hjlt, ↓reduceDIte]
            exact ⟨ht1, ht2⟩
          · show a + t.1 < b
            omega
        · rintro ⟨j, hfj, hgj⟩
          have hjlt : j.down.1 < (deltaObj l).len :=
            Nat.lt_of_lt_of_le hgj.2 (Nat.le_of_lt_succ (g.toOrderHom _).2)
          simp only [hjlt, ↓reduceDIte] at hfj
          have hle1 : (f.toOrderHom (g.toOrderHom ⟨r.down.1, by omega⟩)).1 ≤
              (f.toOrderHom ⟨j.down.1, by omega⟩).1 := f.toOrderHom.monotone hgj.1
          have hle2 : (f.toOrderHom ⟨j.down.1 + 1, by omega⟩).1 ≤
              (f.toOrderHom (g.toOrderHom ⟨r.down.1 + 1, by omega⟩)).1 :=
            f.toOrderHom.monotone hgj.2
          exact ⟨hle1.trans hfj.1, Nat.lt_of_lt_of_le hfj.2 hle2⟩
      · simp only [lcutInGap, hr, ↓reduceDIte]
        constructor
        · intro hlo
          by_cases hfl : (f.toOrderHom (Fin.last (deltaObj l).len)).1 ≤ i.down.1
          · refine ⟨⟨Fin.last (deltaObj l).len⟩, ?_,
              Nat.le_of_lt_succ (g.toOrderHom (Fin.last (deltaObj m).len)).2⟩
            simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
            exact hfl
          · have hlt_l : i.down.1 < (f.toOrderHom (Fin.last (deltaObj l).len)).1 :=
              Nat.lt_of_not_ge hfl
            let a : ℕ := (g.toOrderHom (Fin.last (deltaObj m).len)).1
            let b : ℕ := (deltaObj l).len
            have hab : a ≤ b := Nat.le_of_lt_succ (g.toOrderHom (Fin.last (deltaObj m).len)).2
            let d : ℕ := b - a
            let φ : Fin (d + 1) →o ℕ :=
              ⟨fun t ↦ (f.toOrderHom ⟨a + t.1, by omega⟩).1,
               fun t₁ t₂ ht ↦ f.toOrderHom.monotone (Nat.add_le_add_left ht a)⟩
            have h1 : i.down.1 < φ (Fin.last d) := by
              have hfd : (⟨a + d, by omega⟩ : Fin ((deltaObj l).len + 1)) =
                  Fin.last (deltaObj l).len := Fin.ext (Nat.add_sub_of_le hab)
              show i.down.1 < (f.toOrderHom ⟨a + d, by omega⟩).1
              rw [hfd]; exact hlt_l
            obtain ⟨t, ht1, ht2⟩ := exists_gap_of_mono φ hlo h1
            have htlt : t.1 < d := t.2
            have hjlt : a + t.1 < (deltaObj l).len := by omega
            refine ⟨⟨⟨a + t.1, by omega⟩⟩, ?_, Nat.le_add_right a t.1⟩
            simp only [hjlt, ↓reduceDIte]
            exact ⟨ht1, ht2⟩
        · rintro ⟨j, hfj, hgj⟩
          by_cases hjlt : j.down.1 < (deltaObj l).len
          · simp only [hjlt, ↓reduceDIte] at hfj
            have hle : (f.toOrderHom (g.toOrderHom (Fin.last (deltaObj m).len))).1 ≤
                (f.toOrderHom ⟨j.down.1, by omega⟩).1 := f.toOrderHom.monotone hgj
            exact hle.trans hfj.1
          · simp only [hjlt, ↓reduceDIte] at hfj
            have hle : (f.toOrderHom (g.toOrderHom (Fin.last (deltaObj m).len))).1 ≤
                (f.toOrderHom (Fin.last (deltaObj l).len)).1 :=
              f.toOrderHom.monotone (Nat.le_of_lt_succ (g.toOrderHom _).2)
            exact hle.trans hfj
    refine LMOperators.hom_ext
      (Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some i =>
          change (lcutMapFun (g ≫ f)).toFun (some i) =
            (lcutMapFun g).toFun ((lcutMapFun f).toFun (some i))
          cases h1 : (lcutMapFun (g ≫ f)).toFun (some i) with
          | some r =>
            obtain ⟨j, hj, hr⟩ := (hcomp_iff i r).1 ((lcutMapFun_eq_some (g ≫ f) i r).1 h1)
            rw [(lcutMapFun_eq_some f i j).2 hj, (lcutMapFun_eq_some g j r).2 hr]
          | none =>
            symm
            cases hf : (lcutMapFun f).toFun (some i) with
            | none => rfl
            | some j =>
              cases hg : (lcutMapFun g).toFun (some j) with
              | none => rfl
              | some r =>
                have hbad := (lcutMapFun_eq_some (g ≫ f) i r).2
                  ((hcomp_iff i r).2 ⟨j, (lcutMapFun_eq_some f i j).1 hf,
                    (lcutMapFun_eq_some g j r).1 hg⟩)
                rw [h1] at hbad; cases hbad))
      fun a b ↦ by
        dsimp only [lcutMapLe]
        have hmono : ∀ {a b : ULift.{u} (Fin ((deltaObj k).len + 1))}
            {j₁ j₂ : ULift.{u} (Fin ((deltaObj l).len + 1))},
            lcutInGap f a.down.1 j₁.down → lcutInGap f b.down.1 j₂.down →
            j₁.down.1 < j₂.down.1 → a.down.1 < b.down.1 := by
          intro a b j₁ j₂ h₁ h₂ hlt
          have h1lt : j₁.down.1 < (deltaObj l).len :=
            Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₂.down.2)
          simp only [lcutInGap, h1lt, ↓reduceDIte] at h₁
          by_cases h2lt : j₂.down.1 < (deltaObj l).len
          · simp only [lcutInGap, h2lt, ↓reduceDIte] at h₂
            have hle : (f.toOrderHom ⟨j₁.down.1 + 1, by omega⟩).1 ≤
                (f.toOrderHom ⟨j₂.down.1, by omega⟩).1 := f.toOrderHom.monotone hlt
            exact Nat.lt_of_lt_of_le h₁.2 (hle.trans h₂.1)
          · simp only [lcutInGap, h2lt, ↓reduceDIte] at h₂
            have hle : (f.toOrderHom ⟨j₁.down.1 + 1, by omega⟩).1 ≤
                (f.toOrderHom (Fin.last (deltaObj l).len)).1 :=
              f.toOrderHom.monotone (show (⟨j₁.down.1 + 1, by omega⟩ : Fin _) ≤
                Fin.last (deltaObj l).len from Nat.le_of_lt_succ (Nat.succ_lt_succ h1lt))
            exact Nat.lt_of_lt_of_le h₁.2 (hle.trans h₂)
        constructor
        · rintro ⟨⟨r, ha, hb⟩, hab⟩
          obtain ⟨j₁, hfa, hga⟩ := (hcomp_iff a r).1 ((lcutMapFun_eq_some (g ≫ f) a r).1 ha)
          obtain ⟨j₂, hfb, hgb⟩ := (hcomp_iff b r).1 ((lcutMapFun_eq_some (g ≫ f) b r).1 hb)
          refine ⟨j₁, j₂, (lcutMapFun_eq_some f a j₁).2 hfa, (lcutMapFun_eq_some f b j₂).2 hfb,
            ⟨⟨r, (lcutMapFun_eq_some g j₁ r).2 hga, (lcutMapFun_eq_some g j₂ r).2 hgb⟩, ?_⟩,
            fun hjj ↦ ⟨⟨j₁, (lcutMapFun_eq_some f a j₁).2 hfa,
              hjj ▸ (lcutMapFun_eq_some f b j₂).2 hfb⟩, hab⟩⟩
          by_contra hgt
          exact Nat.not_lt_of_ge hab (hmono hfb hfa (Nat.lt_of_not_ge hgt))
        · rintro ⟨j₁, j₂, ha, hb, ⟨⟨r, hga, hgb⟩, hjle⟩, hsame⟩
          have hfa := (lcutMapFun_eq_some f a j₁).1 ha
          have hfb := (lcutMapFun_eq_some f b j₂).1 hb
          have ha' := (lcutMapFun_eq_some (g ≫ f) a r).2
            ((hcomp_iff a r).2 ⟨j₁, hfa, (lcutMapFun_eq_some g j₁ r).1 hga⟩)
          have hb' := (lcutMapFun_eq_some (g ≫ f) b r).2
            ((hcomp_iff b r).2 ⟨j₂, hfb, (lcutMapFun_eq_some g j₂ r).1 hgb⟩)
          refine ⟨⟨r, ha', hb'⟩, ?_⟩
          rcases Nat.eq_or_lt_of_le hjle with heq | hlt
          · exact (hsame (ULift.ext (Fin.ext heq))).2
          · exact Nat.le_of_lt (hmono hfa hfb hlt)

/-- `N(LCut) : N(Δ)^op ⟶ N(LM^⊗)`. -/
noncomputable abbrev lcutNerve : deltaOpNerve.{u} ⟶ lmNerve.{u} :=
  nerveMap lcutFunctor

/-- Underlying pointed map of `γ_{[k]}`. -/
def gammaComponentFun (k : SimplexCategory) :
    FinitePointed.obj (k.len + 1) ⟶ FinitePointed.obj k.len where
  toFun
    | none => none
    | some i => if h : i.down.1 < k.len then some ⟨⟨i.down.1, h⟩⟩ else none
  map_point := rfl

/-- Inert component `γ_{[k]} : LCut([k]) ⟶ ofAssoc(Cut([k]))` (HA Remark 4.2.2.8). -/
def gammaComponent (k : SimplexCategory) :
    lcutObj.{u} k ⟶ LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj k.len)) :=
  ⟨(gammaComponentFun k, fun a b ↦ a = b ∧ a.down.1 < k.len),
    ⟨fun a b ⟨hab, ha⟩ ↦ ⟨⟨⟨a.down.1, ha⟩⟩,
        by simp only [gammaComponentFun, ha, ↓reduceDIte]; rfl,
        by subst hab; simp only [gammaComponentFun, ha, ↓reduceDIte]; rfl⟩,
     fun a j ha ↦ by
       by_cases hlt : a.down.1 < k.len
       · exact ⟨rfl, hlt⟩
       · simp [gammaComponentFun, hlt] at ha,
     fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2⟩,
     fun _ _ h1 _ ↦ h1.1,
     fun a b j ha hb ↦ by
       by_cases ha' : a.down.1 < k.len <;> by_cases hb' : b.down.1 < k.len
       · simp only [gammaComponentFun, ha', hb', ↓reduceDIte] at ha hb
         have ha1 := Option.some.inj ha
         have hb1 := Option.some.inj hb
         have hab : a = b := ULift.ext (Fin.ext (congrArg (fun z : ULift.{u} (Fin k.len) ↦ z.down.1)
           (ha1.trans hb1.symm)))
         exact .inl ⟨hab, ha'⟩
       · simp [gammaComponentFun, hb'] at hb
       · simp [gammaComponentFun, ha'] at ha
       · simp [gammaComponentFun, ha'] at ha⟩,
    fun _ ↦ ⟨fun _ i hi ↦ by
      by_cases hilt : i.down.1 < k.len
      · simp [Nat.ne_of_lt hilt]
      · simp [gammaComponentFun, hilt] at hi,
      fun hbad ↦ ModuleColor.noConfusion hbad⟩⟩

/-- Natural transformation `γ : LCut ⟶ Cut ⋙ ofAssoc` (HA Remark 4.2.2.8). -/
noncomputable def gammaNat : lcutFunctor.{u} ⟶ cutFunctor.{u} ⋙ LMOperators.ofAssoc where
  app k := gammaComponent (deltaObj k)
  naturality {k l} α := by
    let f : deltaObj l ⟶ deltaObj k := deltaHom α
    refine LMOperators.hom_ext
      (Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some i =>
          change (gammaComponentFun (deltaObj l)).toFun ((lcutMapFun f).toFun (some i)) =
            (cutMapFun f).toFun ((gammaComponentFun (deltaObj k)).toFun (some i))
          cases h1 : (lcutMapFun f).toFun (some i) with
          | none =>
            by_cases hilt : i.down.1 < (deltaObj k).len
            · simp only [gammaComponentFun, hilt, ↓reduceDIte]
              symm
              cases h2 : (cutMapFun f).toFun (some ⟨⟨i.down.1, hilt⟩⟩) with
              | none => rfl
              | some j =>
                have hgap := (cutMapFun_eq_some f ⟨⟨i.down.1, hilt⟩⟩ j).1 h2
                have hbad : (lcutMapFun f).toFun (some i) = some ⟨j.down.castSucc⟩ := by
                  refine (lcutMapFun_eq_some f i ⟨j.down.castSucc⟩).2 ?_
                  simp only [lcutInGap, Fin.val_castSucc, j.down.2, ↓reduceDIte]
                  exact hgap
                rw [h1] at hbad; cases hbad
            · simp [gammaComponentFun, hilt]
              rfl
          | some j =>
            have hgap := (lcutMapFun_eq_some f i j).1 h1
            by_cases hjlt : j.down.1 < (deltaObj l).len
            · simp only [lcutInGap, hjlt, ↓reduceDIte] at hgap
              have hilt : i.down.1 < (deltaObj k).len :=
                Nat.lt_of_lt_of_le hgap.2 (Nat.le_of_lt_succ (f.toOrderHom _).2)
              simp only [gammaComponentFun, hjlt, hilt, ↓reduceDIte]
              symm
              exact (cutMapFun_eq_some f ⟨⟨i.down.1, hilt⟩⟩ ⟨⟨j.down.1, hjlt⟩⟩).2 hgap
            · simp only [gammaComponentFun, hjlt, ↓reduceDIte]
              simp only [lcutInGap, hjlt, ↓reduceDIte] at hgap
              by_cases hilt : i.down.1 < (deltaObj k).len
              · simp only [hilt, ↓reduceDIte]
                symm
                cases h2 : (cutMapFun f).toFun (some ⟨⟨i.down.1, hilt⟩⟩) with
                | none => rfl
                | some j' =>
                  have hg2 := (cutMapFun_eq_some f ⟨⟨i.down.1, hilt⟩⟩ j').1 h2
                  have hle : (f.toOrderHom j'.down.succ).1 ≤
                      (f.toOrderHom (Fin.last (deltaObj l).len)).1 :=
                    f.toOrderHom.monotone (show j'.down.succ ≤ Fin.last (deltaObj l).len from
                      Nat.le_of_lt_succ (Nat.succ_lt_succ j'.down.2))
                  exact (Nat.not_lt_of_ge (hle.trans hgap) hg2.2).elim
              · simp [hilt]; rfl))
      fun a b ↦ by
        constructor
        · rintro ⟨i, j, ha, hb, ⟨rfl, hilt⟩, hab⟩
          have hga := (lcutMapFun_eq_some f a i).1 ha
          have hgb := (lcutMapFun_eq_some f b i).1 hb
          simp only [lcutInGap, hilt, ↓reduceDIte] at hga hgb
          have halt : a.down.1 < (deltaObj k).len :=
            Nat.lt_of_lt_of_le hga.2 (Nat.le_of_lt_succ (f.toOrderHom _).2)
          have hblt : b.down.1 < (deltaObj k).len :=
            Nat.lt_of_lt_of_le hgb.2 (Nat.le_of_lt_succ (f.toOrderHom _).2)
          refine ⟨⟨⟨a.down.1, halt⟩⟩, ⟨⟨b.down.1, hblt⟩⟩,
            by show (gammaComponentFun _).toFun (some a) = _; simp only [gammaComponentFun, halt, ↓reduceDIte]; rfl,
            by show (gammaComponentFun _).toFun (some b) = _; simp only [gammaComponentFun, hblt, ↓reduceDIte]; rfl,
            ⟨⟨⟨⟨i.down.1, hilt⟩⟩,
              (cutMapFun_eq_some f ⟨⟨a.down.1, halt⟩⟩ ⟨⟨i.down.1, hilt⟩⟩).2 hga,
              (cutMapFun_eq_some f ⟨⟨b.down.1, hblt⟩⟩ ⟨⟨i.down.1, hilt⟩⟩).2 hgb⟩,
              (hab rfl).2⟩,
            fun heq ↦ ⟨ULift.ext (Fin.ext
              (congrArg (fun z : ULift.{u} (Fin (deltaObj k).len) ↦ z.down.1) heq)),
              halt⟩⟩
        · rintro ⟨i, j, ha, hb, ⟨⟨r, hra, hrb⟩, hij⟩, -⟩
          by_cases halt : a.down.1 < (deltaObj k).len
          · by_cases hblt : b.down.1 < (deltaObj k).len
            · change (gammaComponentFun _).toFun (some a) = some i at ha
              change (gammaComponentFun _).toFun (some b) = some j at hb
              simp only [gammaComponentFun, halt, hblt, ↓reduceDIte] at ha hb
              have ha1 := Option.some.inj ha
              have hb1 := Option.some.inj hb
              subst ha1 hb1
              have hga := (cutMapFun_eq_some f _ r).1 hra
              have hgb := (cutMapFun_eq_some f _ r).1 hrb
              have ha' : (lcutMapFun f).toFun (some a) = some ⟨r.down.castSucc⟩ := by
                refine (lcutMapFun_eq_some f a ⟨r.down.castSucc⟩).2 ?_
                simp only [lcutInGap, Fin.val_castSucc, r.down.2, ↓reduceDIte]; exact hga
              have hb' : (lcutMapFun f).toFun (some b) = some ⟨r.down.castSucc⟩ := by
                refine (lcutMapFun_eq_some f b ⟨r.down.castSucc⟩).2 ?_
                simp only [lcutInGap, Fin.val_castSucc, r.down.2, ↓reduceDIte]; exact hgb
              exact ⟨⟨r.down.castSucc⟩, ⟨r.down.castSucc⟩, ha', hb', ⟨rfl, r.down.2⟩,
                fun _ ↦ ⟨⟨⟨r.down.castSucc⟩, ha', hb'⟩, hij⟩⟩
            · change (gammaComponentFun _).toFun (some b) = some j at hb
              simp [gammaComponentFun, hblt] at hb
          · change (gammaComponentFun _).toFun (some a) = some i at ha
            simp [gammaComponentFun, halt] at ha

/-- Underlying functor `DeltaOp × Fin 2 ⥤ LMOperators` of `γ` (HA Remark 4.2.2.8). -/
noncomputable def gammaFunctor : DeltaOp.{u} × Fin 2 ⥤ LMOperators.{u} where
  obj p :=
    match p.2 with
    | ⟨0, _⟩ => lcutFunctor.obj p.1
    | ⟨1, _⟩ => LMOperators.ofAssoc.obj (cutFunctor.obj p.1)
  map {p q} φ :=
    match p, q, φ with
    | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => lcutFunctor.map φ.1
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨1, _⟩⟩, φ => LMOperators.ofAssoc.map (cutFunctor.map φ.1)
    | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨1, _⟩⟩, φ => lcutFunctor.map φ.1 ≫ gammaNat.app y
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
  map_id p := by
    rcases p with ⟨x, ⟨kp, hkp⟩⟩
    match kp, hkp with
    | 0, _ => exact lcutFunctor.map_id x
    | 1, _ =>
      change LMOperators.ofAssoc.map (cutFunctor.map (𝟙 x)) = 𝟙 _
      rw [cutFunctor.map_id, LMOperators.ofAssoc.map_id]
  map_comp {p q r} φ ψ := by
    rcases p with ⟨x, ⟨kp, hkp⟩⟩
    rcases q with ⟨y, ⟨kq, hkq⟩⟩
    rcases r with ⟨z, ⟨kr, hkr⟩⟩
    match kp, hkp, kq, hkq, kr, hkr with
    | 0, _, 0, _, 0, _ => exact lcutFunctor.map_comp φ.1 ψ.1
    | 1, _, 1, _, 1, _ =>
      change LMOperators.ofAssoc.map (cutFunctor.map (φ.1 ≫ ψ.1)) =
        LMOperators.ofAssoc.map (cutFunctor.map φ.1) ≫ LMOperators.ofAssoc.map (cutFunctor.map ψ.1)
      rw [cutFunctor.map_comp, LMOperators.ofAssoc.map_comp]
    | 0, _, 0, _, 1, _ =>
      change lcutFunctor.map (φ.1 ≫ ψ.1) ≫ gammaNat.app z =
        lcutFunctor.map φ.1 ≫ lcutFunctor.map ψ.1 ≫ gammaNat.app z
      rw [lcutFunctor.map_comp, Category.assoc]
    | 0, _, 1, _, 1, _ =>
      change lcutFunctor.map (φ.1 ≫ ψ.1) ≫ gammaNat.app z =
        (lcutFunctor.map φ.1 ≫ gammaNat.app y) ≫ (cutFunctor ⋙ LMOperators.ofAssoc).map ψ.1
      rw [lcutFunctor.map_comp, Category.assoc, gammaNat.naturality ψ.1, Category.assoc]
    | 1, _, 0, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 1, _, 0, _, 1, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 0, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)
    | 1, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)

/-- The functor `γ : N(Δ)^op × Δ¹ ⟶ N(LM^⊗)` (HA Remark 4.2.2.8), restricting to `LCut` at `0`
and to `Cut ⋙ ofAssoc` at `1`. -/
noncomputable def gammaNerve : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ lmNerve.{u} where
  app n := ↾fun p ↦
    let e : Fin (n.unop.len + 1) ⥤ Fin 2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone.functor
    (Functor.prod' p.1 e ⋙ gammaFunctor.{u} : ComposableArrows LMOperators.{u} n.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

/-- Vertex `1` of `Δ[1]`, as a 0-simplex. -/
noncomputable abbrev deltaOneVertex1 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))

/-- Restricting `γ` to `{1} ⊆ Δ¹` recovers `Cut ≫ inclAssocLM`. -/
theorem gammaNerve_at_one :
    lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) ≫ gammaNerve =
      cutNerve ≫ inclAssocLM := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change LMOperators.ofAssoc.map (cutFunctor.map (σ.map' i (i + 1))) =
    𝟙 _ ≫ LMOperators.ofAssoc.map (cutFunctor.map (σ.map' i (i + 1))) ≫ 𝟙 _
  simp

/-! ### `𝒞^⊛` and `ℳ^⊛` (HA Notation 4.2.2.17) -/

/-- The simplicial set `𝒞^⊛ := 𝒞^⊗ ×_{N(Assoc^⊗)} N(Δ)^op` (HA Notation 4.2.2.17). -/
noncomputable abbrev cCircObj {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) : SSet.{u} :=
  pullback p_C cutNerve

/-- Canonical projection `𝒞^⊛ ⟶ N(Δ)^op`. -/
noncomputable abbrev cCircProj {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) :
    cCircObj p_C ⟶ deltaOpNerve.{u} :=
  pullback.snd p_C cutNerve

/-- `n`-simplex of the ambient simplicial set `ℳ̄` (HA Notation 4.2.2.17): a map `σ : Δ[n] → N(Δ)^op`
and a map `H : Δ[n] × Δ¹ → ℳ^⊗` over `(σ × id) ≫ γ`. -/
structure MCircAmbientSimplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u})
    (n : SimplexCategory) where
  base : (stdSimplex.obj n : SSet.{u}) ⟶ deltaOpNerve.{u}
  hom : (stdSimplex.obj n : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ M_tens
  over_gamma : hom ≫ q_M = (base ▷ (Δ[1] : SSet.{u})) ≫ gammaNerve

theorem MCircAmbientSimplex.ext {M_tens : SSet.{u}} {q_M : M_tens ⟶ lmNerve.{u}}
    {n : SimplexCategory} {x y : MCircAmbientSimplex q_M n}
    (hb : x.base = y.base) (hh : x.hom = y.hom) : x = y := by
  cases x; cases y; subst hb hh; rfl

/-- The ambient simplicial set `ℳ̄` of HA Notation 4.2.2.17. -/
noncomputable abbrev mCircAmbient {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u}) : SSet.{u} where
  obj n := MCircAmbientSimplex q_M n.unop
  map {m n} s := ↾fun x ↦
    { base := stdSimplex.map s.unop ≫ x.base
      hom := (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom
      over_gamma := by
        rw [Category.assoc, x.over_gamma, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight] }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ MCircAmbientSimplex.ext (by simp) (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    MCircAmbientSimplex.ext (by simp) (by
      change (stdSimplex.map (f ≫ g).unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom =
        (stdSimplex.map g.unop ▷ (Δ[1] : SSet.{u})) ≫
          (stdSimplex.map f.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- The full simplicial subset `ℳ^⊛ ⊆ ℳ̄` spanned by vertices whose corresponding morphism
`α : Δ¹ ⟶ ℳ^⊗` is inert (HA Notation 4.2.2.17). -/
noncomputable def mCircSubcomplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u}) :
    (mCircAmbient q_M).Subcomplex where
  obj n := { x | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    IsInertEdge (q_M ≫ lmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫ x.hom) }
  map s x hx v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫
        (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) =
        lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (v ≫ stdSimplex.map s.unop))
          (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change IsInertEdge (q_M ≫ lmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v) (𝟙 (Δ[1] : SSet.{u})) ≫
        (stdSimplex.map s.unop ▷ (Δ[1] : SSet.{u})) ≫ x.hom)
    rw [← Category.assoc, hlift]
    exact hx (v ≫ stdSimplex.map s.unop)

/-- The simplicial set `ℳ^⊛` (HA Notation 4.2.2.17). -/
noncomputable abbrev mCircObj {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u}) : SSet.{u} :=
  (mCircSubcomplex q_M : SSet.{u})

/-- Restriction at `{1} ⊆ Δ¹`: `ℳ̄ ⟶ pullback q_M (cutNerve ≫ inclAssocLM)`. -/
noncomputable def mCircAmbientToBase {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u}) :
    mCircAmbient q_M ⟶ pullback q_M (cutNerve ≫ inclAssocLM) :=
  pullback.lift
    { app n := match n with
        | op k => ↾fun (x : MCircAmbientSimplex q_M k) ↦
          SSet.yonedaEquiv
            (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫ x.hom)
      naturality m n s := by
        cases m with | op m =>
        cases n with | op n =>
        let f : n ⟶ m := s.unop
        have hs : s = f.op := rfl
        rw [hs]
        refine ConcreteCategory.hom_ext _ _ fun (x : MCircAmbientSimplex q_M m) ↦ ?_
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
            (stdSimplex.map f ▷ (Δ[1] : SSet.{u})) ≫ x.hom) =
          M_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫ x.hom))
        rw [SSet.yonedaEquiv_naturality]
        congr 1 }
    { app n := match n with
        | op k => ↾fun (x : MCircAmbientSimplex q_M k) ↦ SSet.yonedaEquiv x.base
      naturality m n s := by
        cases m with | op m =>
        cases n with | op n =>
        exact ConcreteCategory.hom_ext _ _ fun (x : MCircAmbientSimplex q_M m) ↦
          (SSet.yonedaEquiv_naturality _ _).symm }
    (by
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      cases n with | op k =>
      change q_M.app (op k) (SSet.yonedaEquiv
          (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫ x.hom)) =
        (cutNerve ≫ inclAssocLM).app (op k) (SSet.yonedaEquiv x.base)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [Category.assoc, x.over_gamma, ← Category.assoc]
      have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex1) ≫
          (x.base ▷ (Δ[1] : SSet.{u})) =
          x.base ≫ lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd]
          exact (SSet.comp_const _ _).symm
      rw [hfac, Category.assoc, gammaNerve_at_one])

/-- Canonical projection `ℳ^⊛ ⟶ 𝒞^⊛` for a `𝒞`-left-tensored ∞-category `q_M : M_tens ⟶ LM^⊗`
with `𝒞^⊗ = pullback q_M inclAssocLM`. -/
noncomputable def mCircToCCirc {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u}) :
    mCircObj q_M ⟶ cCircObj (pullback.snd q_M inclAssocLM) :=
  (mCircSubcomplex q_M).ι ≫ mCircAmbientToBase q_M ≫
    pullback.lift
      (pullback.lift (pullback.fst q_M (cutNerve ≫ inclAssocLM))
        (pullback.snd q_M (cutNerve ≫ inclAssocLM) ≫ cutNerve)
        (by rw [pullback.condition, Category.assoc]))
      (pullback.snd q_M (cutNerve ≫ inclAssocLM))
      (by simp)

/-- Canonical projection `ℳ̄ ⟶ 𝒞^⊛` when `ℳ = 𝒞` is left-tensored over itself
(`M_tens = pullback p_C lmForgetNerve`). -/
noncomputable def mCircAmbientToCCircSelf {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) :
    mCircAmbient (pullback.snd p_C lmForgetNerve) ⟶ cCircObj p_C :=
  mCircAmbientToBase (pullback.snd p_C lmForgetNerve) ≫
    pullback.lift
      (pullback.fst _ _ ≫ pullback.fst p_C lmForgetNerve)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, Category.assoc]
        have hcomp : inclAssocLM ≫ lmForgetNerve = 𝟙 assocNerve.{u} := by
          refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
          cases n with | op k =>
          induction k using SimplexCategory.rec with | _ m =>
          refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
          change σ.map' i (i + 1) = 𝟙 _ ≫ σ.map' i (i + 1) ≫ 𝟙 _
          simp
        rw [hcomp, Category.comp_id])

/-- Canonical projection `𝒩^⊛ ⟶ 𝒞^⊛` for `𝒩 = 𝒞` left-tensored over `𝒞`. -/
noncomputable def mCircToCCircSelf {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u}) :
    mCircObj (pullback.snd p_C lmForgetNerve) ⟶ cCircObj p_C :=
  (mCircSubcomplex (pullback.snd p_C lmForgetNerve)).ι ≫ mCircAmbientToCCircSelf p_C

/-! ### The `𝒞`-linear forgetful functor `RMod_A(𝒞)^⊗ ⟶ 𝒞^⊗ ×_{Assoc^⊗} LM^⊗` -/

/-- Normalization of `prAssoc` at `RMOperators.modObj` for an arbitrary object of `LM^⊗`. -/
theorem prAssoc_obj_modObj (B : LMOperators.{u}) :
    prAssoc.obj (B, RMOperators.modObj) = lmToAssoc.obj B := by
  rcases B with ⟨⟨n⟩, c⟩
  simp [prAssoc, prArity, lmToAssoc]

/-- Normalization of `prAssoc` on morphisms `(β, 𝟙 RMOperators.modObj)`. -/
theorem prAssoc_map_modObj {B B' : LMOperators.{u}} (β : B ⟶ B') :
    eqToHom (prAssoc_obj_modObj B).symm ≫
      prAssoc.map (X := (B, RMOperators.modObj)) (Y := (B', RMOperators.modObj))
        (β, 𝟙 RMOperators.modObj) ≫
      eqToHom (prAssoc_obj_modObj B') = lmToAssoc.map β := by
  let hBobj := prAssoc_obj_modObj B
  let hB'obj := prAssoc_obj_modObj B'
  have hB : prArity B RMOperators.modObj = B.1.arity :=
    congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) hBobj
  have hB' : prArity B' RMOperators.modObj = B'.1.arity :=
    congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) hB'obj
  have hcastB : ∀ i : ULift.{u} (Fin B.1.arity),
      ((prEquiv B RMOperators.modObj).symm ⟨Fin.cast hB.symm i.down⟩).1.1 = i := fun i ↦ by
    simp only [prEquiv, ↓reduceDIte]
    exact ULift.ext (Fin.ext rfl)
  have hcastB' : ∀ p : PrElem B' RMOperators.modObj,
      Fin.cast hB' ((prEquiv B' RMOperators.modObj p).down) = p.1.1.down := fun p ↦ by
    simp only [prEquiv, ↓reduceDIte]
    exact Fin.ext rfl
  have heqToHom_some : ∀ {S T : AssocOperators.{u}} (h : S = T)
      (i : ULift.{u} (Fin S.base.arity)),
      (eqToHom h).1.1.toFun (some i) =
        some ⟨Fin.cast (congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) h) i.down⟩ := by
    intro S T h i; subst h; rfl
  have heqToHom_le : ∀ {S T : AssocOperators.{u}} (h : S = T)
      (a b : ULift.{u} (Fin S.base.arity)), (eqToHom h).1.2 a b ↔ a = b := by
    intro S T h a b; subst h; rfl
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none =>
      exact ((eqToHom hBobj.symm ≫
        prAssoc.map (X := (B, RMOperators.modObj)) (Y := (B', RMOperators.modObj))
          (β, 𝟙 RMOperators.modObj) ≫
        eqToHom hB'obj).1.1.map_point).trans β.1.1.map_point.symm
    | some i =>
      change (eqToHom hB'obj).1.1.toFun
        ((prMapFun β (𝟙 RMOperators.modObj)).toFun
          ((eqToHom hBobj.symm).1.1.toFun (some i))) = β.1.1.toFun (some i)
      rw [heqToHom_some hBobj.symm i]
      dsimp only [prMapFun]
      have hp1 : ((prEquiv B RMOperators.modObj).symm ⟨Fin.cast hB.symm i.down⟩).1.1 = i :=
        hcastB i
      cases hi : β.1.1.toFun (some i) with
      | none =>
        have hnone : β.1.1.toFun
            (some ((prEquiv B RMOperators.modObj).symm ⟨Fin.cast hB.symm i.down⟩).1.1) = none := by
          rw [hp1]; exact hi
        erw [prMapFunAux_eq_none_left β (𝟙 RMOperators.modObj) _ hnone]
        exact (eqToHom hB'obj).1.1.map_point
      | some j =>
        have hsome : β.1.1.toFun
            (some ((prEquiv B RMOperators.modObj).symm ⟨Fin.cast hB.symm i.down⟩).1.1) = some j := by
          rw [hp1]; exact hi
        erw [prMapFunAux_eq_some β (𝟙 RMOperators.modObj) _ hsome rfl]
        erw [heqToHom_some hB'obj]
        exact congrArg some (ULift.ext (hcastB' _))
  · have hproj : ∀ p q : PrElem B RMOperators.modObj, p.1.2 = q.1.2 :=
      fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)
    change (∃ i j, _ ∧ _ ∧ _ ∧ _) ↔ β.1.2 a b
    constructor
    · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hkl, hpr⟩, -⟩
      have hi' : i = ⟨Fin.cast hB.symm a.down⟩ :=
        Option.some.inj (hi.symm.trans (heqToHom_some hBobj.symm a))
      have hj' : j = ⟨Fin.cast hB.symm b.down⟩ :=
        Option.some.inj (hj.symm.trans (heqToHom_some hBobj.symm b))
      subst hi' hj'
      have hkl' : k = l := (heqToHom_le hB'obj k l).1 hkl
      have h1 := (hpr hkl').1
      dsimp only [prAssoc, prMapLe] at h1
      rwa [hcastB a, hcastB b] at h1
    · intro hab
      obtain ⟨j, haj, hbj⟩ := β.2.1.1 a b hab
      refine ⟨⟨Fin.cast hB.symm a.down⟩, ⟨Fin.cast hB.symm b.down⟩,
        heqToHom_some hBobj.symm a, heqToHom_some hBobj.symm b, ?_, ?_⟩
      · let q : PrElem B' RMOperators.modObj := ⟨(j, ⟨⟨0, by decide⟩⟩), Or.inr rfl⟩
        refine ⟨prEquiv _ _ q, prEquiv _ _ q, ?_, ?_, (heqToHom_le hB'obj _ _).2 rfl, fun _ ↦ ?_⟩
        · change prMapFunAux β (𝟙 RMOperators.modObj)
            ((prEquiv _ _).symm ⟨Fin.cast hB.symm a.down⟩) = some (prEquiv _ _ q)
          exact (prMapFunAux_eq β (𝟙 RMOperators.modObj) _ q).2
            ⟨by rw [hcastB a]; exact haj,
             congrArg some (ULift.ext (Subsingleton.elim _ _))⟩
        · change prMapFunAux β (𝟙 RMOperators.modObj)
            ((prEquiv _ _).symm ⟨Fin.cast hB.symm b.down⟩) = some (prEquiv _ _ q)
          exact (prMapFunAux_eq β (𝟙 RMOperators.modObj) _ q).2
            ⟨by rw [hcastB b]; exact hbj,
             congrArg some (ULift.ext (Subsingleton.elim _ _))⟩
        · dsimp only [prAssoc, prMapLe]
          rw [hcastB a, hcastB b]
          exact ⟨hab, hproj _ _⟩
      · intro heq
        rw [heqToHom_le hBobj.symm]
        exact ULift.ext ((Fin.cast_inj hB.symm).1 (congrArg ULift.down heq))

theorem prAssocNerve_modObj :
    lift (𝟙 lmNerve.{u})
        (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫
      prAssocNerve = lmForgetNerve := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun i ↦ prAssoc_obj_modObj (σ.obj i)) (fun i hi ↦ ?_)
  have hmap := prAssoc_map_modObj (σ.map' i (i + 1))
  let φ : (σ.obj ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m)⟩, RMOperators.modObj) ⟶
      (σ.obj ⟨i + 1, Nat.succ_lt_succ hi⟩, RMOperators.modObj) :=
    (σ.map' i (i + 1), 𝟙 RMOperators.modObj)
  have hmove : prAssoc.map φ =
      eqToHom (prAssoc_obj_modObj _) ≫ lmToAssoc.map (σ.map' i (i + 1)) ≫
        eqToHom (prAssoc_obj_modObj _).symm := by
    calc prAssoc.map φ
        = (eqToHom (prAssoc_obj_modObj _) ≫ eqToHom (prAssoc_obj_modObj _).symm) ≫
            prAssoc.map φ ≫
            (eqToHom (prAssoc_obj_modObj _) ≫ eqToHom (prAssoc_obj_modObj _).symm) := by simp
      _ = eqToHom (prAssoc_obj_modObj _) ≫
            (eqToHom (prAssoc_obj_modObj _).symm ≫ prAssoc.map φ ≫
              eqToHom (prAssoc_obj_modObj _)) ≫
            eqToHom (prAssoc_obj_modObj _).symm := by simp only [Category.assoc]
      _ = eqToHom (prAssoc_obj_modObj _) ≫ lmToAssoc.map (σ.map' i (i + 1)) ≫
            eqToHom (prAssoc_obj_modObj _).symm := by rw [hmap]
  change prAssoc.map φ = _
  exact hmove

/-- The `𝒞`-linear forgetful functor `RMod_A(𝒞)^⊗ ⟶ 𝒞^⊗ ×_{Assoc^⊗} LM^⊗` induced by evaluation
at `𝔪 ∈ RM^⊗` (HA §4.8.4, p. 738). -/
noncomputable def rModAForget {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    rModAObj p_C A ⟶ pullback p_C lmForgetNerve :=
  pullback.lift
    { app n := match n with
        | op k => ↾fun (x : RModASimplex p_C A k) ↦
          SSet.yonedaEquiv
            (lift (𝟙 (stdSimplex.obj k : SSet.{u}))
              (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫ x.map)
      naturality m n s := by
        cases m with | op m =>
        cases n with | op n =>
        let f : n ⟶ m := s.unop
        have hs : s = f.op := rfl
        rw [hs]
        refine ConcreteCategory.hom_ext _ _ fun (x : RModASimplex p_C A m) ↦ ?_
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
            (stdSimplex.map f ▷ rmNerve.{u}) ≫ x.map) =
          C_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫ x.map))
        rw [SSet.yonedaEquiv_naturality]
        congr 1 }
    (rModAProj p_C A)
    (by
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      cases n with | op k =>
      change p_C.app (op k) (SSet.yonedaEquiv
          (lift (𝟙 (stdSimplex.obj k : SSet.{u}))
            (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫ x.map)) =
        lmForgetNerve.app (op k) (SSet.yonedaEquiv x.base)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      rw [Category.assoc, x.over_pr, ← Category.assoc]
      have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u}))
          (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫
          (x.base ⊗ₘ 𝟙 rmNerve.{u}) =
          x.base ≫ lift (𝟙 lmNerve.{u})
            (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
            CartesianMonoidalCategory.lift_snd]
          exact (SSet.comp_const _ _).symm
      rw [hfac, Category.assoc, prAssocNerve_modObj])

theorem rModAForget_comp_snd {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    rModAForget p_C A ≫ pullback.snd p_C lmForgetNerve = rModAProj p_C A :=
  pullback.lift_snd _ _ _

/-- Induced ambient map `RMod_A(𝒞)^⊛ ⟶ 𝒩̄` obtained by postcomposing with `rModAForget`. -/
noncomputable def rModACircForgetAmbient {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    mCircObj (rModAProj p_C A) ⟶ mCircAmbient (pullback.snd p_C lmForgetNerve) where
  app n := match n with
    | op k => ↾fun x ↦
      { base := x.1.base
        hom := x.1.hom ≫ rModAForget p_C A
        over_gamma := by
          rw [Category.assoc, rModAForget_comp_snd, x.1.over_gamma] }
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    exact ConcreteCategory.hom_ext _ _ fun x ↦
      MCircAmbientSimplex.ext rfl (by simp [Category.assoc])

/-- Canonical projection `p' : RMod_A(𝒞)^⊛ ⟶ 𝒞^⊛` factoring through `rModACircForgetAmbient`. -/
noncomputable def rModACircToCCirc {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    mCircObj (rModAProj p_C A) ⟶ cCircObj p_C :=
  rModACircForgetAmbient p_C A ≫ mCircAmbientToCCircSelf p_C

end Ch04S08S04I010Helpers

namespace HASpec

open Ch04S08S04I010Helpers

/-- Higher Algebra, Lemma 4.8.4.10 (September 18, 2017, printed pp. 738–739). Let `𝒞^⊗` be a
monoidal ∞-category containing an algebra object `A`, and let `𝒩 = 𝒞`, regarded as an ∞-category
left-tensored over `𝒞`. Consider the commutative diagram `𝒩^⊛ ←[G] RMod_A(𝒞)^⊛` over `𝒞^⊛` with
structure maps `q : 𝒩^⊛ → 𝒞^⊛` and `p' : RMod_A(𝒞)^⊛ → 𝒞^⊛`, where `G` is determined by the
`𝒞`-linear forgetful functor `RMod_A(𝒞) → 𝒞`. Then there exists a functor
`F : 𝒩^⊛ → RMod_A(𝒞)^⊛` and a natural transformation `u : id_{𝒩^⊛} → G ∘ F` which exhibits `F`
as a left adjoint to `G` relative to `𝒞^⊛` (HA Definition 7.3.2.2 and Remark 7.3.2.3). Moreover,
`F` determines a `𝒞`-linear functor from `𝒞` to `RMod_A(𝒞)` (characterized by HA Lemma 4.8.4.12
as carrying locally `q`-coCartesian edges to locally `p'`-coCartesian edges).

Since `(mCircSubcomplex q_N).ι` is a monomorphism, the condition
`G ≫ (mCircSubcomplex q_N).ι = rModACircForgetAmbient p_C A` uniquely identifies `G` as the
restriction of the `𝒞`-linear forgetful functor to `RMod_A(𝒞)^⊛ → 𝒩^⊛` (and automatically implies
`G ≫ q = p'`). Note on source notation (HA September 18, 2017, p. 738): the printed diagram labels
the horizontal map `G^⊗` and the source `RMod_A^{A_∞}(𝒞)^⊛`, whereas the text immediately below
uses `G` and `RMod_A(𝒞)^⊛`. The proof on p. 739 already states that the projections are locally
coCartesian fibrations (Lemma 4.2.2.20), agreeing with Lemma 4.8.4.12 and this Lean statement. -/
def rightModuleForgetfulRelativeLeftAdjoint : Prop :=
  ∀ (C_tens : SSet.{u}) [C_tens.Quasicategory] (p_C : C_tens ⟶ assocNerve.{u}),
    IsOperadCocartesianFibration assocNerveProj p_C →
    ∀ (A : assocNerve.{u} ⟶ C_tens),
      A ≫ p_C = 𝟙 assocNerve.{u} →
      IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A →
      let q_N : pullback p_C lmForgetNerve ⟶ lmNerve.{u} := pullback.snd p_C lmForgetNerve
      let C_circ : SSet.{u} := cCircObj p_C
      let N_circ : SSet.{u} := mCircObj q_N
      let R_circ : SSet.{u} := mCircObj (rModAProj p_C A)
      let q : N_circ ⟶ C_circ := mCircToCCircSelf p_C
      let p' : R_circ ⟶ C_circ := rModACircToCCirc p_C A
      ∃ (G : R_circ ⟶ N_circ)
        (F : N_circ ⟶ R_circ)
        (u : AdjunctionUnitTransformation F G)
        (hN : N_circ.Quasicategory),
        G ≫ (mCircSubcomplex q_N).ι = rModACircForgetAmbient p_C A ∧
        G ≫ q = p' ∧
        F ≫ p' = q ∧
        @AdjunctionUnitTransformation.IsUnit _ _ _ _ u hN ∧
        u.h ≫ q = fst N_circ (Δ[1] : SSet.{u}) ≫ q ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ N_circ,
          IsLocallyCocartesianEdge q e → IsLocallyCocartesianEdge p' (e ≫ F))

end HASpec
