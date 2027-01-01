module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatBaseChange
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Flat inner fibrations over simplices and products of simplices
(Higher Algebra, Lemmas B.3.19, B.3.20, B.3.21)

This module proves:
- Lemma B.3.19 (`isFlat_comp_surj_stdSimplex`): postcomposition of a flat inner fibration
  `M ⟶ Δ[n]` with a surjective simplex map `Δ[n] ⟶ Δ[m]` is a flat inner fibration.
- Lemma B.3.20 (`isWeaklyContractible_middleSlice_stdSimplex`): for a flat inner fibration
  `p : M ⟶ Δ[n]` (`n ≥ 2`), `E ∈ M_n`, `a ∈ M_{/E}` over `0`, the middle slice over `{1, ..., n-1}`
  is weakly contractible.
- Lemma B.3.21 (`isFlat_comp_prod_snd_stdSimplex`): postcomposition of a flat inner fibration
  `M ⟶ Δ[n] ⊗ Δ[m]` with the projection `snd : Δ[n] ⊗ Δ[m] ⟶ Δ[m]` is a flat inner fibration.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-! ### 0. Inner fibrations and pullback squares between standard simplices -/

/-- Every map between standard simplices is an inner fibration. -/
theorem innerFibrations_stdSimplex_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    innerFibrations (stdSimplex.map f : (Δ[n] : SSet.{u}) ⟶ Δ[m]) := by
  exact (innerFibration_iff _).1 ((innerFibration_iff_quasicategory_of_iso_nerve
    (stdSimplex.isoNerve.{u} m) _).2 inferInstance)

/-- The projection `snd : Δ[n] ⊗ Δ[m] ⟶ Δ[m]` is an inner fibration. -/
theorem innerFibrations_prod_snd_stdSimplex (n m : ℕ) :
    innerFibrations (snd (Δ[n] : SSet.{u}) (Δ[m] : SSet.{u})) := by
  exact (innerFibration_iff _).1 inferInstance

/-- A commuting square of standard simplices whose top map is injective on vertices and whose
vertices form a pullback in `Fin` is a pullback square in `SSet`. -/
private theorem isPullback_stdSimplex_map {a b c d : ℕ}
    (u : ⦋a⦌ ⟶ ⦋b⦌) (v : ⦋a⦌ ⟶ ⦋c⦌) (p : ⦋b⦌ ⟶ ⦋d⦌) (q : ⦋c⦌ ⟶ ⦋d⦌)
    (hu_inj : Function.Injective u.toOrderHom)
    (hcomm : u ≫ p = v ≫ q)
    (hsurj : ∀ (y : Fin (b + 1)) (z : Fin (c + 1)), p.toOrderHom y = q.toOrderHom z →
      ∃ t : Fin (a + 1), u.toOrderHom t = y ∧ v.toOrderHom t = z) :
    IsPullback (stdSimplex.map u : (Δ[a] : SSet.{u}) ⟶ Δ[b]) (stdSimplex.map v)
      (stdSimplex.map p) (stdSimplex.map q) := by
  have hsq : (stdSimplex.map u : (Δ[a] : SSet.{u}) ⟶ Δ[b]) ≫ stdSimplex.map p =
      stdSimplex.map v ≫ stdSimplex.map q := by
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, hcomm]
  have hmono : Mono (stdSimplex.map u : (Δ[a] : SSet.{u}) ⟶ Δ[b]) :=
    mono_stdSimplex_map_of_injective u.toOrderHom hu_inj
  -- Helper: given a cone `s`, construct the unique lift on `r`-simplices.
  have liftVal : ∀ (s : PullbackCone (stdSimplex.map p : (Δ[b] : SSet.{u}) ⟶ Δ[d]) (stdSimplex.map q))
      (r : SimplexCategory) (x : s.pt.obj (op r)),
      { y : (Δ[a] : SSet.{u}).obj (op r) //
        (stdSimplex.map u).app (op r) y = s.fst.app (op r) x ∧
        (stdSimplex.map v).app (op r) y = s.snd.app (op r) x } := by
    intro s r x
    induction r using SimplexCategory.rec with | _ r =>
    have hx : ∀ t : Fin (r + 1), ∃ w : Fin (a + 1),
        u.toOrderHom w = (s.fst.app (op ⦋r⦌) x) t ∧ v.toOrderHom w = (s.snd.app (op ⦋r⦌) x) t := by
      intro t
      have hw := congrArg (fun h : s.pt ⟶ Δ[d] ↦ (h.app (op ⦋r⦌) x) t) s.condition
      exact hsurj _ _ hw
    choose w hw₁ hw₂ using hx
    have hw_mon : Monotone w := by
      intro t₁ t₂ ht
      by_contra hlt; push Not at hlt
      have hle : u.toOrderHom (w t₂) ≤ u.toOrderHom (w t₁) := u.toOrderHom.monotone (le_of_lt hlt)
      have hle' : (s.fst.app (op ⦋r⦌) x) t₁ ≤ (s.fst.app (op ⦋r⦌) x) t₂ :=
        (stdSimplex.objEquiv (s.fst.app (op ⦋r⦌) x)).toOrderHom.monotone ht
      rw [← hw₁ t₁, ← hw₁ t₂] at hle'
      exact absurd (hu_inj (le_antisymm hle hle')) (ne_of_lt hlt)
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨w, hw_mon⟩), ?_, ?_⟩
    · apply stdSimplex.ext; intro t; exact hw₁ t
    · apply stdSimplex.ext; intro t; exact hw₂ t
  refine ⟨⟨hsq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    { app := fun r ↦ TypeCat.ofHom fun x ↦ (liftVal s r.unop x).1
      naturality := fun r₁ r₂ α ↦ by
        ext x
        apply (mono_iff_injective ((stdSimplex.map u : (Δ[a] : SSet.{u}) ⟶ Δ[b]).app r₂)).1 inferInstance
        change (stdSimplex.map u).app r₂ (liftVal s r₂.unop (s.pt.map α x)).1 =
          (stdSimplex.map u).app r₂ ((Δ[a] : SSet.{u}).map α (liftVal s r₁.unop x).1)
        rw [(liftVal s r₂.unop (s.pt.map α x)).2.1, sset_nat_apply, sset_nat_apply,
          (liftVal s r₁.unop x).2.1] })
    (fun s ↦ by ext ⟨r⟩ x; exact (liftVal s r x).2.1)
    (fun s ↦ by ext ⟨r⟩ x; exact (liftVal s r x).2.2)
    (fun s l hl₁ _ ↦ (cancel_mono (stdSimplex.map u)).1 (by
      rw [hl₁]; ext ⟨r⟩ x; exact ((liftVal s r x).2.1).symm))⟩⟩

/-! ### 1. Lemma B.3.19 (Surjective maps of standard simplices) and Lemma B.3.20 -/

/-- For a flat inner fibration `p : M ⟶ Δ[3]` and any degeneracy `σ k : Δ[3] ⟶ Δ[2]` (`k : Fin 3`),
`p ≫ stdSimplex.σ k` is flat over `𝟙 Δ[2]`. -/
private theorem isFlatOverTriangle_comp_σ_three {M : SSet.{u}} (p : M ⟶ Δ[3])
    (hp : innerFibrations p) (hflat : IsFlat p) (k : Fin 3) :
    IsFlatOverTriangle (p ≫ stdSimplex.σ k) (𝟙 Δ[2]) := by
  have hpσ : innerFibrations (p ≫ stdSimplex.σ k) :=
    innerFibrations.comp_mem _ _ hp (innerFibrations_stdSimplex_map _)
  rw [isFlatOverTriangle_id_iff_middleSliceFiber (p ≫ stdSimplex.σ k) hpσ]
  intro E hE a ha
  let p₂ : simplicialUndercategory (ptMap a) ⟶ Δ[3] :=
    simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p
  let S : Finset (Fin 4) := Finset.univ.filter (fun t : Fin 4 ↦ (SimplexCategory.σ k).toOrderHom t = 1)
  have hiso : MiddleSliceFiber (p ≫ stdSimplex.σ k) E a ≅
      ((stdSimplex.face S).preimage p₂ : SSet.{u}) := by
    let fwd : MiddleSliceFiber (p ≫ stdSimplex.σ k) E a ⟶
        ((stdSimplex.face S).preimage p₂ : SSet.{u}) :=
      ((stdSimplex.face S).preimage p₂).lift
        (pullback.fst (simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.σ k)
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))) (by
          rintro ⟨r⟩ _ ⟨z, rfl⟩
          induction r using SimplexCategory.rec with | _ r =>
          change (p₂.app (op ⦋r⦌) ((pullback.fst (simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.σ k) (ptMap (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).app (op ⦋r⦌) z)) ∈ (stdSimplex.face S).obj (op ⦋r⦌)
          rw [stdSimplex.mem_face_iff]
          intro t
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcond := congrArg (fun f ↦ (f.app (op ⦋r⦌) z) t)
            (pullback.condition (f := simplicialUndercategoryProjection (ptMap a) ≫
              simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.σ k)
              (g := ptMap (stdSimplex.obj₀Equiv.symm (1 : Fin 3))))
          exact hcond)
    have hinv_cond : ((stdSimplex.face S).preimage p₂).ι ≫
        simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.σ k =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
      ext ⟨r⟩ z
      induction r using SimplexCategory.rec with | _ r =>
      apply stdSimplex.ext; intro t
      have hz : p₂.app (op ⦋r⦌) z.1 ∈ (stdSimplex.face S).obj (op ⦋r⦌) := z.2
      rw [stdSimplex.mem_face_iff] at hz
      have hmem := hz t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    let bwd : ((stdSimplex.face S).preimage p₂ : SSet.{u}) ⟶
        MiddleSliceFiber (p ≫ stdSimplex.σ k) E a :=
      pullback.lift ((stdSimplex.face S).preimage p₂).ι (stdSimplex.isTerminalObj₀.from _) hinv_cond
    refine { hom := fwd, inv := bwd, hom_inv_id := ?_, inv_hom_id := ?_ }
    · apply pullback.hom_ext
      · dsimp only [fwd, bwd]; erw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply (cancel_mono ((stdSimplex.face S).preimage p₂).ι).1
      dsimp only [fwd, bwd]
      erw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp]
  rw [isWeaklyContractible_iff_of_iso hiso]
  generalize hvE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = vE
  generalize hva : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) = va
  have hσE : (SimplexCategory.σ k).toOrderHom vE = 2 := by rw [← hvE]; exact hE
  have hσa : (SimplexCategory.σ k).toOrderHom va = 0 := by rw [← hva]; exact ha
  fin_cases k
  · have hS : S = {2} := by decide
    have hvE3 : vE = 3 := by fin_cases vE <;> first | decide | (exfalso; exact (by decide : ¬ _) hσE)
    have hva01 : va = 0 ∨ va = 1 := by fin_cases va <;> first | decide | (exfalso; exact (by decide : ¬ _) hσa)
    rw [hS]
    rcases hva01 with rfl | rfl
    · exact isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat
        (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) E (hvE.trans hvE3) a hva
    · exact isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat
        (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) E (hvE.trans hvE3) a hva
  · have hS : S = {1, 2} := by decide
    have hvE3 : vE = 3 := by fin_cases vE <;> first | decide | (exfalso; exact (by decide : ¬ _) hσE)
    have hva0 : va = 0 := by fin_cases va <;> first | decide | (exfalso; exact (by decide : ¬ _) hσa)
    rw [hS]
    exact isWeaklyContractible_middleSlice_three p hp hflat E (hvE.trans hvE3) a (hva.trans hva0)
  · have hS : S = {1} := by decide
    have hvE23 : vE = 2 ∨ vE = 3 := by fin_cases vE <;> first | decide | (exfalso; exact (by decide : ¬ _) hσE)
    have hva0 : va = 0 := by fin_cases va <;> first | decide | (exfalso; exact (by decide : ¬ _) hσa)
    rw [hS]
    rcases hvE23 with rfl | rfl
    · exact isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat
        (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) E hvE a (hva.trans hva0)
    · exact isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat
        (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) E hvE a (hva.trans hva0)

/-- Base case of Lemma B.3.19: postcomposition with a single degeneracy `stdSimplex.σ i`. -/
private theorem isFlat_comp_σ_stdSimplex {m : ℕ} {M : SSet.{u}} (p : M ⟶ Δ[m + 1])
    (hp : innerFibrations p) (hflat : IsFlat p) (i : Fin (m + 1)) :
    IsFlat (p ≫ stdSimplex.σ i) := by
  have hpσ : innerFibrations (p ≫ stdSimplex.σ i) :=
    innerFibrations.comp_mem _ _ hp (innerFibrations_stdSimplex_map _)
  have : InnerFibration (p ≫ stdSimplex.σ i) := (innerFibration_iff _).2 hpσ
  intro σ
  let f : ⦋2⦌ ⟶ ⦋m⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv σ)
  have hσ_eq : σ = stdSimplex.map f := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_map]; exact (Equiv.symm_apply_apply _ _).symm
  let a : Fin (m + 1) := f.toOrderHom 0
  let b : Fin (m + 1) := f.toOrderHom 1
  let c : Fin (m + 1) := f.toOrderHom 2
  by_cases hstrict : a < b ∧ b < c
  · rcases hstrict with ⟨hab, hbc⟩
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hσ_apply : ∀ t : Fin (m + 2),
        ((SimplexCategory.σ i).toOrderHom t).val = if t.val ≤ i.val then t.val else t.val - 1 := by
      intro t
      change (Fin.predAbove i t).val = _
      by_cases h : t.val ≤ i.val
      · rw [Fin.predAbove_of_le_castSucc i t (Fin.le_iff_val_le_val.2 h), ite_eq_left h]; rfl
      · rw [Fin.predAbove_of_castSucc_lt i t (Fin.lt_def.2 (Nat.lt_of_not_le h)), ite_eq_right h]; rfl
    by_cases hi_mem : i = a ∨ i = b ∨ i = c
    · -- Preimage has 4 elements: `IsPullback φ (stdSimplex.σ k) (stdSimplex.σ i) σ`.
      have hex : ∃ (k : Fin 3) (g : ⦋3⦌ ⟶ ⦋m + 1⦌),
          Function.Injective g.toOrderHom ∧
          g ≫ SimplexCategory.σ i = SimplexCategory.σ k ≫ f ∧
          (∀ (y : Fin (m + 2)) (z : Fin 3), (SimplexCategory.σ i).toOrderHom y = f.toOrderHom z →
            ∃ t : Fin 4, g.toOrderHom t = y ∧ (SimplexCategory.σ k).toOrderHom t = z) := by
        rcases hi_mem with rfl | rfl | rfl
        · let gFun : Fin 4 → Fin (m + 2) := fun t ↦
            match t with
            | ⟨0, _⟩ => ⟨a.val, by omega⟩
            | ⟨1, _⟩ => ⟨a.val + 1, by omega⟩
            | ⟨2, _⟩ => ⟨b.val + 1, by omega⟩
            | ⟨3, _⟩ => ⟨c.val + 1, by omega⟩
          let g : ⦋3⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.Hom.mk ⟨gFun, fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> simp [gFun] at hxy ⊢ <;> omega⟩
          refine ⟨0, g, fun x y hxy ↦ by
            change gFun x = gFun y at hxy
            fin_cases x <;> fin_cases y <;> simp [gFun, Fin.ext_iff] at hxy ⊢ <;> omega,
            by
              ext t : 3
              apply Fin.ext
              change ((SimplexCategory.σ a).toOrderHom (gFun t)).val =
                (f.toOrderHom ((SimplexCategory.σ (0 : Fin 3)).toOrderHom t)).val
              rw [hσ_apply]
              fin_cases t
              · change (if a.val ≤ a.val then a.val else a.val - 1) = a.val; split <;> omega
              · change (if a.val + 1 ≤ a.val then a.val + 1 else a.val + 1 - 1) = a.val; split <;> omega
              · change (if b.val + 1 ≤ a.val then b.val + 1 else b.val + 1 - 1) = b.val; split <;> omega
              · change (if c.val + 1 ≤ a.val then c.val + 1 else c.val + 1 - 1) = c.val; split <;> omega,
            fun y z hyz ↦ ?_⟩
          have hyz' := congrArg Fin.val hyz; rw [hσ_apply] at hyz'
          fin_cases z
          · change (if y.val ≤ a.val then y.val else y.val - 1) = a.val at hyz'
            by_cases hy : y.val ≤ a.val
            · exact ⟨0, Fin.ext (by change (gFun 0).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
            · exact ⟨1, Fin.ext (by change (gFun 1).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
          · change (if y.val ≤ a.val then y.val else y.val - 1) = b.val at hyz'
            exact ⟨2, Fin.ext (by change (gFun 2).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
          · change (if y.val ≤ a.val then y.val else y.val - 1) = c.val at hyz'
            exact ⟨3, Fin.ext (by change (gFun 3).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
        · let gFun : Fin 4 → Fin (m + 2) := fun t ↦
            match t with
            | ⟨0, _⟩ => ⟨a.val, by omega⟩
            | ⟨1, _⟩ => ⟨b.val, by omega⟩
            | ⟨2, _⟩ => ⟨b.val + 1, by omega⟩
            | ⟨3, _⟩ => ⟨c.val + 1, by omega⟩
          let g : ⦋3⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.Hom.mk ⟨gFun, fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> simp [gFun] at hxy ⊢ <;> omega⟩
          refine ⟨1, g, fun x y hxy ↦ by
            change gFun x = gFun y at hxy
            fin_cases x <;> fin_cases y <;> simp [gFun, Fin.ext_iff] at hxy ⊢ <;> omega,
            by
              ext t : 3
              apply Fin.ext
              change ((SimplexCategory.σ b).toOrderHom (gFun t)).val =
                (f.toOrderHom ((SimplexCategory.σ (1 : Fin 3)).toOrderHom t)).val
              rw [hσ_apply]
              fin_cases t
              · change (if a.val ≤ b.val then a.val else a.val - 1) = a.val; split <;> omega
              · change (if b.val ≤ b.val then b.val else b.val - 1) = b.val; split <;> omega
              · change (if b.val + 1 ≤ b.val then b.val + 1 else b.val + 1 - 1) = b.val; split <;> omega
              · change (if c.val + 1 ≤ b.val then c.val + 1 else c.val + 1 - 1) = c.val; split <;> omega,
            fun y z hyz ↦ ?_⟩
          have hyz' := congrArg Fin.val hyz; rw [hσ_apply] at hyz'
          fin_cases z
          · change (if y.val ≤ b.val then y.val else y.val - 1) = a.val at hyz'
            exact ⟨0, Fin.ext (by change (gFun 0).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
          · change (if y.val ≤ b.val then y.val else y.val - 1) = b.val at hyz'
            by_cases hy : y.val ≤ b.val
            · exact ⟨1, Fin.ext (by change (gFun 1).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
            · exact ⟨2, Fin.ext (by change (gFun 2).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
          · change (if y.val ≤ b.val then y.val else y.val - 1) = c.val at hyz'
            exact ⟨3, Fin.ext (by change (gFun 3).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
        · let gFun : Fin 4 → Fin (m + 2) := fun t ↦
            match t with
            | ⟨0, _⟩ => ⟨a.val, by omega⟩
            | ⟨1, _⟩ => ⟨b.val, by omega⟩
            | ⟨2, _⟩ => ⟨c.val, by omega⟩
            | ⟨3, _⟩ => ⟨c.val + 1, by omega⟩
          let g : ⦋3⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.Hom.mk ⟨gFun, fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> simp [gFun] at hxy ⊢ <;> omega⟩
          refine ⟨2, g, fun x y hxy ↦ by
            change gFun x = gFun y at hxy
            fin_cases x <;> fin_cases y <;> simp [gFun, Fin.ext_iff] at hxy ⊢ <;> omega,
            by
              ext t : 3
              apply Fin.ext
              change ((SimplexCategory.σ c).toOrderHom (gFun t)).val =
                (f.toOrderHom ((SimplexCategory.σ (2 : Fin 3)).toOrderHom t)).val
              rw [hσ_apply]
              fin_cases t
              · change (if a.val ≤ c.val then a.val else a.val - 1) = a.val; split <;> omega
              · change (if b.val ≤ c.val then b.val else b.val - 1) = b.val; split <;> omega
              · change (if c.val ≤ c.val then c.val else c.val - 1) = c.val; split <;> omega
              · change (if c.val + 1 ≤ c.val then c.val + 1 else c.val + 1 - 1) = c.val; split <;> omega,
            fun y z hyz ↦ ?_⟩
          have hyz' := congrArg Fin.val hyz; rw [hσ_apply] at hyz'
          fin_cases z
          · change (if y.val ≤ c.val then y.val else y.val - 1) = a.val at hyz'
            exact ⟨0, Fin.ext (by change (gFun 0).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
          · change (if y.val ≤ c.val then y.val else y.val - 1) = b.val at hyz'
            exact ⟨1, Fin.ext (by change (gFun 1).val = y.val; simp [gFun]; split_ifs at hyz' <;> omega), by decide⟩
          · change (if y.val ≤ c.val then y.val else y.val - 1) = c.val at hyz'
            by_cases hy : y.val ≤ c.val
            · exact ⟨2, Fin.ext (by change (gFun 2).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
            · exact ⟨3, Fin.ext (by change (gFun 3).val = y.val; simp [gFun]; split_ifs at hyz'; omega), by decide⟩
      obtain ⟨k, g, hg_inj, hcomm_g, hsurj_g⟩ := hex
      have hpb_base : IsPullback (stdSimplex.map g : (Δ[3] : SSet.{u}) ⟶ Δ[m + 1])
          (stdSimplex.σ k) (stdSimplex.σ i) σ := by
        rw [hσ_eq]; exact isPullback_stdSimplex_map g (SimplexCategory.σ k) (SimplexCategory.σ i) f
          hg_inj hcomm_g hsurj_g
      have hpb_tot : IsPullback (pullback.fst p (stdSimplex.map g))
          (pullback.snd p (stdSimplex.map g) ≫ stdSimplex.σ k) (p ≫ stdSimplex.σ i) σ :=
        (IsPullback.of_hasPullback p (stdSimplex.map g)).paste_vert hpb_base
      have hpφ_ifib : innerFibrations (pullback.snd p (stdSimplex.map g)) :=
        innerFibrations.of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map g)) hp
      have hpφ_flat : IsFlat (pullback.snd p (stdSimplex.map g)) :=
        hflat.of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map g))
      have hflat3 : IsFlatOverTriangle (pullback.snd p (stdSimplex.map g) ≫ stdSimplex.σ k) (𝟙 Δ[2]) :=
        isFlatOverTriangle_comp_σ_three (pullback.snd p (stdSimplex.map g)) hpφ_ifib hpφ_flat k
      let hiso := hpb_tot.isoPullback
      have hpb_iso : IsPullback hiso.inv (pullback.snd (p ≫ stdSimplex.σ i) σ)
          (pullback.snd p (stdSimplex.map g) ≫ stdSimplex.σ k) (𝟙 Δ[2]) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; simp [hiso]⟩
      have hflat_snd : IsFlatOverTriangle (pullback.snd (p ≫ stdSimplex.σ i) σ) (𝟙 Δ[2]) :=
        isFlatOverTriangle_of_isPullback hpb_iso (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hflat3)
      rw [isFlatOverTriangle_iff_pullback_fst]
      exact (isFlatOverTriangle_id_iff_pullback_fst _).1 hflat_snd
    · -- `i ∉ {a, b, c}`: preimage has 3 elements, `IsPullback (stdSimplex.map g) (𝟙 Δ[2]) (stdSimplex.σ i) σ`.
      push Not at hi_mem
      rcases hi_mem with ⟨hia, hib, hic⟩
      let liftV : Fin (m + 1) → Fin (m + 2) := fun x ↦
        if x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
      let g : ⦋2⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ liftV (f.toOrderHom t),
        fun x y hxy ↦ by
          have hle : (f.toOrderHom x).val ≤ (f.toOrderHom y).val := f.toOrderHom.monotone hxy
          dsimp only [liftV]; split_ifs <;> simp <;> omega⟩
      have hg_inj : Function.Injective g.toOrderHom := by
        intro x y hxy
        have hf_inj : Function.Injective f.toOrderHom := by
          intro u v huv
          fin_cases u <;> fin_cases v
          · rfl
          · exact absurd huv (ne_of_lt hab)
          · exact absurd huv (ne_of_lt (lt_trans hab hbc))
          · exact absurd huv (ne_of_gt hab)
          · rfl
          · exact absurd huv (ne_of_lt hbc)
          · exact absurd huv (ne_of_gt (lt_trans hab hbc))
          · exact absurd huv (ne_of_gt hbc)
          · rfl
        apply hf_inj; apply Fin.ext
        have hval := congrArg Fin.val hxy
        change (liftV (f.toOrderHom x)).val = (liftV (f.toOrderHom y)).val at hval
        dsimp only [liftV] at hval
        split_ifs at hval <;> simp only at hval <;> omega
      have hcomm_g : g ≫ SimplexCategory.σ i = 𝟙 ⦋2⦌ ≫ f := by
        ext t : 3; apply Fin.ext
        rw [Category.id_comp]; change ((SimplexCategory.σ i).toOrderHom (liftV (f.toOrderHom t))).val = _
        rw [hσ_apply]; dsimp only [liftV]
        have hne : f.toOrderHom t ≠ i := by
          fin_cases t
          · exact hia.symm
          · exact hib.symm
          · exact hic.symm
        have hne' : (f.toOrderHom t).val ≠ i.val := fun h ↦ hne (Fin.ext h)
        split_ifs <;> simp only at * <;> omega
      have hsurj_g : ∀ (y : Fin (m + 2)) (z : Fin 3),
          (SimplexCategory.σ i).toOrderHom y = f.toOrderHom z →
          ∃ t : Fin 3, g.toOrderHom t = y ∧ (𝟙 ⦋2⦌ : ⦋2⦌ ⟶ ⦋2⦌).toOrderHom t = z := by
        intro y z hyz
        refine ⟨z, ?_, rfl⟩
        apply Fin.ext
        have hyz' := congrArg Fin.val hyz; rw [hσ_apply] at hyz'
        have hne : (f.toOrderHom z).val ≠ i.val := by
          intro h; have h' : i = f.toOrderHom z := Fin.ext h.symm
          fin_cases z
          · exact hia h'
          · exact hib h'
          · exact hic h'
        change (liftV (f.toOrderHom z)).val = y.val
        dsimp only [liftV]
        split_ifs at hyz' ⊢ <;> simp only <;> omega
      have hpb_base : IsPullback (stdSimplex.map g : (Δ[2] : SSet.{u}) ⟶ Δ[m + 1])
          (𝟙 Δ[2]) (stdSimplex.σ i) σ := by
        rw [hσ_eq]
        rw [← (show (stdSimplex.map (𝟙 ⦋2⦌) : (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ from stdSimplex.map_id _)]
        exact
          isPullback_stdSimplex_map g (𝟙 ⦋2⦌) (SimplexCategory.σ i) f hg_inj hcomm_g hsurj_g
      have hpb_tot : IsPullback (pullback.fst p (stdSimplex.map g))
          (pullback.snd p (stdSimplex.map g)) (p ≫ stdSimplex.σ i) σ := by
        simpa only [Category.comp_id] using
          (IsPullback.of_hasPullback p (stdSimplex.map g)).paste_vert hpb_base
      have hflat_g : IsFlatOverTriangle (pullback.snd p (stdSimplex.map g)) (𝟙 Δ[2]) :=
        isFlatOverTriangle_of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map g)) (𝟙 Δ[2])
          (by rw [Category.id_comp]; exact hflat (stdSimplex.map g))
      let hiso := hpb_tot.isoPullback
      have hpb_iso : IsPullback hiso.inv (pullback.snd (p ≫ stdSimplex.σ i) σ)
          (pullback.snd p (stdSimplex.map g)) (𝟙 Δ[2]) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; simp [hiso]⟩
      have hflat_snd : IsFlatOverTriangle (pullback.snd (p ≫ stdSimplex.σ i) σ) (𝟙 Δ[2]) :=
        isFlatOverTriangle_of_isPullback hpb_iso (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hflat_g)
      rw [isFlatOverTriangle_iff_pullback_fst]
      exact (isFlatOverTriangle_id_iff_pullback_fst _).1 hflat_snd
  · -- Degenerate 2-simplex `σ`: flat by `IsFlatOverTriangle.of_degenerate`.
    apply IsFlatOverTriangle.of_degenerate (p ≫ stdSimplex.σ i) σ
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono]
    exact fun h ↦ hstrict ⟨h (by decide : (0 : Fin 3) < 1), h (by decide : (1 : Fin 3) < 2)⟩

/-- **Higher Algebra, Lemma B.3.19.**
Let `p : M ⟶ Δ[n]` be a flat inner fibration and `f : ⦋n⦌ ⟶ ⦋m⦌` a surjective morphism in `Δ`.
Then `p ≫ stdSimplex.map f : M ⟶ Δ[m]` is a flat inner fibration. -/
theorem isFlat_comp_surj_stdSimplex {n m : ℕ} {M : SSet.{u}} (p : M ⟶ Δ[n])
    (hp : innerFibrations p) (hflat : IsFlat p) (f : ⦋n⦌ ⟶ ⦋m⦌)
    (hf : Function.Surjective f.toOrderHom) :
    IsFlat (p ≫ stdSimplex.map f) := by
  let W : MorphismProperty SimplexCategory := fun X _ g ↦
    ∀ {V : SSet.{u}} (q : V ⟶ stdSimplex.obj X), innerFibrations q →
      IsFlat q → IsFlat (q ≫ stdSimplex.map g)
  have : Epi f := SimplexCategory.epi_iff_surjective.2 hf
  refine SimplexCategory.epi_induction (motive := W) ?_ ?_ f p hp hflat
  · intro X V q _ hq
    rw [show (stdSimplex.map (𝟙 X) : stdSimplex.{u}.obj X ⟶ _) = 𝟙 _ from stdSimplex.map_id _, Category.comp_id]
    exact hq
  · intro X Y g i ih V q hq hflatq
    rw [stdSimplex.map_comp, ← Category.assoc]
    exact ih _ (innerFibrations.comp_mem _ _ hq (innerFibrations_stdSimplex_map _))
      (isFlat_comp_σ_stdSimplex q hq hflatq i)

/-- **Higher Algebra, Lemma B.3.20.**
If `p : M ⟶ Δ[n]` (`n ≥ 2`) is a flat inner fibration, `E ∈ M_n`, and `a ∈ M_{/E}` lies over `0`,
then the middle slice `((M_{/E})_{a/}) ×_{Δ[n]} Δ{1, ..., n-1}` is weakly contractible. -/
theorem isWeaklyContractible_middleSlice_stdSimplex {n : ℕ} (hn : 2 ≤ n)
    {M : SSet.{u}} (p : M ⟶ Δ[n]) (hp : innerFibrations p) (hflat : IsFlat p)
    (E : M _⦋0⦌) (hE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = Fin.last n)
    (a : (simplicialOvercategory (ptMap E)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) = 0) :
    IsWeaklyContractible (((stdSimplex.face
      (Finset.univ.filter (fun t : Fin (n + 1) ↦ 0 < t ∧ t < Fin.last n))).preimage
        (simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p)) : SSet.{u}) := by
  let qFun : Fin (n + 1) → Fin 3 := fun t ↦
    if t = 0 then 0 else if t = Fin.last n then 2 else 1
  let q : ⦋n⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨qFun, fun x y hxy ↦ by
    dsimp only [qFun]
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hy0 : y = 0
      · subst hy0; exact absurd (le_antisymm hxy (Fin.zero_le x)) hx0
      · by_cases hxl : x = Fin.last n
        · subst hxl; have : y = Fin.last n := le_antisymm (Fin.le_last y) hxy
          simp [hx0, this]
        · by_cases hyl : y = Fin.last n
          · subst hyl; simp only [hx0, hy0, hxl, ↓reduceIte]; decide
          · simp [hx0, hy0, hxl, hyl]⟩
  have hq_surj : Function.Surjective q.toOrderHom := by
    intro y; fin_cases y
    · exact ⟨0, by change qFun 0 = 0; simp [qFun]⟩
    · let t : Fin (n + 1) := ⟨1, by omega⟩
      refine ⟨t, ?_⟩
      change qFun t = 1
      have h1 : t ≠ 0 := by intro h; have := congrArg Fin.val h; change 1 = 0 at this; contradiction
      have h2 : t ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; change 1 = n at this; omega
      simp [qFun, h1, h2]
    · refine ⟨Fin.last n, ?_⟩
      have hne : Fin.last n ≠ (0 : Fin (n + 1)) := by
        intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
      change qFun (Fin.last n) = 2; simp [qFun, hne]
  have hpq_ifib : innerFibrations (p ≫ stdSimplex.map q) :=
    innerFibrations.comp_mem _ _ hp (innerFibrations_stdSimplex_map q)
  have hpq_flat : IsFlat (p ≫ stdSimplex.map q) :=
    isFlat_comp_surj_stdSimplex p hp hflat q hq_surj
  have hE2 : stdSimplex.obj₀Equiv ((p ≫ stdSimplex.map q).app (op ⦋0⦌) E) = 2 := by
    change q.toOrderHom (stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E)) = 2
    rw [hE]
    have hne : Fin.last n ≠ (0 : Fin (n + 1)) := by
      intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
    change qFun (Fin.last n) = 2; simp [qFun, hne]
  have ha0 : stdSimplex.obj₀Equiv
      ((simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.map q).app (op ⦋0⦌) a) = 0 := by
    change q.toOrderHom (stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a)) = 0
    rw [ha]; change qFun 0 = 0; simp [qFun]
  have hwc := (isFlatOverTriangle_id_iff_middleSliceFiber (p ≫ stdSimplex.map q) hpq_ifib).1
    (hpq_flat (𝟙 Δ[2])) E hE2 a ha0
  -- Identify `MiddleSliceFiber (p ≫ stdSimplex.map q) E a` with the preimage of `S = {1, ..., n-1}`.
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun t : Fin (n + 1) ↦ 0 < t ∧ t < Fin.last n)
  let p₂ : simplicialUndercategory (ptMap a) ⟶ Δ[n] :=
    simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p
  have hq_eq_one : ∀ t : Fin (n + 1), q.toOrderHom t = 1 ↔ t ∈ S := by
    intro t
    change qFun t = 1 ↔ t ∈ S
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qFun]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases htl : t = Fin.last n
      · subst htl; simp [ht0]
      · simp only [ht0, htl, ↓reduceIte, true_iff]
        exact ⟨Fin.pos_iff_ne_zero.2 ht0, lt_of_le_of_ne (Fin.le_last t) htl⟩
  have hiso : MiddleSliceFiber (p ≫ stdSimplex.map q) E a ≅
      ((stdSimplex.face S).preimage p₂ : SSet.{u}) := by
    let fwd : MiddleSliceFiber (p ≫ stdSimplex.map q) E a ⟶
        ((stdSimplex.face S).preimage p₂ : SSet.{u}) :=
      ((stdSimplex.face S).preimage p₂).lift
        (pullback.fst (simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.map q)
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))) (by
          rintro ⟨r⟩ _ ⟨z, rfl⟩
          induction r using SimplexCategory.rec with | _ r =>
          change p₂.app (op ⦋r⦌) ((pullback.fst (simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.map q) (ptMap (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).app (op ⦋r⦌) z) ∈ (stdSimplex.face S).obj (op ⦋r⦌)
          rw [stdSimplex.mem_face_iff]; intro t
          rw [← hq_eq_one]
          exact congrArg (fun f ↦ (f.app (op ⦋r⦌) z) t)
            (pullback.condition (f := simplicialUndercategoryProjection (ptMap a) ≫
              simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.map q)
              (g := ptMap (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))))
    have hinv_cond : ((stdSimplex.face S).preimage p₂).ι ≫
        simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p ≫ stdSimplex.map q =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
      ext ⟨r⟩ z
      induction r using SimplexCategory.rec with | _ r =>
      apply stdSimplex.ext; intro t
      have hz : p₂.app (op ⦋r⦌) z.1 ∈ (stdSimplex.face S).obj (op ⦋r⦌) := z.2
      rw [stdSimplex.mem_face_iff] at hz
      exact (hq_eq_one _).2 (hz t)
    let bwd : ((stdSimplex.face S).preimage p₂ : SSet.{u}) ⟶
        MiddleSliceFiber (p ≫ stdSimplex.map q) E a :=
      pullback.lift ((stdSimplex.face S).preimage p₂).ι (stdSimplex.isTerminalObj₀.from _) hinv_cond
    refine { hom := fwd, inv := bwd, hom_inv_id := ?_, inv_hom_id := ?_ }
    · apply pullback.hom_ext
      · dsimp only [fwd, bwd]; erw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply (cancel_mono ((stdSimplex.face S).preimage p₂).ι).1
      dsimp only [fwd, bwd]; erw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp]
  exact (isWeaklyContractible_iff_of_iso hiso).1 hwc

/-! ### 2. Lemma B.3.21 (Projection from a product of standard simplices) -/

/-- Base case `m = 2` of Lemma B.3.21: if `p : M ⟶ Δ[n] ⊗ Δ[2]` is a flat inner fibration,
then `p ≫ snd Δ[n] Δ[2] : M ⟶ Δ[2]` is flat over `𝟙 Δ[2]`. -/
private theorem isFlatOverTriangle_comp_prod_snd_two {n : ℕ} {M : SSet.{u}}
    (p : M ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[2]) (hp : innerFibrations p) (hflat : IsFlat p) :
    IsFlatOverTriangle (p ≫ snd (Δ[n] : SSet.{u}) Δ[2]) (𝟙 Δ[2]) := by
  have hp_snd : innerFibrations (p ≫ snd (Δ[n] : SSet.{u}) Δ[2]) :=
    innerFibrations.comp_mem _ _ hp (innerFibrations_prod_snd_stdSimplex n 2)
  rw [isFlatOverTriangle_id_iff_middleSliceFiber (p ≫ snd (Δ[n] : SSet.{u}) Δ[2]) hp_snd]
  intro E hE a ha
  -- Coordinates of `a` and `E` in `Δ[n]`.
  let j : Fin (n + 1) := stdSimplex.obj₀Equiv ((p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) E)
  let i : Fin (n + 1) := stdSimplex.obj₀Equiv
    ((simplicialOvercategoryProjection (ptMap E) ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) a)
  -- Since `a` has an edge to `E` in `M`, projecting to `Δ[n]` gives `i ≤ j`.
  have hij : i ≤ j := by
    let eEdge : (Δ[1] : SSet.{u}) ⟶ Δ[n] :=
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).val ≫
          p ≫ fst (Δ[n] : SSet.{u}) Δ[2]
    have hmon := (stdSimplex.objEquiv (SSet.yonedaEquiv eEdge)).toOrderHom.monotone
      (by decide : (0 : Fin 2) ≤ 1)
    have h0 : (SSet.yonedaEquiv eEdge) 0 = i := by
      have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl Δ[0] Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ eEdge =
          ptMap ((simplicialOvercategoryProjection (ptMap E) ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) a) := by
        dsimp only [eEdge]
        rw [← Category.assoc, hδ, ← Category.assoc,
          ← simplicialOvercategoryProjection_homEquiv (ptMap E) (ptMap a), Category.assoc,
          SSet.const_comp]
      have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
      rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
      exact this
    have h1 : (SSet.yonedaEquiv eEdge) 1 = j := by
      have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr Δ[0] Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ eEdge =
          ptMap ((p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) E) := by
        dsimp only [eEdge]
        rw [← Category.assoc, hδ, ← Category.assoc,
          (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).2, SSet.const_comp]
      have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
      rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
      exact this
    change (SSet.yonedaEquiv eEdge) 0 ≤ (SSet.yonedaEquiv eEdge) 1 at hmon
    rwa [h0, h1] at hmon
  -- Define the order-embedding `φ : Δ[N] ⟶ Δ[n] ⊗ Δ[2]` with `N = (j - i) + 2`.
  let d : ℕ := j.val - i.val
  let N : ℕ := d + 2
  have hij_val : i.val ≤ j.val := hij
  let φ₁Fun : Fin (N + 1) → Fin (n + 1) := fun t ↦
    if t = 0 then i else if h : t = Fin.last N then j else
      ⟨i.val + (t.val - 1), by
        have ht : t.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun he ↦ h (Fin.ext he))
        dsimp [N, d] at ht
        omega⟩
  let φ₂Fun : Fin (N + 1) → Fin 3 := fun t ↦
    if t = 0 then 0 else if t = Fin.last N then 2 else 1
  let φ₁ : ⦋N⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨φ₁Fun, fun x y hxy ↦ by
    dsimp only [φ₁Fun]
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]; split_ifs <;> simp only [Fin.le_iff_val_le_val] <;> omega
    · by_cases hy0 : y = 0
      · subst hy0; exact absurd (le_antisymm hxy (Fin.zero_le x)) hx0
      · by_cases hxl : x = Fin.last N
        · subst hxl; have : y = Fin.last N := le_antisymm (Fin.le_last y) hxy
          simp [hx0, this]
        · by_cases hyl : y = Fin.last N
          · subst y; simp only [hx0, hxl, hy0, ↓reduceIte, ↓reduceDIte, Fin.le_iff_val_le_val]
            have : x.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun h ↦ hxl (Fin.ext h))
            dsimp [N, d] at this; omega
          · simp only [hx0, hy0, hxl, hyl, ↓reduceIte, ↓reduceDIte, Fin.le_iff_val_le_val]
            have hx_pos : 0 < x.val := Fin.pos_iff_ne_zero.2 hx0
            have hy_pos : 0 < y.val := Fin.pos_iff_ne_zero.2 hy0
            have : x.val ≤ y.val := hxy
            omega⟩
  let φ₂ : ⦋N⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨φ₂Fun, fun x y hxy ↦ by
    dsimp only [φ₂Fun]
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hy0 : y = 0
      · subst hy0; exact absurd (le_antisymm hxy (Fin.zero_le x)) hx0
      · by_cases hxl : x = Fin.last N
        · subst hxl; have : y = Fin.last N := le_antisymm (Fin.le_last y) hxy
          simp [hx0, this]
        · by_cases hyl : y = Fin.last N
          · simp [hx0, hxl, hyl]
          · simp [hx0, hy0, hxl, hyl]⟩
  let φ : (Δ[N] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[2] :=
    lift (stdSimplex.map φ₁) (stdSimplex.map φ₂)
  -- `φ` is an order-embedding on vertices: `(φ₁ s ≤ φ₁ t ∧ φ₂ s ≤ φ₂ t) ↔ s ≤ t`.
  have hφ_emb : ∀ s t : Fin (N + 1),
      (φ₁.toOrderHom s ≤ φ₁.toOrderHom t ∧ φ₂.toOrderHom s ≤ φ₂.toOrderHom t) ↔ s ≤ t := by
    intro s t
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨φ₁.toOrderHom.monotone h, φ₂.toOrderHom.monotone h⟩⟩
    change φ₁Fun s ≤ φ₁Fun t at h1
    change φ₂Fun s ≤ φ₂Fun t at h2
    by_cases hs0 : s = 0
    · rw [hs0]; exact Fin.zero_le t
    · by_cases htl : t = Fin.last N
      · rw [htl]; exact Fin.le_last s
      · by_cases ht0 : t = 0
        · subst ht0
          have : (2 : Fin 3) ≤ 0 ∨ (1 : Fin 3) ≤ 0 := by
            by_cases hsl : s = Fin.last N
            · left; simp [φ₂Fun, hsl] at h2
            · right; simp [φ₂Fun, hs0, hsl] at h2
          rcases this with h | h <;> exact absurd h (by decide)
        · by_cases hsl : s = Fin.last N
          · subst hsl
            have : (2 : Fin 3) ≤ 1 := by simp [φ₂Fun, hs0, ht0, htl] at h2
            exact absurd this (by decide)
          · have hs_pos : 0 < s.val := Fin.pos_iff_ne_zero.2 hs0
            have ht_pos : 0 < t.val := Fin.pos_iff_ne_zero.2 ht0
            have h1' : i.val + (s.val - 1) ≤ i.val + (t.val - 1) := by
              simpa only [φ₁Fun, ↓reduceIte, ↓reduceDIte, hs0, hsl, ht0, htl, Fin.le_iff_val_le_val] using h1
            exact Fin.le_iff_val_le_val.2 (by omega)
  have hφ_inj : ∀ s t : Fin (N + 1),
      φ₁.toOrderHom s = φ₁.toOrderHom t → φ₂.toOrderHom s = φ₂.toOrderHom t → s = t := by
    intro s t h1 h2
    exact le_antisymm ((hφ_emb s t).1 ⟨le_of_eq h1, le_of_eq h2⟩)
      ((hφ_emb t s).1 ⟨le_of_eq h1.symm, le_of_eq h2.symm⟩)
  have hφ_mono : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    intro r; rcases r with ⟨r⟩
    induction r using SimplexCategory.rec with | _ r =>
    rw [mono_iff_injective]
    intro x₁ x₂ hx
    apply stdSimplex.ext; intro t
    have h1 := congrArg (fun z ↦ (z.1 : (Δ[n] : SSet.{u}) _⦋r⦌) t) hx
    have h2 := congrArg (fun z ↦ (z.2 : (Δ[2] : SSet.{u}) _⦋r⦌) t) hx
    exact hφ_inj (x₁ t) (x₂ t) h1 h2
  -- Any simplex `u : Δ[r] ⟶ Δ[n] ⊗ Δ[2]` whose vertices all lie in `im(φ)` factors through `φ`.
  have hfactor : ∀ {r : ℕ} (u : (Δ[r] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[2]),
      (∀ t : Fin (r + 1), ∃ s : Fin (N + 1),
        (SSet.yonedaEquiv (u ≫ fst (Δ[n] : SSet.{u}) Δ[2])) t = φ₁.toOrderHom s ∧
        (SSet.yonedaEquiv (u ≫ snd (Δ[n] : SSet.{u}) Δ[2])) t = φ₂.toOrderHom s) →
      ∃ u' : (Δ[r] : SSet.{u}) ⟶ Δ[N], u' ≫ φ = u := by
    intro r u hu
    choose s hs₁ hs₂ using hu
    have hs_mon : Monotone s := by
      intro t₁ t₂ ht
      refine (hφ_emb (s t₁) (s t₂)).1 ⟨?_, ?_⟩
      · rw [← hs₁ t₁, ← hs₁ t₂]
        exact (stdSimplex.objEquiv (SSet.yonedaEquiv (u ≫ fst (Δ[n] : SSet.{u}) Δ[2]))).toOrderHom.monotone ht
      · rw [← hs₂ t₁, ← hs₂ t₂]
        exact (stdSimplex.objEquiv (SSet.yonedaEquiv (u ≫ snd (Δ[n] : SSet.{u}) Δ[2]))).toOrderHom.monotone ht
    refine ⟨stdSimplex.map (SimplexCategory.Hom.mk ⟨s, hs_mon⟩), ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [φ]; rw [Category.assoc, lift_fst, ← stdSimplex.map_comp]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; exact (hs₁ t).symm
    · dsimp only [φ]; rw [Category.assoc, lift_snd, ← stdSimplex.map_comp]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; exact (hs₂ t).symm
  -- Pull back `p` along `φ` and lift `E` and `a` to `Mφ := pullback p φ`.
  let Mφ := pullback p φ
  let pφ : Mφ ⟶ Δ[N] := pullback.snd p φ
  have hE_comm : ptMap E ≫ p = ptMap (stdSimplex.obj₀Equiv.symm (Fin.last N)) ≫ φ := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [φ, ptMap]; rw [Category.assoc, Category.assoc, lift_fst, SSet.const_comp, SSet.const_comp]
      congr 1; apply stdSimplex.obj₀Equiv.injective
      change j = φ₁.toOrderHom (Fin.last N)
      have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
        intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
      change j = φ₁Fun (Fin.last N); simp [φ₁Fun, hne]
    · dsimp only [φ, ptMap]; rw [Category.assoc, Category.assoc, lift_snd, SSet.const_comp, SSet.const_comp]
      congr 1; apply stdSimplex.obj₀Equiv.injective
      change stdSimplex.obj₀Equiv ((p ≫ snd (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) E) =
        φ₂.toOrderHom (Fin.last N)
      have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
        intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
      rw [hE]; change 2 = φ₂Fun (Fin.last N); simp [φ₂Fun, hne]
  let Eφ : Mφ _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (ptMap E)
    (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last N))) hE_comm)
  have hEφ_fst : (pullback.fst p φ).app (op ⦋0⦌) Eφ = E := by
    have := SSet.yonedaEquiv_comp (pullback.lift (ptMap E)
      (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last N))) hE_comm) (pullback.fst p φ)
    rw [pullback.lift_fst, SSet.yonedaEquiv_const] at this; exact this.symm
  have hEφ_snd : stdSimplex.obj₀Equiv (pφ.app (op ⦋0⦌) Eφ) = Fin.last N := by
    have := SSet.yonedaEquiv_comp (pullback.lift (ptMap E)
      (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last N))) hE_comm) pφ
    rw [pullback.lift_snd, SSet.yonedaEquiv_const] at this
    rw [← this]; exact Equiv.apply_symm_apply _ _
  -- Lift the edge `a` (`Δ[0] ⋆ Δ[0] ⟶ M`) to `aφ ∈ (Mφ)_{/Eφ}` over `0`.
  let fa : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M :=
    (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).val
  have hfa_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fa = ptMap E :=
    (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).2
  have hfa_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fa =
      ptMap ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a) :=
    (simplicialOvercategoryProjection_homEquiv (ptMap E) (ptMap a)).symm.trans (SSet.const_comp a _)
  have hfa_verts : ∀ t : Fin 2, ∃ s : Fin (N + 1),
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2])) t = φ₁.toOrderHom s ∧
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2])) t = φ₂.toOrderHom s := by
    intro t; fin_cases t
    · refine ⟨0, ?_, ?_⟩
      · have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl Δ[0] Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
        have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
            (simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2] =
            ptMap ((simplicialOvercategoryProjection (ptMap E) ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) a) := by
          rw [← Category.assoc, hδ, ← Category.assoc, hfa_inl, SSet.const_comp]; rfl
        have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
        rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
        simpa [φ₁, φ₁Fun, i] using this
      · have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl Δ[0] Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
        have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
            (simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2] =
            ptMap ((simplicialOvercategoryProjection (ptMap E) ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) a) := by
          rw [← Category.assoc, hδ, ← Category.assoc, hfa_inl, SSet.const_comp]; rfl
        have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
        rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
        exact this.trans ha
    · refine ⟨Fin.last N, ?_, ?_⟩
      · have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr Δ[0] Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
        have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
            (simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2] =
            ptMap ((p ≫ fst (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) E) := by
          rw [← Category.assoc, hδ, ← Category.assoc, hfa_inr, SSet.const_comp]
        have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
        rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
        have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
        exact this.trans (show j = φ₁Fun (Fin.last N) by simp [φ₁Fun, hne])
      · have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr Δ[0] Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
        have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
            (simplicialJoinStdIso 0 0).inv ≫ fa ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2] =
            ptMap ((p ≫ snd (Δ[n] : SSet.{u}) Δ[2]).app (op ⦋0⦌) E) := by
          rw [← Category.assoc, hδ, ← Category.assoc, hfa_inr, SSet.const_comp]
        have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
        rw [SSet.yonedaEquiv_const, yonedaEquiv_const_comp_stdSimplex] at this
        have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
        exact this.trans (hE.trans (show 2 = φ₂Fun (Fin.last N) by simp [φ₂Fun, hne]))
  obtain ⟨fa', hfa'⟩ := hfactor ((simplicialJoinStdIso 0 0).inv ≫ fa ≫ p) (by
    intro t; simpa only [Category.assoc] using hfa_verts t)
  let faφ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Mφ :=
    pullback.lift fa ((simplicialJoinStdIso 0 0).hom ≫ fa') (by
      rw [Category.assoc, hfa', Iso.hom_inv_id_assoc])
  have hfaφ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ faφ = ptMap Eφ := by
    apply (cancel_mono (pullback.fst p φ)).1
    rw [Category.assoc, pullback.lift_fst, hfa_inr, SSet.const_comp, hEφ_fst]
  let aφHom : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (ptMap Eφ) :=
    (simplicialOvercategoryHomEquiv (ptMap Eφ) Δ[0]).symm ⟨faφ, hfaφ_inr⟩
  let aφ : (simplicialOvercategory (ptMap Eφ)) _⦋0⦌ := SSet.yonedaEquiv aφHom
  have haφ_const : ptMap aφ = aφHom := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const aφ)
  have haφ_0 : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ).app (op ⦋0⦌) aφ) = 0 := by
    have hcomp : aφHom ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pullback.fst p φ =
        ptMap ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a) := by
      rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv, Category.assoc]
      dsimp only [aφHom]; rw [Equiv.apply_symm_apply, pullback.lift_fst, hfa_inl]
    have h1 : (ptMap aφ ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ) ≫ φ =
        ptMap ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) := by
      rw [haφ_const, Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc,
        ← Category.assoc, Category.assoc aφHom, hcomp, SSet.const_comp]; rfl
    have h2_1 := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ fst (Δ[n] : SSet.{u}) Δ[2]))) h1
    have h2_2 := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ snd (Δ[n] : SSet.{u}) Δ[2]))) h1
    apply hφ_inj _ 0
    · change φ₁.toOrderHom _ = φ₁.toOrderHom 0
      simp only [ptMap, SSet.const_comp, SSet.yonedaEquiv_const] at h2_1
      exact h2_1
    · change φ₂.toOrderHom _ = φ₂.toOrderHom 0
      simp only [ptMap, SSet.const_comp, SSet.yonedaEquiv_const] at h2_2
      exact h2_2.trans ha
  -- Identify `MiddleSliceFiber (p ≫ snd Δ[n] Δ[2]) E a` with the middle slice of `pφ : Mφ ⟶ Δ[N]`.
  let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun t : Fin (N + 1) ↦ 0 < t ∧ t < Fin.last N)
  let p₂φ : simplicialUndercategory (ptMap aφ) ⟶ Δ[N] :=
    simplicialUndercategoryProjection (ptMap aφ) ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ
  let changeOv : simplicialOvercategory (ptMap Eφ) ⟶ simplicialOvercategory (ptMap E) :=
    simplicialOvercategoryChange (ptMap Eφ) (𝟙 Δ[0]) (pullback.fst p φ) (by
      rw [Category.id_comp, SSet.const_comp, hEφ_fst])
  have hchangeOv_a : ptMap aφ ≫ changeOv = ptMap a := by
    rw [haφ_const]
    apply (simplicialOvercategoryHomEquiv (ptMap E) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [aφHom]; rw [Equiv.apply_symm_apply]; exact pullback.lift_fst _ _ _
  let changeUn : simplicialUndercategory (ptMap aφ) ⟶ simplicialUndercategory (ptMap a) :=
    simplicialUndercategoryChange (ptMap aφ) (𝟙 Δ[0]) changeOv (by rw [Category.id_comp, hchangeOv_a])
  have hchangeUn_p : changeUn ≫ simplicialUndercategoryProjection (ptMap a) ≫
      simplicialOvercategoryProjection (ptMap E) ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2] =
      p₂φ ≫ stdSimplex.map φ₂ := by
    dsimp only [changeUn, changeOv, p₂φ, pφ]
    rw [← Category.assoc, simplicialUndercategoryChange_projection, Category.assoc,
      ← Category.assoc (simplicialOvercategoryChange _ _ _ _),
      simplicialOvercategoryChange_projection, Category.assoc, Category.assoc,
      ← Category.assoc (pullback.fst p φ), pullback.condition, Category.assoc, lift_snd]
    simp only [Category.assoc]
  have hφ₂_one : ∀ t : Fin (N + 1), φ₂.toOrderHom t = 1 ↔ t ∈ S := by
    intro t
    change φ₂Fun t = 1 ↔ t ∈ S
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ₂Fun]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases htl : t = Fin.last N
      · subst htl; simp [ht0]
      · simp only [ht0, htl, ↓reduceIte, true_iff]
        exact ⟨Fin.pos_iff_ne_zero.2 ht0, lt_of_le_of_ne (Fin.le_last t) htl⟩
  let toMid : ((stdSimplex.face S).preimage p₂φ : SSet.{u}) ⟶
      MiddleSliceFiber (p ≫ snd (Δ[n] : SSet.{u}) Δ[2]) E a :=
    pullback.lift (((stdSimplex.face S).preimage p₂φ).ι ≫ changeUn)
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, hchangeUn_p]
        ext ⟨r⟩ z
        induction r using SimplexCategory.rec with | _ r =>
        apply stdSimplex.ext; intro t
        have hz : p₂φ.app (op ⦋r⦌) z.1 ∈ (stdSimplex.face S).obj (op ⦋r⦌) := z.2
        rw [stdSimplex.mem_face_iff] at hz
        exact (hφ₂_one _).2 (hz t))
  have htoMid_fst : toMid ≫ pullback.fst _ _ = ((stdSimplex.face S).preimage p₂φ).ι ≫ changeUn :=
    pullback.lift_fst _ _ _
  have htoMid_iso : IsIso toMid := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k; rcases k with ⟨k⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [isIso_iff_bijective]
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · apply Subtype.ext; apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv (ptMap aφ) Δ[k]).injective; apply Subtype.ext
      apply (simplicialOvercategoryHomEquiv (ptMap Eφ) (simplicialJoin Δ[0] Δ[k])).injective
      apply Subtype.ext
      apply (cancel_mono (pullback.fst p φ)).1
      have h1 : SSet.yonedaEquiv.symm x₁.1 ≫ changeUn = SSet.yonedaEquiv.symm x₂.1 ≫ changeUn := by
        have heq : SSet.yonedaEquiv.symm x₁ ≫ toMid = SSet.yonedaEquiv.symm x₂ ≫ toMid := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, hx]
        have h2 := congrArg (· ≫ pullback.fst _ _) heq
        erw [Category.assoc (SSet.yonedaEquiv.symm x₁) toMid,
          Category.assoc (SSet.yonedaEquiv.symm x₂) toMid, htoMid_fst] at h2
        rw [← Category.assoc, ← Category.assoc] at h2
        exact h2
      have h2 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (ptMap a) Δ[k] u).val) h1
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h2
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h2
      have h3 := congrArg (fun u ↦ (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k]) u).val) h2
      rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change] at h3
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h3
      exact h3
    · -- Surjectivity: lift `y` from `MiddleSliceFiber (p ≫ snd)` to `((face S).preimage p₂φ)`.
      let yU : (Δ[k] : SSet.{u}) ⟶ simplicialUndercategory (ptMap a) :=
        SSet.yonedaEquiv.symm y ≫ pullback.fst _ _
      have hyU_snd : yU ≫ simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2] =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
        dsimp only [yU]; erw [Category.assoc, pullback.condition, ← Category.assoc]
      let g_un : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ simplicialOvercategory (ptMap E) :=
        (simplicialUndercategoryHomEquiv (ptMap a) Δ[k] yU).val
      have hg_un_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_un = ptMap a :=
        (simplicialUndercategoryHomEquiv (ptMap a) Δ[k] yU).2
      let g_ov : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ M :=
        (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k]) g_un).val
      have hg_ov_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
          g_ov = ptMap E :=
        (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k]) g_un).2
      let isoJ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
          Δ[0 + k + 1 + 0 + 1] :=
        (simplicialJoinBifunctor.mapIso (CategoryTheory.Iso.prod (simplicialJoinStdIso 0 k) (Iso.refl Δ[0]))) ≪≫
          simplicialJoinStdIso (0 + k + 1) 0
      let simplexM : (Δ[0 + k + 1 + 0 + 1] : SSet.{u}) ⟶ M := isoJ.inv ≫ g_ov
      -- Check vertex `0` maps to `(i, 0)`, last vertex to `(j, 2)`, and middle vertices to `(u_t, 1)` with `i ≤ u_t ≤ j`.
      have hv0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ 0) ≫ simplexM ≫ p =
          ptMap ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) := by
        have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ 0) ≫ isoJ.inv =
            simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
              simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
          dsimp only [isoJ]; rw [Iso.comp_inv_eq]; dsimp only [Iso.trans_hom, Functor.mapIso_hom]
          have hL := simplicialJoinInl_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
          erw [Category.assoc, ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]),
            hL, Category.assoc, ← Category.assoc (simplicialJoinInl Δ[0] Δ[k]),
            simplicialJoinStdIso_inl, simplicialJoinStdIso_inl, ← stdSimplex.map_comp]
          exact congrArg stdSimplex.map (by
            ext z : 3; fin_cases z; apply Fin.ext
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              AugmentedSimplexCategory.inl'_eval]; rfl)
        have hproj_ov : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) Δ[0] ≫ g_ov =
            g_un ≫ simplicialOvercategoryProjection (ptMap E) :=
          (simplicialOvercategoryProjection_homEquiv (ptMap E) g_un).symm
        dsimp only [simplexM]
        rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, Category.assoc,
          ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]) g_ov,
          hproj_ov, ← Category.assoc, ← Category.assoc (simplicialJoinInl Δ[0] Δ[k]) g_un,
          hg_un_inl, Category.assoc, SSet.const_comp]
      have hvl : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌
          (Fin.last (0 + k + 1 + 0 + 1))) ≫ simplexM ≫ p = ptMap (p.app (op ⦋0⦌) E) := by
        have hlast : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌
            (Fin.last (0 + k + 1 + 0 + 1))) ≫ isoJ.inv =
            simplicialJoinInr (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
          dsimp only [isoJ]; rw [Iso.comp_inv_eq]; dsimp only [Iso.trans_hom, Functor.mapIso_hom]
          have hR := simplicialJoinInr_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
          erw [← Category.assoc (simplicialJoinInr _ Δ[0]), hR, Category.id_comp, simplicialJoinStdIso_inr]
          exact congrArg stdSimplex.map (by
            ext z : 3; fin_cases z; rw [AugmentedSimplexCategory.inr'_eval]; rfl)
        dsimp only [simplexM]
        rw [← Category.assoc, ← Category.assoc, hlast, hg_ov_inr, SSet.const_comp]
      have hverts : ∀ r : Fin (0 + k + 1 + 0 + 1 + 1), ∃ s : Fin (N + 1),
          (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2])) r = φ₁.toOrderHom s ∧
          (SSet.yonedaEquiv (simplexM ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2])) r = φ₂.toOrderHom s := by
        intro r
        by_cases hr0 : r = 0
        · subst hr0; refine ⟨0, ?_, ?_⟩
          · have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ fst (Δ[n] : SSet.{u}) Δ[2]))) hv0
            rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at this
            rw [SSet.const_comp, SSet.yonedaEquiv_const] at this
            exact this
          · have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ snd (Δ[n] : SSet.{u}) Δ[2]))) hv0
            rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at this
            rw [SSet.const_comp, SSet.yonedaEquiv_const] at this
            exact this.trans ha
        · by_cases hrl : r = Fin.last (0 + k + 1 + 0 + 1)
          · subst hrl; refine ⟨Fin.last N, ?_, ?_⟩
            · have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ fst (Δ[n] : SSet.{u}) Δ[2]))) hvl
              rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at this
              have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
                intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
              rw [SSet.const_comp, SSet.yonedaEquiv_const] at this
              exact this.trans (show j = φ₁Fun (Fin.last N) by simp [φ₁Fun, hne])
            · have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ snd (Δ[n] : SSet.{u}) Δ[2]))) hvl
              rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at this
              have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
                intro h; have := congrArg Fin.val h; simp [Fin.last, N] at this
              rw [SSet.const_comp, SSet.yonedaEquiv_const] at this
              exact this.trans (hE.trans (show 2 = φ₂Fun (Fin.last N) by simp [φ₂Fun, hne]))
          · -- Middle vertex `r` (`1 ≤ r ≤ k + 1`): first coordinate `u_r` satisfies `i ≤ u_r ≤ j`,
            -- second coordinate is `1`!
            have hr_gt : 0 < r.val := Fin.pos_iff_ne_zero.2 hr0
            have hr_lt : r.val < 0 + k + 1 + 0 + 1 :=
              lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) (fun h ↦ hrl (Fin.ext h))
            let t : Fin (k + 1) := ⟨r.val - 1, by omega⟩
            let ur : Fin (n + 1) := (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2])) r
            have hur_ge : i ≤ ur := by
              have hmon := (stdSimplex.objEquiv
                (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]))).toOrderHom.monotone (Fin.zero_le r)
              have h0' := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ fst (Δ[n] : SSet.{u}) Δ[2]))) hv0
              rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at h0'
              have h0'' : (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2])) 0 = i := by
                rw [SSet.const_comp, SSet.yonedaEquiv_const] at h0'
                exact h0'
              change (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2])) 0 ≤ ur at hmon
              rwa [h0''] at hmon
            have hur_le : ur ≤ j := by
              have hmon := (stdSimplex.objEquiv
                (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]))).toOrderHom.monotone (Fin.le_last r)
              have hl' := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (q ≫ fst (Δ[n] : SSet.{u}) Δ[2]))) hvl
              rw [Category.assoc, Category.assoc, yonedaEquiv_const_comp_stdSimplex] at hl'
              have hl'' : (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]))
                  (Fin.last (0 + k + 1 + 0 + 1)) = j := by
                rw [SSet.const_comp, SSet.yonedaEquiv_const] at hl'
                exact hl'
              change ur ≤ (SSet.yonedaEquiv (simplexM ≫ p ≫ fst (Δ[n] : SSet.{u}) Δ[2]))
                (Fin.last (0 + k + 1 + 0 + 1)) at hmon
              rwa [hl''] at hmon
            have hur_snd : (SSet.yonedaEquiv (simplexM ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2])) r = 1 := by
              have hmid : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ r) ≫ isoJ.inv =
                  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t) ≫
                    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
                      simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
                dsimp only [isoJ]; rw [Iso.comp_inv_eq]; dsimp only [Iso.trans_hom, Functor.mapIso_hom]
                have hL := simplicialJoinInl_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
                erw [Category.assoc, Category.assoc,
                  ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]),
                  hL, Category.assoc, ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]),
                  simplicialJoinStdIso_inr, simplicialJoinStdIso_inl,
                  ← stdSimplex.map_comp, ← stdSimplex.map_comp]
                exact congrArg stdSimplex.map (by
                  ext z : 3; fin_cases z; apply Fin.ext
                  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
                    AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval]
                  change r.val = (0 + 1) + (r.val - 1); omega)
              have hproj_ov : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) Δ[0] ≫ g_ov =
                  g_un ≫ simplicialOvercategoryProjection (ptMap E) :=
                (simplicialOvercategoryProjection_homEquiv (ptMap E) g_un).symm
              have hproj_un : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_un =
                  yU ≫ simplicialUndercategoryProjection (ptMap a) :=
                (simplicialUndercategoryProjection_homEquiv (ptMap a) yU).symm
              have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ r) ≫
                  simplexM ≫ p ≫ snd (Δ[n] : SSet.{u}) Δ[2] =
                  SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
                dsimp only [simplexM]
                rw [Category.assoc isoJ.inv, ← Category.assoc, hmid, Category.assoc, Category.assoc,
                  ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]) g_ov,
                  hproj_ov, Category.assoc, ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]) g_un,
                  hproj_un, Category.assoc, hyU_snd, ← Category.assoc, SSet.comp_const]
              have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
              rw [yonedaEquiv_const_comp_stdSimplex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at this
              exact this
            have hur_ge' : i.val ≤ ur.val := hur_ge
            have hur_le' : ur.val ≤ j.val := hur_le
            let s : Fin (N + 1) := ⟨1 + (ur.val - i.val), by omega⟩
            have hs0 : s ≠ 0 := by
              intro h
              have hval : 1 + (ur.val - i.val) = 0 := congrArg Fin.val h
              omega
            have hsl : s ≠ Fin.last N := by
              intro h
              have hval : 1 + (ur.val - i.val) = j.val - i.val + 2 := congrArg Fin.val h
              omega
            refine ⟨s, ?_, ?_⟩
            · change ur = φ₁Fun s
              simp only [φ₁Fun, hs0, hsl, ↓reduceIte, ↓reduceDIte]
              apply Fin.ext; change ur.val = i.val + (1 + (ur.val - i.val) - 1); omega
            · rw [hur_snd]; change 1 = φ₂Fun s; simp [φ₂Fun, hs0, hsl]
      obtain ⟨gM', hgM'⟩ := hfactor (simplexM ≫ p) (by
        intro r; simpa only [Category.assoc] using hverts r)
      let g_ovφ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ Mφ :=
        pullback.lift g_ov (isoJ.hom ≫ gM') (by
          rw [Category.assoc, hgM']; dsimp only [simplexM]; rw [← Category.assoc, Iso.hom_inv_id_assoc])
      have hg_ovφ_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
          g_ovφ = ptMap Eφ := by
        apply (cancel_mono (pullback.fst p φ)).1
        rw [Category.assoc, pullback.lift_fst, hg_ov_inr, SSet.const_comp, hEφ_fst]
      let g_unφ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ simplicialOvercategory (ptMap Eφ) :=
        (simplicialOvercategoryHomEquiv (ptMap Eφ) (simplicialJoin Δ[0] Δ[k])).symm ⟨g_ovφ, hg_ovφ_inr⟩
      have hg_unφ_change : g_unφ ≫ changeOv = g_un := by
        apply (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k])).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        dsimp only [g_unφ]; rw [Equiv.apply_symm_apply]; exact pullback.lift_fst _ _ _
      have hg_unφ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_unφ = ptMap aφ := by
        apply (simplicialOvercategoryHomEquiv (ptMap Eφ) Δ[0]).injective
        apply Subtype.ext
        apply (cancel_mono (pullback.fst p φ)).1
        have h1 := congrArg (fun u ↦ (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] u).val)
          (show (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_unφ) ≫ changeOv =
              ptMap aφ ≫ changeOv by rw [Category.assoc, hg_unφ_change, hg_un_inl, hchangeOv_a])
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change] at h1
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
        exact h1
      let yφHom : (Δ[k] : SSet.{u}) ⟶ simplicialUndercategory (ptMap aφ) :=
        (simplicialUndercategoryHomEquiv (ptMap aφ) Δ[k]).symm ⟨g_unφ, hg_unφ_inl⟩
      have hyφ_change : yφHom ≫ changeUn = yU := by
        apply (simplicialUndercategoryHomEquiv (ptMap a) Δ[k]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        dsimp only [yφHom]; rw [Equiv.apply_symm_apply]; exact hg_unφ_change
      have hyφ_mem : p₂φ.app (op ⦋k⦌) (SSet.yonedaEquiv yφHom) ∈ (stdSimplex.face S).obj (op ⦋k⦌) := by
        rw [stdSimplex.mem_face_iff]; intro t
        rw [← hφ₂_one]
        have h1 : yφHom ≫ p₂φ ≫ stdSimplex.map φ₂ =
            stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
          rw [← hchangeUn_p, ← Category.assoc, hyφ_change, hyU_snd]
        have h2 := congrArg (fun q : (Δ[k] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv q) t) h1
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
        exact h2
      refine ⟨⟨SSet.yonedaEquiv yφHom, hyφ_mem⟩, ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · rw [← SSet.yonedaEquiv_symm_comp]
        erw [Category.assoc _ toMid, htoMid_fst]
        have hsub : SSet.yonedaEquiv.symm (⟨SSet.yonedaEquiv yφHom, hyφ_mem⟩ :
            ((stdSimplex.face S).preimage p₂φ : SSet.{u}) _⦋k⦌) ≫
            ((stdSimplex.face S).preimage p₂φ).ι = yφHom := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [← Category.assoc, hsub, hyφ_change]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hpφ_ifib : innerFibrations pφ := innerFibrations.of_isPullback (IsPullback.of_hasPullback p φ) hp
  have hpφ_flat : IsFlat pφ := hflat.of_isPullback (IsPullback.of_hasPullback p φ)
  have hwc_N : IsWeaklyContractible (((stdSimplex.face S).preimage p₂φ) : SSet.{u}) :=
    isWeaklyContractible_middleSlice_stdSimplex (by omega : 2 ≤ N) pφ hpφ_ifib hpφ_flat
      Eφ hEφ_snd aφ haφ_0
  exact (isWeaklyContractible_iff_of_iso (asIso toMid)).1 hwc_N

/-- **Higher Algebra, Lemma B.3.21.**
If `p : M ⟶ Δ[n] ⊗ Δ[m]` is a flat inner fibration, then `p ≫ snd Δ[n] Δ[m] : M ⟶ Δ[m]` is a
flat inner fibration. -/
theorem isFlat_comp_prod_snd_stdSimplex {n m : ℕ} {M : SSet.{u}}
    (p : M ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[m]) (hp : innerFibrations p) (hflat : IsFlat p) :
    IsFlat (p ≫ snd (Δ[n] : SSet.{u}) Δ[m]) := by
  intro σ
  -- Pull back `p` along `Δ[n] ◁ σ : Δ[n] ⊗ Δ[2] ⟶ Δ[n] ⊗ Δ[m]`.
  have hpb_prod : IsPullback ((Δ[n] : SSet.{u}) ◁ σ) (snd (Δ[n] : SSet.{u}) Δ[2])
      (snd (Δ[n] : SSet.{u}) Δ[m]) σ :=
    ⟨⟨by rw [whiskerLeft_snd]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.fst ≫ fst (Δ[n] : SSet.{u}) Δ[m]) s.snd)
      (fun s ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition])
      (fun s ↦ lift_snd _ _)
      (fun s l hl₁ hl₂ ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, ← hl₁, Category.assoc, whiskerLeft_fst]
        · rw [lift_snd, hl₂])⟩⟩
  have hpb_tot : IsPullback (pullback.fst p ((Δ[n] : SSet.{u}) ◁ σ))
      (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ) ≫ snd (Δ[n] : SSet.{u}) Δ[2])
      (p ≫ snd (Δ[n] : SSet.{u}) Δ[m]) σ :=
    (IsPullback.of_hasPullback p ((Δ[n] : SSet.{u}) ◁ σ)).paste_vert hpb_prod
  have hp'_ifib : innerFibrations (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ)) :=
    innerFibrations.of_isPullback (IsPullback.of_hasPullback p ((Δ[n] : SSet.{u}) ◁ σ)) hp
  have hp'_flat : IsFlat (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ)) :=
    hflat.of_isPullback (IsPullback.of_hasPullback p ((Δ[n] : SSet.{u}) ◁ σ))
  have hflat2 : IsFlatOverTriangle
      (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ) ≫ snd (Δ[n] : SSet.{u}) Δ[2]) (𝟙 Δ[2]) :=
    isFlatOverTriangle_comp_prod_snd_two (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ)) hp'_ifib hp'_flat
  let hiso := hpb_tot.isoPullback
  have hpb_iso : IsPullback hiso.inv (pullback.snd (p ≫ snd (Δ[n] : SSet.{u}) Δ[m]) σ)
      (pullback.snd p ((Δ[n] : SSet.{u}) ◁ σ) ≫ snd (Δ[n] : SSet.{u}) Δ[2]) (𝟙 Δ[2]) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; simp [hiso]⟩
  have hflat_snd : IsFlatOverTriangle (pullback.snd (p ≫ snd (Δ[n] : SSet.{u}) Δ[m]) σ) (𝟙 Δ[2]) :=
    isFlatOverTriangle_of_isPullback hpb_iso (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hflat2)
  rw [isFlatOverTriangle_iff_pullback_fst]
  exact (isFlatOverTriangle_id_iff_pullback_fst _).1 hflat_snd

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
