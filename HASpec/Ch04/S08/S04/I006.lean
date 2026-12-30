module

public import HASpec.Ch04.S08.S04.I003
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting

/-!
# Relative Tensor Product with Right Modules

Formalization of the statement of Higher Algebra, Theorem 4.8.4.6
(September 18, 2017, printed pp. 734–737), including Construction 4.8.4.4 and Remark 4.8.4.5:
let `𝒦` be a small collection of simplicial sets which includes `N(Δ)^op`, let `𝒞^⊗` be a monoidal
∞-category, let `ℳ^⊗ → 𝒞^⊗` be an ∞-category right-tensored over `𝒞`, and let `A ∈ Alg(𝒞)` be an
algebra object of `𝒞`. Suppose that `𝒞` and `ℳ` admit `𝒦`-indexed colimits and that the tensor
product functors `𝒞 × 𝒞 → 𝒞` and `ℳ × 𝒞 → ℳ` preserve `𝒦`-indexed colimits separately in each
variable. Then Construction 4.8.4.4 and Remark 4.8.4.5 yield an equivalence of ∞-categories
`Φ : ℳ ⊗_𝒞 RMod_A(𝒞) → RMod_A(ℳ)`, where the tensor product is taken in `Cat_∞(𝒦)`.

## Main Definitions

* `Ch04S08S04I006Helpers.rModMSubcomplex`: `RMod_A(ℳ)` (HA Definition 4.2.1.13 / Remark 4.2.1.36).
* `Ch04S08S04I006Helpers.rModMAInfSubcomplex`: `RMod_A^{A_∞}(ℳ)` (dual of HA Definition 4.2.2.10).
* `Ch04S08S04I006Helpers.rModMToAInf`: canonical comparison `RMod_A(ℳ) ⟶ RMod_A^{A_∞}(ℳ)`
  induced by `γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)` (dual of HA Proposition 4.2.2.12).
* `Ch04S08S04I006Helpers.sigmaNerve`: the base diagram `σ` of HA Construction 4.8.4.4.
* `Ch04S08S04I006Helpers.RightModTensorMapDatum`, `Ch04S08S04I006Helpers.IsRightModTensorMapDatum`:
  lifted diagram `σ̄` of HA Construction 4.8.4.4 and induced functor
  `Ψ : ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛ ⟶ RMod_A^{A_∞}(ℳ)`.
* `HASpec.relativeTensorWithRightModules`: statement of HA Theorem 4.8.4.6.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra
open HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories
open Ch04S08S04I002Helpers Ch04S08S04I001Helpers Ch04S08S04I010Helpers Ch04S08S04I003Helpers
open scoped Simplicial

universe u

namespace Ch04S08S04I006Helpers

/-! ### Compatibility of `rModAPiA` and inert morphisms in `RM^⊗` -/

theorem inclAssocLM_comp_lmForgetNerve :
    inclAssocLM.{u} ≫ lmForgetNerve.{u} = 𝟙 assocNerve.{u} := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ by
    change σ.map' i (i + 1) = 𝟙 _ ≫ σ.map' i (i + 1) ≫ 𝟙 _
    simp)

theorem rModAPiA_comp {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    rModAPiA p_C A ≫ p_C = pullback.snd (rModAProj p_C A) inclAssocLM := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  cases n with | op k =>
  let x : RModASimplex p_C A k := (pullback.fst (rModAProj p_C A) inclAssocLM).app (op k) p
  let σ : assocNerve.{u}.obj (op k) := (pullback.snd (rModAProj p_C A) inclAssocLM).app (op k) p
  have hcond : SSet.yonedaEquiv x.base = inclAssocLM.app (op k) σ := by
    have h := ConcreteCategory.congr_hom
      (congr_app (pullback.condition (f := rModAProj p_C A) (g := inclAssocLM)) (op k)) p
    exact h
  have hbase : x.base = SSet.yonedaEquiv.symm σ ≫ inclAssocLM := by
    apply SSet.yonedaEquiv.injective
    rw [hcond, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change p_C.app (op k) (SSet.yonedaEquiv
      (lift (𝟙 (stdSimplex.obj k : SSet.{u}))
        (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫ x.map)) = σ
  rw [← SSet.yonedaEquiv_comp, Category.assoc, x.over_pr, hbase, ← Category.assoc]
  have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u}))
      (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫
      (SSet.yonedaEquiv.symm σ ≫ inclAssocLM ⊗ₘ 𝟙 rmNerve.{u}) =
      SSet.yonedaEquiv.symm σ ≫ inclAssocLM ≫
        lift (𝟙 lmNerve.{u})
          (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd]
      exact (SSet.comp_const _ _).symm
  rw [hfac, Category.assoc, Category.assoc, prAssocNerve_modObj,
    inclAssocLM_comp_lmForgetNerve, Category.comp_id, Equiv.apply_symm_apply]

/-- Strongly coCartesian characterization of inert morphisms in `RM^⊗`. -/
theorem RMOperators.isStronglyCocartesian_of_isInert {A B : RMOperators.{u}} (φ : A ⟶ B)
    (hφ : isInertFin φ.1.1) :
    RMOperators.projection.IsStronglyCocartesian (RMOperators.projection.map φ) φ where
  universal_property' {C} g φ' hlift := by
    have hg : φ.1.1 ≫ g = φ'.1.1 :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ RMOperators.projection A C (φ.1.1 ≫ g) φ' hlift
    have hpre : ∀ j : ULift.{u} (Fin B.1.arity),
        ∃! i : ULift.{u} (Fin A.1.arity), φ.1.1.toFun (some i) = some j := fun j ↦ by
      obtain ⟨x, hx, hxu⟩ := hφ j
      cases x with
      | none => exact absurd (hx.symm.trans φ.1.1.map_point) (Option.some_ne_none j)
      | some i =>
        refine ⟨i, hx, fun i' hi' ↦ Option.some.inj (hxu (some i') hi')⟩
    let pre (j : ULift.{u} (Fin B.1.arity)) : ULift.{u} (Fin A.1.arity) :=
      Classical.choose (hpre j)
    have hpre_spec (j : ULift.{u} (Fin B.1.arity)) : φ.1.1.toFun (some (pre j)) = some j :=
      (Classical.choose_spec (hpre j)).1
    have hpre_uniq (j : ULift.{u} (Fin B.1.arity)) (i : ULift.{u} (Fin A.1.arity))
        (hi : φ.1.1.toFun (some i) = some j) : i = pre j :=
      (Classical.choose_spec (hpre j)).2 i hi
    have hg_pre (j : ULift.{u} (Fin B.1.arity)) :
        g.toFun (some j) = φ'.1.1.toFun (some (pre j)) := by
      have h1 := congrArg (fun f : A.1 ⟶ C.1 ↦ f.toFun (some (pre j))) hg
      change g.toFun (φ.1.1.toFun (some (pre j))) = φ'.1.1.toFun (some (pre j)) at h1
      rwa [hpre_spec j] at h1
    have hcolor_pre (j : ULift.{u} (Fin B.1.arity)) : A.2 (pre j) = B.2 j := by
      cases hBj : B.2 j with
      | alg => exact (φ.2.2 j).1 hBj (pre j) (hpre_spec j)
      | mod =>
        obtain ⟨i₀, hi₀, hci₀, -, -⟩ := (φ.2.2 j).2 hBj
        have : i₀ = pre j := hpre_uniq j i₀ hi₀
        exact this ▸ hci₀
    let le : ULift.{u} (Fin B.1.arity) → ULift.{u} (Fin B.1.arity) → Prop :=
      fun j₁ j₂ ↦ φ'.1.2 (pre j₁) (pre j₂)
    have hvalid : RMOperators.IsValidHom B C g le := by
      refine ⟨⟨fun j₁ j₂ h ↦ ?_, fun j k hk ↦ ?_, fun _ _ _ h1 h2 ↦ φ'.2.1.2.2.1 _ _ _ h1 h2,
        fun j₁ j₂ h1 h2 ↦ ?_, fun j₁ j₂ k h1 h2 ↦ ?_⟩, fun k ↦ ⟨fun hk j hj ↦ ?_, fun hk ↦ ?_⟩⟩
      · obtain ⟨k, h1, h2⟩ := φ'.2.1.1 _ _ h
        exact ⟨k, (hg_pre j₁).trans h1, (hg_pre j₂).trans h2⟩
      · exact φ'.2.1.2.1 _ k ((hg_pre j).symm.trans hk)
      · have heq := φ'.2.1.2.2.2.1 _ _ h1 h2
        exact Option.some.inj ((hpre_spec j₁).symm.trans ((congrArg (fun i ↦ φ.1.1.toFun (some i)) heq).trans (hpre_spec j₂)))
      · exact φ'.2.1.2.2.2.2 _ _ k ((hg_pre j₁).symm.trans h1) ((hg_pre j₂).symm.trans h2)
      · rw [← hcolor_pre j]
        exact (φ'.2.2 k).1 hk (pre j) ((hg_pre j).symm.trans hj)
      · obtain ⟨i₀, hi₀, hci₀, hi₀u, hi₀min⟩ := (φ'.2.2 k).2 hk
        have hgi : g.toFun (φ.1.1.toFun (some i₀)) = some k := by
          have := congrArg (fun f : A.1 ⟶ C.1 ↦ f.toFun (some i₀)) hg
          exact this.trans hi₀
        cases hφi₀ : φ.1.1.toFun (some i₀) with
        | none =>
          rw [hφi₀] at hgi
          exact absurd (hgi.symm.trans g.map_point) (Option.some_ne_none k)
        | some j₀ =>
          have hpre0 : i₀ = pre j₀ := hpre_uniq j₀ i₀ hφi₀
          refine ⟨j₀, hφi₀ ▸ hgi, (hcolor_pre j₀).symm.trans (hpre0 ▸ hci₀), fun j hj hcj ↦ ?_,
            fun j hj ↦ ?_⟩
          · have hprej : pre j = i₀ :=
              hi₀u (pre j) ((hg_pre j).symm.trans hj) ((hcolor_pre j).trans hcj)
            exact Option.some.inj ((hpre_spec j).symm.trans
              ((congrArg (fun i ↦ φ.1.1.toFun (some i)) (hprej.trans hpre0)).trans (hpre_spec j₀)))
          · show φ'.1.2 (pre j₀) (pre j)
            rw [← hpre0]
            exact hi₀min (pre j) ((hg_pre j).symm.trans hj)
    let χ : B ⟶ C := ⟨(g, le), hvalid⟩
    have hcomp : φ ≫ χ = φ' := RMOperators.hom_ext hg fun a b ↦ by
      constructor
      · rintro ⟨j₁, j₂, hj₁, hj₂, hle, -⟩
        rw [hpre_uniq j₁ a hj₁, hpre_uniq j₂ b hj₂]
        exact hle
      · intro hab
        obtain ⟨k, ha', hb'⟩ := φ'.2.1.1 a b hab
        have hga : g.toFun (φ.1.1.toFun (some a)) = some k :=
          (congrArg (fun f : A.1 ⟶ C.1 ↦ f.toFun (some a)) hg).trans ha'
        have hgb : g.toFun (φ.1.1.toFun (some b)) = some k :=
          (congrArg (fun f : A.1 ⟶ C.1 ↦ f.toFun (some b)) hg).trans hb'
        cases hφa : φ.1.1.toFun (some a) with
        | none =>
          rw [hφa] at hga
          exact absurd (hga.symm.trans g.map_point) (Option.some_ne_none k)
        | some j₁ =>
          cases hφb : φ.1.1.toFun (some b) with
          | none =>
            rw [hφb] at hgb
            exact absurd (hgb.symm.trans g.map_point) (Option.some_ne_none k)
          | some j₂ =>
            have ha0 : a = pre j₁ := hpre_uniq j₁ a hφa
            have hb0 : b = pre j₂ := hpre_uniq j₂ b hφb
            refine ⟨j₁, j₂, hφa, hφb, ?_, fun heq ↦ ?_⟩
            · show φ'.1.2 (pre j₁) (pre j₂)
              rw [← ha0, ← hb0]
              exact hab
            · subst heq
              have : a = b := ha0.trans hb0.symm
              subst this
              exact φ.2.1.2.1 a j₁ hφa
    refine ⟨χ, ⟨show RMOperators.projection.IsHomLift g χ from
        IsHomLift.map (p := RMOperators.projection) χ, hcomp⟩, fun ψ ⟨hψlift, hψcomp⟩ ↦ ?_⟩
    have hψg : ψ.1.1 = g := (IsHomLift.eq_of_isHomLift RMOperators.projection g ψ).symm
    refine RMOperators.hom_ext hψg fun j₁ j₂ ↦ ?_
    have hcomp_le := congrArg (fun f : A ⟶ C ↦ f.1.2 (pre j₁) (pre j₂)) hψcomp
    change ψ.1.2 j₁ j₂ ↔ φ'.1.2 (pre j₁) (pre j₂)
    rw [← hcomp_le]
    constructor
    · intro h
      refine ⟨j₁, j₂, hpre_spec j₁, hpre_spec j₂, h, fun heq ↦ ?_⟩
      subst heq
      exact φ.2.1.2.1 _ _ (hpre_spec j₁)
    · rintro ⟨j₁', j₂', h1, h2, hle, -⟩
      have e1 : j₁' = j₁ := Option.some.inj (h1.symm.trans (hpre_spec j₁))
      have e2 : j₂' = j₂ := Option.some.inj (h2.symm.trans (hpre_spec j₂))
      subst e1 e2
      exact hle

/-! ### `RMod_A(ℳ)`, `RMod_A^{A_∞}(ℳ)`, and the comparison map `RMod_A(ℳ) ⟶ RMod_A^{A_∞}(ℳ)` -/

/-- Ambient simplicial set of sections `RM^⊗ ⟶ ℳ^⊗` over `RM^⊗` restricting to `A` on `Assoc^⊗`. -/
structure RModMAmbientSimplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) (n : SimplexCategoryᵒᵖ) where
  hom : (stdSimplex.obj n.unop : SSet.{u}) ⊗ rmNerve.{u} ⟶ M_tens
  over_rm : hom ≫ q_M = snd _ _
  restrict_alg :
    (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocRM) ≫ hom =
    snd _ _ ≫ A ≫ pullback.fst q_M inclAssocRM

theorem RModMAmbientSimplex.ext {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocRM} {n : SimplexCategoryᵒᵖ}
    {x y : RModMAmbientSimplex q_M A n} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; subst h; rfl

noncomputable abbrev rModMAmbient {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) : SSet.{u} where
  obj n := RModMAmbientSimplex q_M A n
  map {m n} s := ↾fun x ↦
    { hom := (stdSimplex.map s.unop ▷ rmNerve.{u}) ≫ x.hom
      over_rm := by rw [Category.assoc, x.over_rm, CartesianMonoidalCategory.whiskerRight_snd]
      restrict_alg := by
        have hcomm : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocRM) ≫
            (stdSimplex.map s.unop ▷ rmNerve.{u}) =
            (stdSimplex.map s.unop ▷ assocNerve.{u}) ≫
              (𝟙 (stdSimplex.obj m.unop : SSet.{u}) ⊗ₘ inclAssocRM) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hcomm, Category.assoc, x.restrict_alg,
          CartesianMonoidalCategory.whiskerRight_snd_assoc] }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ RModMAmbientSimplex.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    RModMAmbientSimplex.ext (by
      change (stdSimplex.map (f ≫ g).unop ▷ rmNerve.{u}) ≫ x.hom =
        (stdSimplex.map g.unop ▷ rmNerve.{u}) ≫ (stdSimplex.map f.unop ▷ rmNerve.{u}) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- The ∞-category `RMod_A(ℳ)` of right `A`-module objects of `ℳ` (dual of HA Definition 4.2.1.13
and Notation 4.2.1.14; HA Remark 4.2.1.36). -/
noncomputable def rModMSubcomplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) : (rModMAmbient q_M A).Subcomplex where
  obj n := { x | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    IsOperadMap rmNerveProj (q_M ≫ rmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ x.hom) }
  map s x hx v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from rmNerve.{u} ≫ v) (𝟙 rmNerve.{u}) ≫
        (stdSimplex.map s.unop ▷ rmNerve.{u}) =
        lift (stdSimplex.isTerminalObj₀.from rmNerve.{u} ≫ (v ≫ stdSimplex.map s.unop))
          (𝟙 rmNerve.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change IsOperadMap rmNerveProj (q_M ≫ rmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from rmNerve.{u} ≫ v) (𝟙 rmNerve.{u}) ≫
        (stdSimplex.map s.unop ▷ rmNerve.{u}) ≫ x.hom)
    rw [← Category.assoc, hlift]
    exact hx (v ≫ stdSimplex.map s.unop)

/-- Ambient simplicial set for `RMod_A^{A_∞}(ℳ)`: maps `N(Δ)^op × Δ¹ ⟶ ℳ^⊗` over `γ_R` restricting
to `Cut ≫ A` on `N(Δ)^op × {1}` (dual of HA Definition 4.2.2.10). -/
structure RModMAInfAmbientSimplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) (n : SimplexCategoryᵒᵖ) where
  hom : (stdSimplex.obj n.unop : SSet.{u}) ⊗ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) ⟶ M_tens
  over_rgamma : hom ≫ q_M = snd _ _ ≫ rGammaNerve
  restrict_alg :
    (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
      lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1)) ≫ hom =
    snd _ _ ≫ cutNerve ≫ A ≫ pullback.fst q_M inclAssocRM

theorem RModMAInfAmbientSimplex.ext {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocRM} {n : SimplexCategoryᵒᵖ}
    {x y : RModMAInfAmbientSimplex q_M A n} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; subst h; rfl

noncomputable abbrev rModMAInfAmbient {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) : SSet.{u} where
  obj n := RModMAInfAmbientSimplex q_M A n
  map {m n} s := ↾fun x ↦
    { hom := (stdSimplex.map s.unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫ x.hom
      over_rgamma := by
        rw [Category.assoc, x.over_rgamma, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      restrict_alg := by
        have hcomm : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
              lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1)) ≫
            (stdSimplex.map s.unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) =
            (stdSimplex.map s.unop ▷ deltaOpNerve.{u}) ≫
              (𝟙 (stdSimplex.obj m.unop : SSet.{u}) ⊗ₘ
                lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.tensorHom_snd]
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.whiskerRight_snd_assoc]
        rw [← Category.assoc, hcomm, Category.assoc, x.restrict_alg,
          CartesianMonoidalCategory.whiskerRight_snd_assoc] }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ RModMAInfAmbientSimplex.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    RModMAInfAmbientSimplex.ext (by
      change (stdSimplex.map (f ≫ g).unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫ x.hom =
        (stdSimplex.map g.unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫
          (stdSimplex.map f.unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- An inert morphism `α : [m] ⟶ [n]` in `Δ` preserving `0` (`α(i) = i` for all `i`), dual to the
condition `α(m) = n` in HA Definition 4.2.2.10(2). -/
def IsDeltaInertZero {m n : SimplexCategory} (α : m ⟶ n) : Prop :=
  ∀ i : Fin (m.len + 1), (α.toOrderHom i).1 = i.1

/-- Edge `([n], 0) ⟶ ([m], 0)` in `N(Δ)^op × Δ¹` associated to `α : [m] ⟶ [n]` in `Δ`. -/
noncomputable def deltaOpZeroEdge {m n : SimplexCategory} (α : m ⟶ n) :
    (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift
    (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (AsSmall.up.map (show op n ⟶ op m from α.op))))
    (SSet.const deltaOneVertex0)

/-- Vertical edge `([k], 0) ⟶ ([k], 1)` in `N(Δ)^op × Δ¹`. -/
noncomputable def deltaOpVertEdge (k : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const (deltaOpVertex k)) (𝟙 (Δ[1] : SSet.{u}))

/-- The ∞-category `RMod_A^{A_∞}(ℳ)` of right `A_∞`-module objects over `A` in `ℳ` (dual of HA
Definition 4.2.2.10). -/
noncomputable def rModMAInfSubcomplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) : (rModMAInfAmbient q_M A).Subcomplex where
  obj n := { x | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    let fv := lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ x.hom
    (∀ (m k : SimplexCategory) (α : m ⟶ k), IsDeltaInertZero α →
      IsInertEdge (q_M ≫ rmNerveProj) (deltaOpZeroEdge α ≫ fv)) ∧
    (∀ k : ℕ, IsInertEdge (q_M ≫ rmNerveProj) (deltaOpVertEdge k ≫ fv)) }
  map s x hx v := by
    let T := deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})
    have hlift : lift (stdSimplex.isTerminalObj₀.from T ≫ v) (𝟙 T) ≫
        (stdSimplex.map s.unop ▷ T) =
        lift (stdSimplex.isTerminalObj₀.from T ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 T) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hEq : lift (stdSimplex.isTerminalObj₀.from T ≫ v) (𝟙 T) ≫
        (stdSimplex.map s.unop ▷ T) ≫ x.hom =
        lift (stdSimplex.isTerminalObj₀.from T ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 T) ≫ x.hom := by
      rw [← Category.assoc, hlift]
    change (∀ m k α, IsDeltaInertZero α →
      IsInertEdge (q_M ≫ rmNerveProj) (deltaOpZeroEdge α ≫
        (lift (stdSimplex.isTerminalObj₀.from T ≫ v) (𝟙 T) ≫ (stdSimplex.map s.unop ▷ T) ≫ x.hom))) ∧
      (∀ k, IsInertEdge (q_M ≫ rmNerveProj) (deltaOpVertEdge k ≫
        (lift (stdSimplex.isTerminalObj₀.from T ≫ v) (𝟙 T) ≫ (stdSimplex.map s.unop ▷ T) ≫ x.hom)))
    rw [hEq]
    exact hx (v ≫ stdSimplex.map s.unop)

theorem isInertEdge_deltaOpZeroEdge_rGammaNerve {m k : SimplexCategory} (α : m ⟶ k)
    (hα : IsDeltaInertZero α) :
    IsInertEdge rmNerveProj.{u} (deltaOpZeroEdge.{u} α ≫ rGammaNerve.{u}) := by
  let φ : rcutObj.{u} k ⟶ rcutObj.{u} m :=
    rcutFunctor.map (AsSmall.up.map (show op k ⟶ op m from α.op))
  have hEdge : deltaOpZeroEdge.{u} α ≫ rGammaNerve.{u} =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ) := by
    have h0 : deltaOpZeroEdge.{u} α =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map α.op)) ≫
          lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [deltaOpZeroEdge]
      · simp only [deltaOpZeroEdge, Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact (SSet.comp_const _ _).symm
    rw [h0, Category.assoc, rGammaNerve_at_zero]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (by change φ = 𝟙 _ ≫ φ ≫ 𝟙 _; simp)
  have hinert : isInertFin (RMOperators.projection.map φ) := by
    intro j
    have hm : j.down.1 < m.len + 1 := j.down.2
    have hmn : m.len ≤ k.len := by
      have hlast := hα (Fin.last m.len)
      have := (α.toOrderHom (Fin.last m.len)).2
      simp only [Fin.val_last] at hlast
      omega
    have hjlt : j.down.1 < k.len + 1 := by omega
    have hgap_iff : ∀ i : ULift.{u} (Fin (k.len + 1)), rcutInGap α i.down.1 j.down ↔ i.down.1 = j.down.1 := by
      intro i
      unfold rcutInGap
      by_cases hjz : j.down.1 = 0
      · simp only [hjz, ↓reduceDIte]
        have h0 := hα 0
        simp only [Fin.val_zero] at h0
        rw [h0]
        exact Nat.le_zero
      · simp only [hjz, ↓reduceDIte]
        have hj1 : j.down.1 - 1 < m.len + 1 := by omega
        have h1 := hα ⟨j.down.1 - 1, hj1⟩
        have h2 := hα j.down
        dsimp only at h1
        rw [h1, h2]
        omega
    refine ⟨some ⟨⟨j.down.1, hjlt⟩⟩, ?_, fun x hx ↦ ?_⟩
    · exact (rcutMapFun_eq_some α ⟨⟨j.down.1, hjlt⟩⟩ j).2 ((hgap_iff ⟨⟨j.down.1, hjlt⟩⟩).2 rfl)
    · cases x with
      | none => cases hx
      | some i =>
        have h1 := (hgap_iff i).1 ((rcutMapFun_eq_some α i j).1 hx)
        exact congrArg some (ULift.ext (Fin.ext h1))
  rw [hEdge]
  have := RMOperators.isStronglyCocartesian_of_isInert φ hinert
  refine ⟨⟨_, _, RMOperators.projection.map φ, ?_, hinert⟩,
    isCocartesianEdge_nerveMap RMOperators.projection φ⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (by
    change RMOperators.projection.map φ = 𝟙 _ ≫ RMOperators.projection.map φ ≫ 𝟙 _; simp)

theorem isInertEdge_deltaOpVertEdge_rGammaNerve (k : ℕ) :
    IsInertEdge rmNerveProj.{u} (deltaOpVertEdge.{u} k ≫ rGammaNerve.{u}) := by
  let φ : rcutObj.{u} ⦋k⦌ ⟶ RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj k)) :=
    rGammaComponent ⦋k⦌
  have hEdge : deltaOpVertEdge.{u} k ≫ rGammaNerve.{u} =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    refine ComposableArrows.ext₁ rfl rfl ?_
    change rcutFunctor.map (𝟙 (AsSmall.up.obj (op ⦋k⦌))) ≫
        rGammaNat.app (AsSmall.up.obj (op ⦋k⦌)) =
      𝟙 (rcutObj ⦋k⦌) ≫ φ ≫ 𝟙 (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj k)))
    rw [rcutFunctor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have hinert : isInertFin (RMOperators.projection.map φ) := by
    intro j
    have hj : j.down.1 < k := j.down.2
    have hjlt : j.down.1 + 1 < k + 1 := by omega
    refine ⟨some ⟨⟨j.down.1 + 1, hjlt⟩⟩, ?_, fun x hx ↦ ?_⟩
    · change (rGammaComponentFun ⦋k⦌).toFun (some ⟨⟨j.down.1 + 1, hjlt⟩⟩) = some j
      simp only [rGammaComponentFun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rfl
    · cases x with
      | none => cases hx
      | some i =>
        change (rGammaComponentFun ⦋k⦌).toFun (some i) = some j at hx
        by_cases hiz : i.down.1 = 0
        · simp only [rGammaComponentFun, hiz, ↓reduceDIte] at hx; cases hx
        · simp only [rGammaComponentFun, hiz, ↓reduceDIte] at hx
          have hsub : i.down.1 - 1 = j.down.1 :=
            congrArg (fun z : ULift.{u} (Fin k) ↦ z.down.1) (Option.some.inj hx)
          have hi : i.down.1 = j.down.1 + 1 := by omega
          exact congrArg some (ULift.ext (Fin.ext hi))
  rw [hEdge]
  have := RMOperators.isStronglyCocartesian_of_isInert φ hinert
  refine ⟨⟨_, _, RMOperators.projection.map φ, ?_, hinert⟩,
    isCocartesianEdge_nerveMap RMOperators.projection φ⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (by
    change RMOperators.projection.map φ = 𝟙 _ ≫ RMOperators.projection.map φ ≫ 𝟙 _; simp)

/-- Canonical comparison map `RMod_A(ℳ) ⟶ RMod_A^{A_∞}(ℳ)` given by precomposition with
`γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)` (dual of HA Proposition 4.2.2.12). -/
noncomputable def rModMToAInf {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) :
    (rModMSubcomplex q_M A : SSet.{u}) ⟶ (rModMAInfSubcomplex q_M A : SSet.{u}) where
  app n := ↾fun x ↦
    ⟨{ hom := (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ rGammaNerve) ≫ x.1.hom
       over_rgamma := by
         rw [Category.assoc, x.1.over_rm, CartesianMonoidalCategory.tensorHom_snd]
       restrict_alg := by
         have hcomp : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
               lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex1)) ≫
             (𝟙 _ ⊗ₘ rGammaNerve) =
             (𝟙 _ ⊗ₘ cutNerve) ≫ (𝟙 _ ⊗ₘ inclAssocRM) := by
           rw [MonoidalCategory.tensorHom_comp_tensorHom,
             MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, rGammaNerve_at_one]
         rw [← Category.assoc, hcomp, Category.assoc, x.1.restrict_alg,
           CartesianMonoidalCategory.tensorHom_snd_assoc] },
     fun v ↦ by
       have hcomm : lift (stdSimplex.isTerminalObj₀.from (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) ≫ v)
             (𝟙 (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫
           (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ rGammaNerve) =
           rGammaNerve ≫ lift (stdSimplex.isTerminalObj₀.from rmNerve.{u} ≫ v) (𝟙 rmNerve.{u}) := by
         apply CartesianMonoidalCategory.hom_ext
         · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
             CartesianMonoidalCategory.lift_fst]
           rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
             (rGammaNerve ≫ stdSimplex.isTerminalObj₀.from rmNerve.{u})
             (stdSimplex.isTerminalObj₀.from _)]
         · simp
       have hfv : lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
           (𝟙 _ ⊗ₘ rGammaNerve) ≫ x.1.hom =
           rGammaNerve ≫ lift (stdSimplex.isTerminalObj₀.from rmNerve.{u} ≫ v) (𝟙 rmNerve.{u}) ≫
             x.1.hom := by
         rw [← Category.assoc, hcomm, Category.assoc]
       refine ⟨fun m k α hα ↦ ?_, fun k ↦ ?_⟩
       · rw [hfv, ← Category.assoc]
         exact (x.2 v).2 _ (isInertEdge_deltaOpZeroEdge_rGammaNerve α hα)
       · rw [hfv, ← Category.assoc]
         exact (x.2 v).2 _ (isInertEdge_deltaOpVertEdge_rGammaNerve k)⟩
  naturality _ _ s := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    RModMAInfAmbientSimplex.ext (by
      change (𝟙 _ ⊗ₘ rGammaNerve) ≫ (stdSimplex.map s.unop ▷ rmNerve.{u}) ≫ x.1.hom =
        (stdSimplex.map s.unop ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫
          (𝟙 _ ⊗ₘ rGammaNerve) ≫ x.1.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1)

/-! ### Simplex join `⋆`, diagram shape `SpanShape`, and base diagram `σ` (HA Construction 4.8.4.4) -/

/-- Ordinal join `[m] ⋆ [n] = [m + n + 1]` in `Δ`. -/
abbrev simplexJoinObj (m n : SimplexCategory) : SimplexCategory :=
  ⦋m.len + n.len + 1⦌

/-- Functorial action `f ⋆ g : [m'] ⋆ [n'] ⟶ [m] ⋆ [n]` in `Δ`. -/
def simplexJoinMap {m' m n' n : SimplexCategory} (f : m' ⟶ m) (g : n' ⟶ n) :
    simplexJoinObj m' n' ⟶ simplexJoinObj m n :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦
        if h : i.1 ≤ m'.len then
          ⟨(f.toOrderHom ⟨i.1, by omega⟩).1, by
            have := (f.toOrderHom ⟨i.1, by omega⟩).2
            dsimp [simplexJoinObj]; omega⟩
        else
          ⟨m.len + 1 + (g.toOrderHom ⟨i.1 - (m'.len + 1), by
              have := i.2; dsimp [simplexJoinObj] at this; omega⟩).1,
           by
            have := (g.toOrderHom ⟨i.1 - (m'.len + 1), by
              have := i.2; dsimp [simplexJoinObj] at this; omega⟩).2
            dsimp [simplexJoinObj]; omega⟩
      monotone' := fun a b hab ↦ by
        dsimp only
        split_ifs with ha hb hb
        · exact f.toOrderHom.monotone (show (⟨a.1, _⟩ : Fin (m'.len + 1)) ≤ ⟨b.1, _⟩ from hab)
        · have := (f.toOrderHom ⟨a.1, by omega⟩).2
          change (f.toOrderHom ⟨a.1, by omega⟩).1 ≤ m.len + 1 + _
          omega
        · exact (ha (le_trans hab hb)).elim
        · have hsub : (⟨a.1 - (m'.len + 1), by have := a.2; dsimp [simplexJoinObj] at this; omega⟩ :
              Fin (n'.len + 1)) ≤
              ⟨b.1 - (m'.len + 1), by have := b.2; dsimp [simplexJoinObj] at this; omega⟩ := by
            change a.1 - (m'.len + 1) ≤ b.1 - (m'.len + 1)
            have : a.1 ≤ b.1 := hab
            omega
          have hg := g.toOrderHom.monotone hsub
          change m.len + 1 + _ ≤ m.len + 1 + _
          exact Nat.add_le_add_left hg _ }

theorem simplexJoinMap_apply {m' m n' n : SimplexCategory} (f : m' ⟶ m) (g : n' ⟶ n)
    (i : Fin ((simplexJoinObj m' n').len + 1)) :
    ((simplexJoinMap f g).toOrderHom i).1 =
      if h : i.1 ≤ m'.len then (f.toOrderHom ⟨i.1, by omega⟩).1
      else m.len + 1 + (g.toOrderHom ⟨i.1 - (m'.len + 1), by
        have := i.2; dsimp [simplexJoinObj] at this; omega⟩).1 := by
  change (if h : i.1 ≤ m'.len then
      (⟨(f.toOrderHom ⟨i.1, by omega⟩).1, _⟩ : Fin ((simplexJoinObj m n).len + 1))
    else
      ⟨m.len + 1 + (g.toOrderHom ⟨i.1 - (m'.len + 1), _⟩).1, _⟩).1 = _
  split_ifs <;> rfl

/-- Left inclusion `i_- : [m] ↪ [m] ⋆ [n]`. -/
def simplexJoinLeft (m n : SimplexCategory) : m ⟶ simplexJoinObj m n :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ ⟨i.1, by have := i.2; dsimp [simplexJoinObj]; omega⟩
      monotone' := fun _ _ hab ↦ hab }

theorem simplexJoinLeft_apply (m n : SimplexCategory) (i : Fin (m.len + 1)) :
    ((simplexJoinLeft m n).toOrderHom i).1 = i.1 :=
  rfl

/-- Right inclusion `i_+ : [n] ↪ [m] ⋆ [n]`. -/
def simplexJoinRight (m n : SimplexCategory) : n ⟶ simplexJoinObj m n :=
  SimplexCategory.Hom.mk
    { toFun := fun j ↦ ⟨m.len + 1 + j.1, by have := j.2; dsimp [simplexJoinObj]; omega⟩
      monotone' := fun _ _ hab ↦ Nat.add_le_add_left hab _ }

theorem simplexJoinRight_apply (m n : SimplexCategory) (j : Fin (n.len + 1)) :
    ((simplexJoinRight m n).toOrderHom j).1 = m.len + 1 + j.1 :=
  rfl

/-- Contravariant join functor `⋆ : Δ^op × Δ^op ⥤ Δ^op`. -/
def deltaJoin : DeltaOp.{u} × DeltaOp.{u} ⥤ DeltaOp.{u} where
  obj p := AsSmall.up.obj (op (simplexJoinObj (deltaObj p.1) (deltaObj p.2)))
  map φ := AsSmall.up.map (simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op
  map_id p := by
    rw [← AsSmall.up.map_id]
    congr 1
    change (simplexJoinMap (𝟙 (deltaObj p.1)) (𝟙 (deltaObj p.2))).op = (𝟙 _).op
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    change ((simplexJoinMap (𝟙 (deltaObj p.1)) (𝟙 (deltaObj p.2))).toOrderHom i).1 = i.1
    rw [simplexJoinMap_apply]
    split_ifs with h
    · rfl
    · change (deltaObj p.1).len + 1 + (i.1 - ((deltaObj p.1).len + 1)) = i.1; omega
  map_comp {p q r} φ ψ := by
    rw [← AsSmall.up.map_comp]
    congr 1
    change (simplexJoinMap (deltaHom ψ.1 ≫ deltaHom φ.1) (deltaHom ψ.2 ≫ deltaHom φ.2)).op =
      (simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2) ≫
        simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    change ((simplexJoinMap (deltaHom ψ.1 ≫ deltaHom φ.1)
        (deltaHom ψ.2 ≫ deltaHom φ.2)).toOrderHom i).1 =
      ((simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).toOrderHom
        ((simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2)).toOrderHom i)).1
    rw [simplexJoinMap_apply, simplexJoinMap_apply]
    by_cases h : i.1 ≤ (deltaObj r.1).len
    · have hpsi : ((simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2)).toOrderHom i).1 =
          ((deltaHom ψ.1).toOrderHom ⟨i.1, by omega⟩).1 := by
        rw [simplexJoinMap_apply]; simp only [h, ↓reduceDIte]
      have hf : ((simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2)).toOrderHom i).1 ≤
          (deltaObj q.1).len := by
        rw [hpsi]; exact Nat.lt_succ_iff.mp ((deltaHom ψ.1).toOrderHom ⟨i.1, by omega⟩).2
      simp only [h, hf, ↓reduceDIte]
      change ((deltaHom φ.1).toOrderHom ((deltaHom ψ.1).toOrderHom ⟨i.1, by omega⟩)).1 =
        ((deltaHom φ.1).toOrderHom ⟨_, _⟩).1
      congr 2; exact Fin.ext hpsi.symm
    · have hi : i.1 - ((deltaObj r.1).len + 1) < (deltaObj r.2).len + 1 := by
        have := i.2; dsimp [simplexJoinObj] at this; omega
      have hpsi : ((simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2)).toOrderHom i).1 =
          (deltaObj q.1).len + 1 +
            ((deltaHom ψ.2).toOrderHom ⟨i.1 - ((deltaObj r.1).len + 1), hi⟩).1 := by
        rw [simplexJoinMap_apply]; simp only [h, ↓reduceDIte]
      have hg : ¬ (((simplexJoinMap (deltaHom ψ.1) (deltaHom ψ.2)).toOrderHom i).1 ≤
          (deltaObj q.1).len) := by rw [hpsi]; omega
      simp only [h, hg, ↓reduceDIte]
      change (deltaObj p.1).len + 1 +
          ((deltaHom φ.2).toOrderHom ((deltaHom ψ.2).toOrderHom ⟨_, hi⟩)).1 =
        (deltaObj p.1).len + 1 + ((deltaHom φ.2).toOrderHom ⟨_, _⟩).1
      congr 3; exact Fin.ext (by dsimp only; omega)

/-- Natural transformation `([m] ⋆ [n]) ⟶ [m]` in `Δ^op` induced by `i_- : [m] ↪ [m] ⋆ [n]`. -/
def deltaJoinToLeft : deltaJoin.{u} ⟶ CategoryTheory.Prod.fst DeltaOp.{u} DeltaOp.{u} where
  app p := AsSmall.up.map (simplexJoinLeft (deltaObj p.1) (deltaObj p.2)).op
  naturality p q φ := by
    change AsSmall.up.map (simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op ≫
        AsSmall.up.map (simplexJoinLeft (deltaObj q.1) (deltaObj q.2)).op =
      AsSmall.up.map (simplexJoinLeft (deltaObj p.1) (deltaObj p.2)).op ≫
        AsSmall.up.map (deltaHom φ.1).op
    rw [← AsSmall.up.map_comp, ← AsSmall.up.map_comp]
    congr 1
    change (simplexJoinLeft (deltaObj q.1) (deltaObj q.2) ≫
        simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op =
      (deltaHom φ.1 ≫ simplexJoinLeft (deltaObj p.1) (deltaObj p.2)).op
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    change ((simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).toOrderHom
        ((simplexJoinLeft (deltaObj q.1) (deltaObj q.2)).toOrderHom i)).1 =
      ((simplexJoinLeft (deltaObj p.1) (deltaObj p.2)).toOrderHom
        ((deltaHom φ.1).toOrderHom i)).1
    have hli : ((simplexJoinLeft (deltaObj q.1) (deltaObj q.2)).toOrderHom i).1 = i.1 :=
      simplexJoinLeft_apply _ _ i
    rw [simplexJoinMap_apply]
    have hi : ((simplexJoinLeft (deltaObj q.1) (deltaObj q.2)).toOrderHom i).1 ≤
        (deltaObj q.1).len := by
      rw [hli]; exact Nat.lt_succ_iff.mp i.2
    simp only [hi, ↓reduceDIte]
    conv_rhs => rw [simplexJoinLeft_apply]
    exact congrArg (fun x ↦ ((deltaHom φ.1).toOrderHom x).1) (Fin.ext hli)

/-- Natural transformation `([m] ⋆ [n]) ⟶ [n]` in `Δ^op` induced by `i_+ : [n] ↪ [m] ⋆ [n]`. -/
def deltaJoinToRight : deltaJoin.{u} ⟶ CategoryTheory.Prod.snd DeltaOp.{u} DeltaOp.{u} where
  app p := AsSmall.up.map (simplexJoinRight (deltaObj p.1) (deltaObj p.2)).op
  naturality p q φ := by
    change AsSmall.up.map (simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op ≫
        AsSmall.up.map (simplexJoinRight (deltaObj q.1) (deltaObj q.2)).op =
      AsSmall.up.map (simplexJoinRight (deltaObj p.1) (deltaObj p.2)).op ≫
        AsSmall.up.map (deltaHom φ.2).op
    rw [← AsSmall.up.map_comp, ← AsSmall.up.map_comp]
    congr 1
    change (simplexJoinRight (deltaObj q.1) (deltaObj q.2) ≫
        simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).op =
      (deltaHom φ.2 ≫ simplexJoinRight (deltaObj p.1) (deltaObj p.2)).op
    congr 1
    apply SimplexCategory.Hom.ext
    ext j
    change ((simplexJoinMap (deltaHom φ.1) (deltaHom φ.2)).toOrderHom
        ((simplexJoinRight (deltaObj q.1) (deltaObj q.2)).toOrderHom j)).1 =
      ((simplexJoinRight (deltaObj p.1) (deltaObj p.2)).toOrderHom
        ((deltaHom φ.2).toOrderHom j)).1
    have hrj : ((simplexJoinRight (deltaObj q.1) (deltaObj q.2)).toOrderHom j).1 =
        (deltaObj q.1).len + 1 + j.1 :=
      simplexJoinRight_apply _ _ j
    rw [simplexJoinMap_apply]
    have hj : ¬ (((simplexJoinRight (deltaObj q.1) (deltaObj q.2)).toOrderHom j).1 ≤
        (deltaObj q.1).len) := by
      rw [hrj]; omega
    simp only [hj, ↓reduceDIte]
    conv_rhs => rw [simplexJoinRight_apply]
    congr 3; exact Fin.ext (by dsimp only; omega)

/-- Three-object span shape `left ← mid → right` indexing the horizontal direction of `σ` in HA
Construction 4.8.4.4. -/
inductive SpanShape : Type u where
  | mid
  | left
  | right

instance : DecidableEq SpanShape.{u} := fun a b ↦
  match a, b with
  | .mid, .mid => isTrue rfl
  | .left, .left => isTrue rfl
  | .right, .right => isTrue rfl
  | .mid, .left => isFalse (by rintro ⟨⟩)
  | .mid, .right => isFalse (by rintro ⟨⟩)
  | .left, .mid => isFalse (by rintro ⟨⟩)
  | .left, .right => isFalse (by rintro ⟨⟩)
  | .right, .mid => isFalse (by rintro ⟨⟩)
  | .right, .left => isFalse (by rintro ⟨⟩)

namespace SpanShape

def le (a b : SpanShape.{u}) : Prop :=
  match a, b with
  | .mid, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

instance instPartialOrder : PartialOrder SpanShape.{u} where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;>
      (try rfl) <;> (try exact False.elim h1) <;> exact False.elim h2

/-- Map `SpanShape ⥤ DeltaOp` for a fixed pair `([m], [n])` sending `mid ↦ [m] ⋆ [n]`,
`left ↦ [m]`, `right ↦ [n]`. -/
def toDeltaOp : (DeltaOp.{u} × DeltaOp.{u}) × SpanShape.{u} ⥤ DeltaOp.{u} where
  obj p :=
    match p.2 with
    | .mid => deltaJoin.obj p.1
    | .left => p.1.1
    | .right => p.1.2
  map {p q} φ :=
    match p, q, φ with
    | ⟨_, .mid⟩, ⟨_, .mid⟩, φ => deltaJoin.map φ.1
    | ⟨_, .left⟩, ⟨_, .left⟩, φ => φ.1.1
    | ⟨_, .right⟩, ⟨_, .right⟩, φ => φ.1.2
    | ⟨_, .mid⟩, ⟨y, .left⟩, φ => deltaJoin.map φ.1 ≫ deltaJoinToLeft.app y
    | ⟨_, .mid⟩, ⟨y, .right⟩, φ => deltaJoin.map φ.1 ≫ deltaJoinToRight.app y
    | ⟨_, .left⟩, ⟨_, .mid⟩, φ => False.elim φ.2.le
    | ⟨_, .left⟩, ⟨_, .right⟩, φ => False.elim φ.2.le
    | ⟨_, .right⟩, ⟨_, .mid⟩, φ => False.elim φ.2.le
    | ⟨_, .right⟩, ⟨_, .left⟩, φ => False.elim φ.2.le
  map_id p := by
    rcases p with ⟨x, s⟩
    cases s
    · exact deltaJoin.map_id x
    · rfl
    · rfl
  map_comp {p q r} φ ψ := by
    rcases p with ⟨x, sp⟩
    rcases q with ⟨y, sq⟩
    rcases r with ⟨z, sr⟩
    cases sp <;> cases sq <;> cases sr <;> try exact False.elim φ.2.le
    all_goals try exact False.elim ψ.2.le
    · exact deltaJoin.map_comp φ.1 ψ.1
    · change deltaJoin.map (φ.1 ≫ ψ.1) ≫ deltaJoinToLeft.app z =
        deltaJoin.map φ.1 ≫ deltaJoin.map ψ.1 ≫ deltaJoinToLeft.app z
      rw [deltaJoin.map_comp, Category.assoc]
    · change deltaJoin.map (φ.1 ≫ ψ.1) ≫ deltaJoinToRight.app z =
        deltaJoin.map φ.1 ≫ deltaJoin.map ψ.1 ≫ deltaJoinToRight.app z
      rw [deltaJoin.map_comp, Category.assoc]
    · change deltaJoin.map (φ.1 ≫ ψ.1) ≫ deltaJoinToLeft.app z =
        (deltaJoin.map φ.1 ≫ deltaJoinToLeft.app y) ≫ ψ.1.1
      rw [deltaJoin.map_comp, Category.assoc, deltaJoinToLeft.naturality ψ.1, Category.assoc]; rfl
    · change deltaJoin.map (φ.1 ≫ ψ.1) ≫ deltaJoinToRight.app z =
        (deltaJoin.map φ.1 ≫ deltaJoinToRight.app y) ≫ ψ.1.2
      rw [deltaJoin.map_comp, Category.assoc, deltaJoinToRight.naturality ψ.1, Category.assoc]; rfl
    · rfl
    · rfl

end SpanShape

/-- Base diagram functor `σ : (Δ^op × Δ^op) × (SpanShape × Fin 2) ⥤ RM^⊗` of HA Construction
4.8.4.4. -/
noncomputable def sigmaFunctor :
    (DeltaOp.{u} × DeltaOp.{u}) × (SpanShape.{u} × Fin 2) ⥤ RMOperators.{u} :=
  Functor.prod'
    (Functor.prod' (CategoryTheory.Prod.fst _ _)
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙
      SpanShape.toDeltaOp.{u})
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
  rGammaFunctor.{u}

/-- Simplicial base diagram `σ : (N(Δ)^op × N(Δ)^op) × (N(SpanShape) × Δ¹) ⟶ N(RM^⊗)` of HA
Construction 4.8.4.4. -/
noncomputable def sigmaNerve :
    (deltaOpNerve.{u} ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      rmNerve.{u} where
  app n := ↾fun p ↦
    let e : Fin (n.unop.len + 1) ⥤ Fin 2 := (SSet.stdSimplex.objEquiv p.2.2).toOrderHom.monotone.functor
    (Functor.prod' (Functor.prod' p.1.1 p.1.2) (Functor.prod' p.2.1 e) ⋙ sigmaFunctor.{u} :
      ComposableArrows RMOperators.{u} n.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

/-! ### Natural isomorphism between the `Pr_assoc` bottom span and the `Cut` bottom span -/

/-- Isomorphism in `AssocOperators` induced by a bijection `ULift (Fin m) ≃ ULift (Fin n)`. -/
def assocIsoOfEquiv {m n : ℕ} (e : ULift.{u} (Fin m) ≃ ULift.{u} (Fin n)) :
    AssocOperators.of (FinitePointed.obj m) ≅ AssocOperators.of (FinitePointed.obj n) where
  hom :=
    ⟨(⟨Option.map e, rfl⟩, fun a b ↦ a = b),
     ⟨fun a _ h ↦ ⟨e a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h1 h2 ↦ h1.trans h2,
      fun _ _ h _ ↦ h, fun _ _ _ ha hb ↦ .inl (e.injective (Option.some.inj (ha.trans hb.symm)))⟩⟩
  inv :=
    ⟨(⟨Option.map e.symm, rfl⟩, fun a b ↦ a = b),
     ⟨fun a _ h ↦ ⟨e.symm a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h1 h2 ↦ h1.trans h2,
      fun _ _ h _ ↦ h,
      fun _ _ _ ha hb ↦ .inl (e.symm.injective (Option.some.inj (ha.trans hb.symm)))⟩⟩
  hom_inv_id := AssocOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some a =>
        change Option.map e.symm (Option.map e (some a)) = some a
        simp))
    fun a b ↦ by
      constructor
      · rintro ⟨i, j, hi, hj, rfl, h⟩; exact h rfl
      · rintro rfl; exact ⟨e a, e a, rfl, rfl, rfl, fun _ ↦ rfl⟩
  inv_hom_id := AssocOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some a =>
        change Option.map e (Option.map e.symm (some a)) = some a
        simp))
    fun a b ↦ by
      constructor
      · rintro ⟨i, j, hi, hj, rfl, h⟩; exact h rfl
      · rintro rfl; exact ⟨e.symm a, e.symm a, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Canonical bijection `PrElem (LCut([m]), RCut([n])) ≃ ULift (Fin (m + n + 1))`. -/
def midPrEquiv (m n : SimplexCategory) :
    PrElem (lcutObj.{u} m) (rcutObj.{u} n) ≃ ULift.{u} (Fin (m.len + n.len + 1)) where
  toFun p := ⟨⟨p.1.1.down.1 + p.1.2.down.1, by
    have h1 : p.1.1.down.1 < m.len + 1 := p.1.1.down.2
    have h2 : p.1.2.down.1 < n.len + 1 := p.1.2.down.2
    rcases p.2 with hm | hn
    · by_cases h1eq : p.1.1.down.1 = m.len
      · omega
      · simp [lcutObj, h1eq] at hm
    · by_cases h2eq : p.1.2.down.1 = 0
      · omega
      · simp [rcutObj, h2eq] at hn⟩⟩
  invFun k :=
    if h : k.down.1 < m.len then
      have hk1 : k.down.1 < m.len + 1 := by omega
      ⟨(⟨⟨k.down.1, hk1⟩⟩, ⟨⟨0, Nat.zero_lt_succ _⟩⟩), Or.inr rfl⟩
    else
      have hk2 : k.down.1 - m.len < n.len + 1 := by have := k.down.2; omega
      ⟨(⟨⟨m.len, Nat.lt_succ_self _⟩⟩, ⟨⟨k.down.1 - m.len, hk2⟩⟩),
       Or.inl (by simp)⟩
  left_inv p := by
    apply Subtype.ext
    have h1 : p.1.1.down.1 < m.len + 1 := p.1.1.down.2
    have h2 : p.1.2.down.1 < n.len + 1 := p.1.2.down.2
    rcases p.2 with hm | hn
    · have h1eq : p.1.1.down.1 = m.len := by
        by_contra hne; simp [lcutObj, hne] at hm
      have hnot : ¬ (p.1.1.down.1 + p.1.2.down.1 < m.len) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Prod.ext (ULift.ext (Fin.ext h1eq.symm)) (ULift.ext (Fin.ext (by dsimp only; omega)))
    · have h2eq : p.1.2.down.1 = 0 := by
        by_contra hne; simp [rcutObj, hne] at hn
      by_cases hlt : p.1.1.down.1 + p.1.2.down.1 < m.len
      · simp only [hlt, ↓reduceDIte]
        exact Prod.ext (ULift.ext (Fin.ext (by dsimp only; omega))) (ULift.ext (Fin.ext h2eq.symm))
      · simp only [hlt, ↓reduceDIte]
        exact Prod.ext (ULift.ext (Fin.ext (by dsimp only; omega)))
          (ULift.ext (Fin.ext (by dsimp only; omega)))
  right_inv k := by
    by_cases h : k.down.1 < m.len
    · simp only [h, ↓reduceDIte]; exact ULift.ext (Fin.ext (by dsimp only; omega))
    · simp only [h, ↓reduceDIte]; exact ULift.ext (Fin.ext (by dsimp only; omega))

/-- Canonical bijection `PrElem (ofAssoc (Cut([m])), RCut([n])) ≃ ULift (Fin m)`. -/
def leftPrEquiv (m n : SimplexCategory) :
    PrElem (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj m.len)))
      (rcutObj.{u} n) ≃ ULift.{u} (Fin m.len) where
  toFun p := p.1.1
  invFun i := ⟨(i, ⟨⟨0, Nat.zero_lt_succ _⟩⟩), Or.inr rfl⟩
  left_inv p := by
    apply Subtype.ext
    have h2 : p.1.2.down.1 = 0 := by
      rcases p.2 with hm | hn
      · cases hm
      · by_contra hne; simp [rcutObj, hne] at hn
    exact Prod.ext rfl (ULift.ext (Fin.ext h2.symm))
  right_inv _ := rfl

/-- Canonical bijection `PrElem (LCut([m]), ofAssoc (Cut([n]))) ≃ ULift (Fin n)`. -/
def rightPrEquiv (m n : SimplexCategory) :
    PrElem (lcutObj.{u} m)
      (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n.len))) ≃
      ULift.{u} (Fin n.len) where
  toFun p := p.1.2
  invFun j := ⟨(⟨⟨m.len, Nat.lt_succ_self _⟩⟩, j), Or.inl (by simp)⟩
  left_inv p := by
    apply Subtype.ext
    have h1 : p.1.1.down.1 = m.len := by
      rcases p.2 with hm | hn
      · by_contra hne; simp [lcutObj, hne] at hm
      · cases hn
    exact Prod.ext (ULift.ext (Fin.ext h1.symm)) rfl
  right_inv _ := rfl

/-- Canonical isomorphism `Pr_assoc(LCut([m]), RCut([n])) ≅ Cut([m] ⋆ [n])`. -/
noncomputable def prToCutMidIso (m n : DeltaOp.{u}) :
    prAssoc.obj (lcutFunctor.obj m, rcutFunctor.obj n) ≅
      cutFunctor.obj (deltaJoin.obj (m, n)) :=
  assocIsoOfEquiv ((prEquiv _ _).symm.trans (midPrEquiv (deltaObj m) (deltaObj n)))

/-- Canonical isomorphism `Pr_assoc(ofAssoc(Cut([m])), RCut([n])) ≅ Cut([m])`. -/
noncomputable def prToCutLeftIso (m n : DeltaOp.{u}) :
    prAssoc.obj (LMOperators.ofAssoc.obj (cutFunctor.obj m), rcutFunctor.obj n) ≅
      cutFunctor.obj m :=
  assocIsoOfEquiv ((prEquiv _ _).symm.trans (leftPrEquiv (deltaObj m) (deltaObj n)))

/-- Canonical isomorphism `Pr_assoc(LCut([m]), ofAssoc(Cut([n]))) ≅ Cut([n])`. -/
noncomputable def prToCutRightIso (m n : DeltaOp.{u}) :
    prAssoc.obj (lcutFunctor.obj m, RMOperators.ofAssoc.obj (cutFunctor.obj n)) ≅
      cutFunctor.obj n :=
  assocIsoOfEquiv ((prEquiv _ _).symm.trans (rightPrEquiv (deltaObj m) (deltaObj n)))

/-- Naturality of `prToCutMidIso` in `(m, n) ∈ Δ^op × Δ^op`. -/
theorem prToCutMidIso_naturality {p q : DeltaOp.{u} × DeltaOp.{u}} (φ : p ⟶ q) :
    prAssoc.map (lcutFunctor.map φ.1, rcutFunctor.map φ.2) ≫ (prToCutMidIso q.1 q.2).hom =
      (prToCutMidIso p.1 p.2).hom ≫ cutFunctor.map (deltaJoin.map φ) := by
  let f : deltaObj q.1 ⟶ deltaObj p.1 := deltaHom φ.1
  let g : deltaObj q.2 ⟶ deltaObj p.2 := deltaHom φ.2
  let h : simplexJoinObj (deltaObj q.1) (deltaObj q.2) ⟶
      simplexJoinObj (deltaObj p.1) (deltaObj p.2) := simplexJoinMap f g
  have hgap : ∀ (a : PrElem (lcutObj.{u} (deltaObj p.1)) (rcutObj.{u} (deltaObj p.2)))
      (b : PrElem (lcutObj.{u} (deltaObj q.1)) (rcutObj.{u} (deltaObj q.2))),
      ((lcutMapFun f).toFun (some a.1.1) = some b.1.1 ∧
        (rcutMapFun g).toFun (some a.1.2) = some b.1.2) ↔
      (cutMapFun h).toFun (some (midPrEquiv _ _ a)) = some (midPrEquiv _ _ b) := by
    intro a b
    rw [lcutMapFun_eq_some, rcutMapFun_eq_some, cutMapFun_eq_some]
    unfold lcutInGap rcutInGap cutInGap midPrEquiv
    dsimp only [Equiv.coe_fn_mk]
    have ha1 : a.1.1.down.1 < (deltaObj p.1).len + 1 := a.1.1.down.2
    have ha2 : a.1.2.down.1 < (deltaObj p.2).len + 1 := a.1.2.down.2
    have hb1 : b.1.1.down.1 < (deltaObj q.1).len + 1 := b.1.1.down.2
    have hb2 : b.1.2.down.1 < (deltaObj q.2).len + 1 := b.1.2.down.2
    have ha_cond : a.1.1.down.1 = (deltaObj p.1).len ∨ a.1.2.down.1 = 0 := by
      rcases a.2 with h1 | h2
      · left; by_contra hne; simp [lcutObj, hne] at h1
      · right; by_contra hne; simp [rcutObj, hne] at h2
    have hb_cond : b.1.1.down.1 = (deltaObj q.1).len ∨ b.1.2.down.1 = 0 := by
      rcases b.2 with h1 | h2
      · left; by_contra hne; simp [lcutObj, hne] at h1
      · right; by_contra hne; simp [rcutObj, hne] at h2
    have hlo : (h.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1, by dsimp [simplexJoinObj]; omega⟩).1 =
        if h1 : b.1.1.down.1 + b.1.2.down.1 ≤ (deltaObj q.1).len then
          (f.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1, by omega⟩).1
        else
          (deltaObj p.1).len + 1 +
            (g.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1 - ((deltaObj q.1).len + 1), by
              rcases hb_cond with h2 | h2 <;> omega⟩).1 :=
      simplexJoinMap_apply f g _
    have hhi : (h.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1 + 1, by dsimp [simplexJoinObj]; omega⟩).1 =
        if h1 : b.1.1.down.1 + b.1.2.down.1 + 1 ≤ (deltaObj q.1).len then
          (f.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1 + 1, by omega⟩).1
        else
          (deltaObj p.1).len + 1 +
            (g.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1 + 1 - ((deltaObj q.1).len + 1), by
              rcases hb_cond with h2 | h2 <;> omega⟩).1 :=
      simplexJoinMap_apply f g _
    change (_ ∧ _) ↔
      (h.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1, _⟩).1 ≤ a.1.1.down.1 + a.1.2.down.1 ∧
      a.1.1.down.1 + a.1.2.down.1 < (h.toOrderHom ⟨b.1.1.down.1 + b.1.2.down.1 + 1, _⟩).1
    rw [hlo, hhi]
    rcases hb_cond with hb1eq | hb2eq
    · by_cases hb2z : b.1.2.down.1 = 0
      · have hle1 : b.1.1.down.1 + b.1.2.down.1 ≤ (deltaObj q.1).len := by omega
        have hle2 : ¬ (b.1.1.down.1 + b.1.2.down.1 + 1 ≤ (deltaObj q.1).len) := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        simp only [hb1eq, hb2z, lt_irrefl, ↓reduceDIte, Nat.add_zero]
        have hf_eq : (f.toOrderHom (Fin.last (deltaObj q.1).len)).1 =
            (f.toOrderHom ⟨(deltaObj q.1).len, by omega⟩).1 := rfl
        have hg_eq : (g.toOrderHom 0).1 =
            (g.toOrderHom ⟨(deltaObj q.1).len + 1 - ((deltaObj q.1).len + 1), by omega⟩).1 :=
          congrArg (fun x ↦ (g.toOrderHom x).1) (Fin.ext (by simp only [Fin.val_zero]; omega))
        have hfb : (f.toOrderHom (Fin.last (deltaObj q.1).len)).1 < (deltaObj p.1).len + 1 :=
          (f.toOrderHom _).2
        rw [← hf_eq, ← hg_eq]
        rcases ha_cond with ha1eq | ha2eq <;> omega
      · have hle1 : ¬ (b.1.1.down.1 + b.1.2.down.1 ≤ (deltaObj q.1).len) := by omega
        have hle2 : ¬ (b.1.1.down.1 + b.1.2.down.1 + 1 ≤ (deltaObj q.1).len) := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        simp only [hb1eq, hb2z, lt_irrefl, ↓reduceDIte]
        have hg1 : (g.toOrderHom ⟨b.1.2.down.1 - 1, by omega⟩).1 =
            (g.toOrderHom ⟨(deltaObj q.1).len + b.1.2.down.1 - ((deltaObj q.1).len + 1), by omega⟩).1 :=
          congrArg (fun x ↦ (g.toOrderHom x).1) (Fin.ext (by dsimp only; omega))
        have hg2 : (g.toOrderHom b.1.2.down).1 =
            (g.toOrderHom ⟨(deltaObj q.1).len + b.1.2.down.1 + 1 - ((deltaObj q.1).len + 1), by omega⟩).1 :=
          congrArg (fun x ↦ (g.toOrderHom x).1) (Fin.ext (by dsimp only; omega))
        have hfb : (f.toOrderHom (Fin.last (deltaObj q.1).len)).1 ≤ (deltaObj p.1).len :=
          Nat.lt_succ_iff.mp (f.toOrderHom _).2
        rw [← hg1, ← hg2]
        rcases ha_cond with ha1eq | ha2eq <;> omega
    · by_cases hb1eq : b.1.1.down.1 = (deltaObj q.1).len
      · have hle1 : b.1.1.down.1 + b.1.2.down.1 ≤ (deltaObj q.1).len := by omega
        have hle2 : ¬ (b.1.1.down.1 + b.1.2.down.1 + 1 ≤ (deltaObj q.1).len) := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        simp only [hb1eq, hb2eq, lt_irrefl, ↓reduceDIte, Nat.add_zero]
        have hf_eq : (f.toOrderHom (Fin.last (deltaObj q.1).len)).1 =
            (f.toOrderHom ⟨(deltaObj q.1).len, by omega⟩).1 := rfl
        have hg_eq : (g.toOrderHom 0).1 =
            (g.toOrderHom ⟨(deltaObj q.1).len + 1 - ((deltaObj q.1).len + 1), by omega⟩).1 :=
          congrArg (fun x ↦ (g.toOrderHom x).1) (Fin.ext (by simp only [Fin.val_zero]; omega))
        have hfb : (f.toOrderHom (Fin.last (deltaObj q.1).len)).1 < (deltaObj p.1).len + 1 :=
          (f.toOrderHom _).2
        rw [← hf_eq, ← hg_eq]
        rcases ha_cond with ha1eq | ha2eq <;> omega
      · have hblt : b.1.1.down.1 < (deltaObj q.1).len := by omega
        have hle1 : b.1.1.down.1 + b.1.2.down.1 ≤ (deltaObj q.1).len := by omega
        have hle2 : b.1.1.down.1 + b.1.2.down.1 + 1 ≤ (deltaObj q.1).len := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        simp only [hblt, hb2eq, ↓reduceDIte, Nat.add_zero]
        have hf1 : (f.toOrderHom (⟨b.1.1.down.1, hblt⟩ : Fin (deltaObj q.1).len).castSucc).1 =
            (f.toOrderHom ⟨b.1.1.down.1, by omega⟩).1 := rfl
        have hf2 : (f.toOrderHom (⟨b.1.1.down.1, hblt⟩ : Fin (deltaObj q.1).len).succ).1 =
            (f.toOrderHom ⟨b.1.1.down.1 + 1, by omega⟩).1 := rfl
        have hfb : (f.toOrderHom ⟨b.1.1.down.1 + 1, by omega⟩).1 ≤ (deltaObj p.1).len :=
          Nat.lt_succ_iff.mp (f.toOrderHom _).2
        rw [← hf1, ← hf2]
        rcases ha_cond with ha1eq | ha2eq <;> omega
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none => rfl
    | some i =>
      obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective i
      change Option.map ((prEquiv _ _).symm.trans (midPrEquiv _ _))
        (prMapFunAux (lcutFunctor.map φ.1) (rcutFunctor.map φ.2)
          ((prEquiv _ _).symm (prEquiv _ _ a))) =
        (cutMapFun h).toFun (some (midPrEquiv _ _ ((prEquiv _ _).symm (prEquiv _ _ a))))
      erw [Equiv.symm_apply_apply]
      cases hL : (cutMapFun h).toFun (some (midPrEquiv _ _ a)) with
      | none =>
        cases h1 : (lcutMapFun f).toFun (some a.1.1) with
        | none =>
          erw [prMapFunAux_eq_none_left (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) a h1]; rfl
        | some j1 =>
          cases h2 : (rcutMapFun g).toFun (some a.1.2) with
          | none =>
            erw [prMapFunAux_eq_none_right (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) a h2]; rfl
          | some j2 =>
            let b : PrElem (lcutObj.{u} (deltaObj q.1)) (rcutObj.{u} (deltaObj q.2)) :=
              ⟨(j1, j2), prMap_mem (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) h1 h2⟩
            have hbad := (hgap a b).1 ⟨h1, h2⟩
            rw [hL] at hbad; cases hbad
      | some k =>
        obtain ⟨b, rfl⟩ := (midPrEquiv _ _).surjective k
        obtain ⟨h1, h2⟩ := (hgap a b).2 hL
        erw [prMapFunAux_eq_some (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) a h1 h2]
        change some (midPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) _))) = some (midPrEquiv _ _ b)
        erw [Equiv.symm_apply_apply]
        rfl
  · obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (prEquiv _ _).surjective b
    have hord : (a.1.1.down.1 ≤ b.1.1.down.1 ∧ a.1.2.down.1 ≤ b.1.2.down.1) ↔
        (midPrEquiv _ _ a).down.1 ≤ (midPrEquiv _ _ b).down.1 := by
      have ha1 : a.1.1.down.1 < (deltaObj p.1).len + 1 := a.1.1.down.2
      have hb1 : b.1.1.down.1 < (deltaObj p.1).len + 1 := b.1.1.down.2
      have ha_c : a.1.1.down.1 = (deltaObj p.1).len ∨ a.1.2.down.1 = 0 := by
        rcases a.2 with h1 | h2
        · left; by_contra hne; simp [lcutFunctor, lcutObj, hne] at h1
        · right; by_contra hne; simp [rcutFunctor, rcutObj, hne] at h2
      have hb_c : b.1.1.down.1 = (deltaObj p.1).len ∨ b.1.2.down.1 = 0 := by
        rcases b.2 with h1 | h2
        · left; by_contra hne; simp [lcutFunctor, lcutObj, hne] at h1
        · right; by_contra hne; simp [rcutFunctor, rcutObj, hne] at h2
      change _ ↔ a.1.1.down.1 + a.1.2.down.1 ≤ b.1.1.down.1 + b.1.2.down.1
      rcases ha_c with h1 | h2 <;> rcases hb_c with h3 | h4 <;> omega
    have hiso : ∀ (x : PrElem (lcutFunctor.obj p.1) (rcutFunctor.obj p.2)),
        (prToCutMidIso p.1 p.2).hom.1.1.toFun (some (prEquiv _ _ x)) =
          some (midPrEquiv _ _ x) := fun x ↦ by
      change Option.map ((prEquiv _ _).symm.trans (midPrEquiv _ _)) (some (prEquiv _ _ x)) = _
      simp only [Option.map_some, Equiv.trans_apply]
      erw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨i, j, hi, hj, rfl, hle⟩
      obtain ⟨c, rfl⟩ := (prEquiv _ _).surjective i
      have ha' := (prMapFunAux_eq (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) a c).1 (by
        dsimp only [prAssoc, prMapFun] at hi; rwa [Equiv.symm_apply_apply] at hi)
      have hb' := (prMapFunAux_eq (lcutFunctor.map φ.1) (rcutFunctor.map φ.2) b c).1 (by
        dsimp only [prAssoc, prMapFun] at hj; rwa [Equiv.symm_apply_apply] at hj)
      have h1 := hle rfl
      dsimp only [prAssoc, prMapLe] at h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      refine ⟨midPrEquiv _ _ a, midPrEquiv _ _ b, hiso a, hiso b,
        ⟨⟨midPrEquiv _ _ c, (hgap a c).1 ha', (hgap b c).1 hb'⟩, hord.1 ⟨h1.1.2, h1.2.2⟩⟩,
        fun heq ↦ congrArg (prEquiv _ _) ((midPrEquiv _ _).injective heq)⟩
    · rintro ⟨i, j, hi, hj, ⟨⟨k, hka, hkb⟩, hle⟩, -⟩
      have hi' : i = midPrEquiv _ _ a := Option.some.inj (hi.symm.trans (hiso a))
      have hj' : j = midPrEquiv _ _ b := Option.some.inj (hj.symm.trans (hiso b))
      subst hi' hj'
      obtain ⟨c, rfl⟩ := (midPrEquiv _ _).surjective k
      obtain ⟨ha1, ha2⟩ := (hgap a c).2 hka
      obtain ⟨hb1, hb2⟩ := (hgap b c).2 hkb
      have hle' := hord.2 hle
      refine ⟨prEquiv _ _ c, prEquiv _ _ c,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨ha1, ha2⟩,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hb1, hb2⟩,
        rfl, fun _ ↦ ?_⟩
      dsimp only [prAssoc, prMapLe]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨⟨⟨c.1.1, ha1, hb1⟩, hle'.1⟩, ⟨⟨c.1.2, ha2, hb2⟩, hle'.2⟩⟩

/-- Naturality of `prToCutLeftIso` in `(m, n) ∈ Δ^op × Δ^op`. -/
theorem prToCutLeftIso_naturality {p q : DeltaOp.{u} × DeltaOp.{u}} (φ : p ⟶ q) :
    prAssoc.map (LMOperators.ofAssoc.map (cutFunctor.map φ.1), rcutFunctor.map φ.2) ≫
        (prToCutLeftIso q.1 q.2).hom =
      (prToCutLeftIso p.1 p.2).hom ≫ cutFunctor.map φ.1 := by
  let f : deltaObj q.1 ⟶ deltaObj p.1 := deltaHom φ.1
  let g : deltaObj q.2 ⟶ deltaObj p.2 := deltaHom φ.2
  have hrcut0 : (rcutMapFun g).toFun (some ⟨⟨0, Nat.zero_lt_succ _⟩⟩) =
      some ⟨⟨0, Nat.zero_lt_succ _⟩⟩ :=
    (rcutMapFun_eq_some g _ _).2 (by simp [rcutInGap])
  have hp2 : ∀ (m n : SimplexCategory)
      (a : PrElem (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj m.len)))
        (rcutObj.{u} n)), a.1.2 = ⟨⟨0, Nat.zero_lt_succ _⟩⟩ := fun m n a ↦ by
    rcases a.2 with h1 | h2
    · cases h1
    · apply ULift.ext; apply Fin.ext
      by_contra hne; simp [rcutObj, hne] at h2
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none => rfl
    | some i =>
      obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective i
      have ha2 := hp2 _ _ a
      change Option.map ((prEquiv _ _).symm.trans (leftPrEquiv _ _))
        (prMapFunAux (LMOperators.ofAssoc.map (cutFunctor.map φ.1)) (rcutFunctor.map φ.2)
          ((prEquiv _ _).symm (prEquiv _ _ a))) =
        (cutMapFun f).toFun (some (leftPrEquiv _ _ ((prEquiv _ _).symm (prEquiv _ _ a))))
      erw [Equiv.symm_apply_apply]
      cases h1 : (cutMapFun f).toFun (some a.1.1) with
      | none =>
        erw [prMapFunAux_eq_none_left (LMOperators.ofAssoc.map (cutFunctor.map φ.1))
          (rcutFunctor.map φ.2) a h1]; exact h1.symm
      | some j1 =>
        erw [prMapFunAux_eq_some (LMOperators.ofAssoc.map (cutFunctor.map φ.1))
          (rcutFunctor.map φ.2) a h1 (ha2 ▸ hrcut0)]
        change some (leftPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) _))) =
          (cutMapFun f).toFun (some a.1.1)
        erw [Equiv.symm_apply_apply]
        exact h1.symm
  · obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (prEquiv _ _).surjective b
    have ha2 := hp2 _ _ a
    have hb2 := hp2 _ _ b
    have hiso : ∀ (x : PrElem (LMOperators.ofAssoc.obj (cutFunctor.obj p.1)) (rcutFunctor.obj p.2)),
        (prToCutLeftIso p.1 p.2).hom.1.1.toFun (some (prEquiv _ _ x)) = some x.1.1 := fun x ↦ by
      change Option.map ((prEquiv _ _).symm.trans (leftPrEquiv _ _)) (some (prEquiv _ _ x)) = _
      simp only [Option.map_some, Equiv.trans_apply]
      erw [Equiv.symm_apply_apply]
      rfl
    constructor
    · rintro ⟨i, j, hi, hj, rfl, hle⟩
      obtain ⟨c, rfl⟩ := (prEquiv _ _).surjective i
      have ha' := (prMapFunAux_eq (LMOperators.ofAssoc.map (cutFunctor.map φ.1))
        (rcutFunctor.map φ.2) a c).1 (by
          dsimp only [prAssoc, prMapFun] at hi; rwa [Equiv.symm_apply_apply] at hi)
      have hb' := (prMapFunAux_eq (LMOperators.ofAssoc.map (cutFunctor.map φ.1))
        (rcutFunctor.map φ.2) b c).1 (by
          dsimp only [prAssoc, prMapFun] at hj; rwa [Equiv.symm_apply_apply] at hj)
      have h1 := hle rfl
      dsimp only [prAssoc, prMapLe] at h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      refine ⟨a.1.1, b.1.1, hiso a, hiso b, ⟨⟨c.1.1, ha'.1, hb'.1⟩, h1.1.2⟩, fun heq ↦ ?_⟩
      apply (prEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext heq (ha2.trans hb2.symm))
    · rintro ⟨i, j, hi, hj, ⟨⟨k, hka, hkb⟩, hle⟩, -⟩
      have hi' : i = a.1.1 := Option.some.inj (hi.symm.trans (hiso a))
      have hj' : j = b.1.1 := Option.some.inj (hj.symm.trans (hiso b))
      subst hi' hj'
      let c : PrElem (LMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj (deltaObj q.1).len)))
          (rcutObj.{u} (deltaObj q.2)) := ⟨(k, ⟨⟨0, Nat.zero_lt_succ _⟩⟩), Or.inr rfl⟩
      refine ⟨prEquiv _ _ c, prEquiv _ _ c,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hka, ha2 ▸ hrcut0⟩,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hkb, hb2 ▸ hrcut0⟩,
        rfl, fun _ ↦ ?_⟩
      dsimp only [prAssoc, prMapLe]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨⟨⟨k, hka, hkb⟩, hle⟩, ⟨⟨⟨⟨0, Nat.zero_lt_succ _⟩⟩, ha2 ▸ hrcut0, hb2 ▸ hrcut0⟩,
        by rw [ha2, hb2]⟩⟩

/-- Naturality of `prToCutRightIso` in `(m, n) ∈ Δ^op × Δ^op`. -/
theorem prToCutRightIso_naturality {p q : DeltaOp.{u} × DeltaOp.{u}} (φ : p ⟶ q) :
    prAssoc.map (lcutFunctor.map φ.1, RMOperators.ofAssoc.map (cutFunctor.map φ.2)) ≫
        (prToCutRightIso q.1 q.2).hom =
      (prToCutRightIso p.1 p.2).hom ≫ cutFunctor.map φ.2 := by
  let f : deltaObj q.1 ⟶ deltaObj p.1 := deltaHom φ.1
  let g : deltaObj q.2 ⟶ deltaObj p.2 := deltaHom φ.2
  have hlcutM : (lcutMapFun f).toFun (some ⟨⟨(deltaObj p.1).len, Nat.lt_succ_self _⟩⟩) =
      some ⟨⟨(deltaObj q.1).len, Nat.lt_succ_self _⟩⟩ :=
    (lcutMapFun_eq_some f _ _).2 (by
      simp only [lcutInGap, lt_irrefl, ↓reduceDIte]
      exact Nat.lt_succ_iff.mp (f.toOrderHom _).2)
  have hp1 : ∀ (m n : SimplexCategory)
      (a : PrElem (lcutObj.{u} m)
        (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj n.len)))),
      a.1.1 = ⟨⟨m.len, Nat.lt_succ_self _⟩⟩ := fun m n a ↦ by
    rcases a.2 with h1 | h2
    · apply ULift.ext; apply Fin.ext
      by_contra hne; simp [lcutObj, hne] at h1
    · cases h2
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none => rfl
    | some i =>
      obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective i
      have ha1 := hp1 _ _ a
      change Option.map ((prEquiv _ _).symm.trans (rightPrEquiv _ _))
        (prMapFunAux (lcutFunctor.map φ.1) (RMOperators.ofAssoc.map (cutFunctor.map φ.2))
          ((prEquiv _ _).symm (prEquiv _ _ a))) =
        (cutMapFun g).toFun (some (rightPrEquiv _ _ ((prEquiv _ _).symm (prEquiv _ _ a))))
      erw [Equiv.symm_apply_apply]
      cases h2 : (cutMapFun g).toFun (some a.1.2) with
      | none =>
        erw [prMapFunAux_eq_none_right (lcutFunctor.map φ.1)
          (RMOperators.ofAssoc.map (cutFunctor.map φ.2)) a h2]; exact h2.symm
      | some j2 =>
        erw [prMapFunAux_eq_some (lcutFunctor.map φ.1)
          (RMOperators.ofAssoc.map (cutFunctor.map φ.2)) a (ha1 ▸ hlcutM) h2]
        change some (rightPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) _))) =
          (cutMapFun g).toFun (some a.1.2)
        erw [Equiv.symm_apply_apply]
        exact h2.symm
  · obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (prEquiv _ _).surjective b
    have ha1 := hp1 _ _ a
    have hb1 := hp1 _ _ b
    have hiso : ∀ (x : PrElem (lcutFunctor.obj p.1) (RMOperators.ofAssoc.obj (cutFunctor.obj p.2))),
        (prToCutRightIso p.1 p.2).hom.1.1.toFun (some (prEquiv _ _ x)) = some x.1.2 := fun x ↦ by
      change Option.map ((prEquiv _ _).symm.trans (rightPrEquiv _ _)) (some (prEquiv _ _ x)) = _
      simp only [Option.map_some, Equiv.trans_apply]
      erw [Equiv.symm_apply_apply]
      rfl
    constructor
    · rintro ⟨i, j, hi, hj, rfl, hle⟩
      obtain ⟨c, rfl⟩ := (prEquiv _ _).surjective i
      have ha' := (prMapFunAux_eq (lcutFunctor.map φ.1)
        (RMOperators.ofAssoc.map (cutFunctor.map φ.2)) a c).1 (by
          dsimp only [prAssoc, prMapFun] at hi; rwa [Equiv.symm_apply_apply] at hi)
      have hb' := (prMapFunAux_eq (lcutFunctor.map φ.1)
        (RMOperators.ofAssoc.map (cutFunctor.map φ.2)) b c).1 (by
          dsimp only [prAssoc, prMapFun] at hj; rwa [Equiv.symm_apply_apply] at hj)
      have h1 := hle rfl
      dsimp only [prAssoc, prMapLe] at h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      refine ⟨a.1.2, b.1.2, hiso a, hiso b, ⟨⟨c.1.2, ha'.2, hb'.2⟩, h1.2.2⟩, fun heq ↦ ?_⟩
      apply (prEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext (ha1.trans hb1.symm) heq)
    · rintro ⟨i, j, hi, hj, ⟨⟨k, hka, hkb⟩, hle⟩, -⟩
      have hi' : i = a.1.2 := Option.some.inj (hi.symm.trans (hiso a))
      have hj' : j = b.1.2 := Option.some.inj (hj.symm.trans (hiso b))
      subst hi' hj'
      let c : PrElem (lcutObj.{u} (deltaObj q.1))
          (RMOperators.ofAssoc.obj (AssocOperators.of (FinitePointed.obj (deltaObj q.2).len))) :=
        ⟨(⟨⟨(deltaObj q.1).len, Nat.lt_succ_self _⟩⟩, k), Or.inl (by simp)⟩
      refine ⟨prEquiv _ _ c, prEquiv _ _ c,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨ha1 ▸ hlcutM, hka⟩,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hb1 ▸ hlcutM, hkb⟩,
        rfl, fun _ ↦ ?_⟩
      dsimp only [prAssoc, prMapLe]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨⟨⟨⟨⟨(deltaObj q.1).len, Nat.lt_succ_self _⟩⟩, ha1 ▸ hlcutM, hb1 ▸ hlcutM⟩,
        by rw [ha1, hb1]⟩, ⟨⟨k, hka, hkb⟩, hle⟩⟩

/-- Left span compatibility of `(prToCutMidIso, prToCutLeftIso)`. -/
theorem prToCut_left_compat (m n : DeltaOp.{u}) :
    prAssoc.map (gammaNat.app m, 𝟙 (rcutFunctor.obj n)) ≫ (prToCutLeftIso m n).hom =
      (prToCutMidIso m n).hom ≫ cutFunctor.map (deltaJoinToLeft.app (m, n)) := by
  let f := simplexJoinLeft (deltaObj m) (deltaObj n)
  have hcut : ∀ (a : PrElem (lcutObj.{u} (deltaObj m)) (rcutObj.{u} (deltaObj n)))
      (j : ULift.{u} (Fin (deltaObj m).len)),
      (cutMapFun f).toFun (some (midPrEquiv _ _ a)) = some j ↔
        a.1.1.down.1 = j.down.1 ∧ a.1.2.down.1 = 0 := by
    intro a j
    rw [cutMapFun_eq_some]
    unfold cutInGap midPrEquiv
    dsimp only [Equiv.coe_fn_mk, f]
    rw [simplexJoinLeft_apply, simplexJoinLeft_apply]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hj : j.down.1 < (deltaObj m).len := j.down.2
    have ha_c : a.1.1.down.1 = (deltaObj m).len ∨ a.1.2.down.1 = 0 := by
      rcases a.2 with h1 | h2
      · left; by_contra hne; simp [lcutObj, hne] at h1
      · right; by_contra hne; simp [rcutObj, hne] at h2
    rcases ha_c with h1 | h2 <;> omega
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none => rfl
    | some i =>
      obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective i
      change Option.map ((prEquiv _ _).symm.trans (leftPrEquiv _ _))
        (prMapFunAux (gammaNat.app m) (𝟙 (rcutFunctor.obj n))
          ((prEquiv _ _).symm (prEquiv _ _ a))) =
        (cutMapFun f).toFun (some (midPrEquiv _ _ ((prEquiv _ _).symm (prEquiv _ _ a))))
      erw [Equiv.symm_apply_apply]
      by_cases hlt : a.1.1.down.1 < (deltaObj m).len
      · have ha2 : a.1.2.down.1 = 0 := by
          rcases a.2 with h1 | h2
          · simp [lcutFunctor, lcutObj, Nat.ne_of_lt hlt] at h1
          · by_contra hne; simp [rcutFunctor, rcutObj, hne] at h2
        have hg : (gammaNat.app m).1.1.toFun (some a.1.1) = some ⟨⟨a.1.1.down.1, hlt⟩⟩ := by
          change (gammaComponentFun (deltaObj m)).toFun (some a.1.1) = _
          simp only [gammaComponentFun, hlt, ↓reduceDIte]; rfl
        erw [prMapFunAux_eq_some (gammaNat.app m) (𝟙 (rcutFunctor.obj n)) a hg rfl]
        change some (leftPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) _))) =
          (cutMapFun f).toFun (some (midPrEquiv _ _ a))
        erw [Equiv.symm_apply_apply]
        exact ((hcut a ⟨⟨a.1.1.down.1, hlt⟩⟩).2 ⟨rfl, ha2⟩).symm
      · have hg : (gammaNat.app m).1.1.toFun (some a.1.1) = none := by
          change (gammaComponentFun (deltaObj m)).toFun (some a.1.1) = none
          simp only [gammaComponentFun, hlt, ↓reduceDIte]
        erw [prMapFunAux_eq_none_left (gammaNat.app m) (𝟙 (rcutFunctor.obj n)) a hg]
        symm
        cases hc : (cutMapFun f).toFun (some (midPrEquiv _ _ a)) with
        | none => rfl
        | some j =>
          have hj := ((hcut a j).1 hc).1
          have := j.down.2
          omega
  · obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (prEquiv _ _).surjective b
    have hiso : ∀ (x : PrElem (lcutFunctor.obj m) (rcutFunctor.obj n)),
        (prToCutMidIso m n).hom.1.1.toFun (some (prEquiv _ _ x)) = some (midPrEquiv _ _ x) :=
      fun x ↦ by
        change some (midPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) x))) = _
        erw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨i, j, hi, hj, rfl, hle⟩
      obtain ⟨c, rfl⟩ := (prEquiv _ _).surjective i
      have ha' := (prMapFunAux_eq (gammaNat.app m) (𝟙 (rcutFunctor.obj n)) a c).1 (by
        dsimp only [prAssoc, prMapFun] at hi; rwa [Equiv.symm_apply_apply] at hi)
      have hb' := (prMapFunAux_eq (gammaNat.app m) (𝟙 (rcutFunctor.obj n)) b c).1 (by
        dsimp only [prAssoc, prMapFun] at hj; rwa [Equiv.symm_apply_apply] at hj)
      have h1 := hle rfl
      dsimp only [prAssoc, prMapLe] at h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      have haeq : a = b := Subtype.ext (Prod.ext h1.1.1 h1.2)
      subst haeq
      have hlt : a.1.1.down.1 < (deltaObj m).len := h1.1.2
      have ha2 : a.1.2.down.1 = 0 := by
        rcases a.2 with h1' | h2'
        · simp [lcutFunctor, lcutObj, Nat.ne_of_lt hlt] at h1'
        · by_contra hne; simp [rcutFunctor, rcutObj, hne] at h2'
      refine ⟨midPrEquiv _ _ a, midPrEquiv _ _ a, hiso a, hiso a,
        ⟨⟨⟨⟨a.1.1.down.1, hlt⟩⟩, (hcut a _).2 ⟨rfl, ha2⟩, (hcut a _).2 ⟨rfl, ha2⟩⟩, le_rfl⟩,
        fun _ ↦ rfl⟩
    · rintro ⟨i, j, hi, hj, ⟨⟨k, hka, hkb⟩, -⟩, -⟩
      have hi' : i = midPrEquiv _ _ a := Option.some.inj (hi.symm.trans (hiso a))
      have hj' : j = midPrEquiv _ _ b := Option.some.inj (hj.symm.trans (hiso b))
      subst hi' hj'
      obtain ⟨ha1, ha2⟩ := (hcut a k).1 hka
      obtain ⟨hb1, hb2⟩ := (hcut b k).1 hkb
      have hab : a = b :=
        Subtype.ext (Prod.ext (ULift.ext (Fin.ext (ha1.trans hb1.symm)))
          (ULift.ext (Fin.ext (ha2.trans hb2.symm))))
      subst hab
      have hlt : a.1.1.down.1 < (deltaObj m).len := ha1 ▸ k.down.2
      let c : PrElem (LMOperators.ofAssoc.obj (cutFunctor.obj m)) (rcutObj.{u} (deltaObj n)) :=
        ⟨(k, a.1.2), Or.inr (by simp [ha2])⟩
      have hga : (gammaNat.app m).1.1.toFun (some a.1.1) = some k := by
        change (gammaComponentFun (deltaObj m)).toFun (some a.1.1) = some k
        simp only [gammaComponentFun, hlt, ↓reduceDIte]
        exact congrArg some (ULift.ext (Fin.ext ha1))
      refine ⟨prEquiv _ _ c, prEquiv _ _ c,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hga, rfl⟩,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨hga, rfl⟩,
        rfl, fun _ ↦ ?_⟩
      dsimp only [prAssoc, prMapLe]
      rw [Equiv.symm_apply_apply]
      exact ⟨⟨rfl, hlt⟩, rfl⟩

/-- Right span compatibility of `(prToCutMidIso, prToCutRightIso)`. -/
theorem prToCut_right_compat (m n : DeltaOp.{u}) :
    prAssoc.map (𝟙 (lcutFunctor.obj m), rGammaNat.app n) ≫ (prToCutRightIso m n).hom =
      (prToCutMidIso m n).hom ≫ cutFunctor.map (deltaJoinToRight.app (m, n)) := by
  let f := simplexJoinRight (deltaObj m) (deltaObj n)
  have hcut : ∀ (a : PrElem (lcutObj.{u} (deltaObj m)) (rcutObj.{u} (deltaObj n)))
      (j : ULift.{u} (Fin (deltaObj n).len)),
      (cutMapFun f).toFun (some (midPrEquiv _ _ a)) = some j ↔
        a.1.1.down.1 = (deltaObj m).len ∧ a.1.2.down.1 = j.down.1 + 1 := by
    intro a j
    rw [cutMapFun_eq_some]
    unfold cutInGap midPrEquiv
    dsimp only [Equiv.coe_fn_mk, f]
    rw [simplexJoinRight_apply, simplexJoinRight_apply]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have ha1 : a.1.1.down.1 < (deltaObj m).len + 1 := a.1.1.down.2
    have ha_c : a.1.1.down.1 = (deltaObj m).len ∨ a.1.2.down.1 = 0 := by
      rcases a.2 with h1 | h2
      · left; by_contra hne; simp [lcutObj, hne] at h1
      · right; by_contra hne; simp [rcutObj, hne] at h2
    rcases ha_c with h1 | h2 <;> omega
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none => rfl
    | some i =>
      obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective i
      change Option.map ((prEquiv _ _).symm.trans (rightPrEquiv _ _))
        (prMapFunAux (𝟙 (lcutFunctor.obj m)) (rGammaNat.app n)
          ((prEquiv _ _).symm (prEquiv _ _ a))) =
        (cutMapFun f).toFun (some (midPrEquiv _ _ ((prEquiv _ _).symm (prEquiv _ _ a))))
      erw [Equiv.symm_apply_apply]
      by_cases hnz : a.1.2.down.1 = 0
      · have hg : (rGammaNat.app n).1.1.toFun (some a.1.2) = none := by
          change (rGammaComponentFun (deltaObj n)).toFun (some a.1.2) = none
          simp only [rGammaComponentFun, hnz, ↓reduceDIte]
        erw [prMapFunAux_eq_none_right (𝟙 (lcutFunctor.obj m)) (rGammaNat.app n) a hg]
        symm
        cases hc : (cutMapFun f).toFun (some (midPrEquiv _ _ a)) with
        | none => rfl
        | some j =>
          have hj := ((hcut a j).1 hc).2
          omega
      · have ha1 : a.1.1.down.1 = (deltaObj m).len := by
          rcases a.2 with h1 | h2
          · by_contra hne; simp [lcutFunctor, lcutObj, hne] at h1
          · simp [rcutFunctor, rcutObj, hnz] at h2
        have hlt : a.1.2.down.1 - 1 < (deltaObj n).len := by
          have : a.1.2.down.1 < (deltaObj n).len + 1 := a.1.2.down.2
          omega
        have hg : (rGammaNat.app n).1.1.toFun (some a.1.2) = some ⟨⟨a.1.2.down.1 - 1, hlt⟩⟩ := by
          change (rGammaComponentFun (deltaObj n)).toFun (some a.1.2) = _
          simp only [rGammaComponentFun, hnz, ↓reduceDIte]; rfl
        erw [prMapFunAux_eq_some (𝟙 (lcutFunctor.obj m)) (rGammaNat.app n) a rfl hg]
        change some (rightPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) _))) =
          (cutMapFun f).toFun (some (midPrEquiv _ _ a))
        erw [Equiv.symm_apply_apply]
        exact ((hcut a ⟨⟨a.1.2.down.1 - 1, hlt⟩⟩).2 ⟨ha1, by dsimp only; omega⟩).symm
  · obtain ⟨a, rfl⟩ := (prEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (prEquiv _ _).surjective b
    have hiso : ∀ (x : PrElem (lcutFunctor.obj m) (rcutFunctor.obj n)),
        (prToCutMidIso m n).hom.1.1.toFun (some (prEquiv _ _ x)) = some (midPrEquiv _ _ x) :=
      fun x ↦ by
        change some (midPrEquiv _ _ ((prEquiv _ _).symm ((prEquiv _ _) x))) = _
        erw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨i, j, hi, hj, rfl, hle⟩
      obtain ⟨c, rfl⟩ := (prEquiv _ _).surjective i
      have ha' := (prMapFunAux_eq (𝟙 (lcutFunctor.obj m)) (rGammaNat.app n) a c).1 (by
        dsimp only [prAssoc, prMapFun] at hi; rwa [Equiv.symm_apply_apply] at hi)
      have hb' := (prMapFunAux_eq (𝟙 (lcutFunctor.obj m)) (rGammaNat.app n) b c).1 (by
        dsimp only [prAssoc, prMapFun] at hj; rwa [Equiv.symm_apply_apply] at hj)
      have h1 := hle rfl
      dsimp only [prAssoc, prMapLe] at h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      have haeq : a = b := Subtype.ext (Prod.ext h1.1 h1.2.1)
      subst haeq
      have hnz : a.1.2.down.1 ≠ 0 := h1.2.2
      have ha1 : a.1.1.down.1 = (deltaObj m).len := by
        rcases a.2 with h1' | h2'
        · by_contra hne; simp [lcutFunctor, lcutObj, hne] at h1'
        · simp [rcutFunctor, rcutObj, hnz] at h2'
      have hlt : a.1.2.down.1 - 1 < (deltaObj n).len := by
        have : a.1.2.down.1 < (deltaObj n).len + 1 := a.1.2.down.2
        omega
      refine ⟨midPrEquiv _ _ a, midPrEquiv _ _ a, hiso a, hiso a,
        ⟨⟨⟨⟨a.1.2.down.1 - 1, hlt⟩⟩, (hcut a _).2 ⟨ha1, by dsimp only; omega⟩,
          (hcut a _).2 ⟨ha1, by dsimp only; omega⟩⟩, le_rfl⟩,
        fun _ ↦ rfl⟩
    · rintro ⟨i, j, hi, hj, ⟨⟨k, hka, hkb⟩, -⟩, -⟩
      have hi' : i = midPrEquiv _ _ a := Option.some.inj (hi.symm.trans (hiso a))
      have hj' : j = midPrEquiv _ _ b := Option.some.inj (hj.symm.trans (hiso b))
      subst hi' hj'
      obtain ⟨ha1, ha2⟩ := (hcut a k).1 hka
      obtain ⟨hb1, hb2⟩ := (hcut b k).1 hkb
      have hab : a = b :=
        Subtype.ext (Prod.ext (ULift.ext (Fin.ext (ha1.trans hb1.symm)))
          (ULift.ext (Fin.ext (ha2.trans hb2.symm))))
      subst hab
      have hnz : a.1.2.down.1 ≠ 0 := by omega
      let c : PrElem (lcutObj.{u} (deltaObj m)) (RMOperators.ofAssoc.obj (cutFunctor.obj n)) :=
        ⟨(a.1.1, k), Or.inl (by simp [ha1])⟩
      have hga : (rGammaNat.app n).1.1.toFun (some a.1.2) = some k := by
        change (rGammaComponentFun (deltaObj n)).toFun (some a.1.2) = some k
        simp only [rGammaComponentFun, hnz, ↓reduceDIte]
        exact congrArg some (ULift.ext (Fin.ext (by dsimp only; omega)))
      refine ⟨prEquiv _ _ c, prEquiv _ _ c,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨rfl, hga⟩,
        by dsimp only [prAssoc, prMapFun]; rw [Equiv.symm_apply_apply]; exact (prMapFunAux_eq _ _ _ _).2 ⟨rfl, hga⟩,
        rfl, fun _ ↦ ?_⟩
      dsimp only [prAssoc, prMapLe]
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, ⟨rfl, hnz⟩⟩

/-- Functor `prSpanFunctor : (Δ^op × Δ^op) × SpanShape ⥤ Assoc^⊗` giving the `Pr_assoc` bottom
span `Pr(ofAssoc(Cut m), RCut n) ← Pr(LCut m, RCut n) → Pr(LCut m, ofAssoc(Cut n))`. -/
noncomputable def prSpanFunctor : (DeltaOp.{u} × DeltaOp.{u}) × SpanShape.{u} ⥤ AssocOperators.{u} where
  obj p :=
    match p.2 with
    | .mid => prAssoc.obj (lcutFunctor.obj p.1.1, rcutFunctor.obj p.1.2)
    | .left => prAssoc.obj (LMOperators.ofAssoc.obj (cutFunctor.obj p.1.1), rcutFunctor.obj p.1.2)
    | .right => prAssoc.obj (lcutFunctor.obj p.1.1, RMOperators.ofAssoc.obj (cutFunctor.obj p.1.2))
  map {p q} φ :=
    match p, q, φ with
    | ⟨_, .mid⟩, ⟨_, .mid⟩, φ => prAssoc.map (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2)
    | ⟨_, .left⟩, ⟨_, .left⟩, φ =>
        prAssoc.map (LMOperators.ofAssoc.map (cutFunctor.map φ.1.1), rcutFunctor.map φ.1.2)
    | ⟨_, .right⟩, ⟨_, .right⟩, φ =>
        prAssoc.map (lcutFunctor.map φ.1.1, RMOperators.ofAssoc.map (cutFunctor.map φ.1.2))
    | ⟨_, .mid⟩, ⟨y, .left⟩, φ =>
        prAssoc.map (lcutFunctor.map φ.1.1 ≫ gammaNat.app y.1, rcutFunctor.map φ.1.2)
    | ⟨_, .mid⟩, ⟨y, .right⟩, φ =>
        prAssoc.map (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2 ≫ rGammaNat.app y.2)
    | ⟨_, .left⟩, ⟨_, .mid⟩, φ => False.elim φ.2.le
    | ⟨_, .left⟩, ⟨_, .right⟩, φ => False.elim φ.2.le
    | ⟨_, .right⟩, ⟨_, .mid⟩, φ => False.elim φ.2.le
    | ⟨_, .right⟩, ⟨_, .left⟩, φ => False.elim φ.2.le
  map_id p := by
    rcases p with ⟨⟨m, n⟩, s⟩
    cases s
    · change prAssoc.map (X := (lcutFunctor.obj m, rcutFunctor.obj n))
          (Y := (lcutFunctor.obj m, rcutFunctor.obj n)) (lcutFunctor.map (𝟙 m), rcutFunctor.map (𝟙 n)) = 𝟙 _
      rw [lcutFunctor.map_id, rcutFunctor.map_id]; exact prAssoc.map_id _
    · change prAssoc.map (X := (LMOperators.ofAssoc.obj (cutFunctor.obj m), rcutFunctor.obj n))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj m), rcutFunctor.obj n))
          (LMOperators.ofAssoc.map (cutFunctor.map (𝟙 m)), rcutFunctor.map (𝟙 n)) = 𝟙 _
      rw [cutFunctor.map_id, LMOperators.ofAssoc.map_id, rcutFunctor.map_id]; exact prAssoc.map_id _
    · change prAssoc.map (X := (lcutFunctor.obj m, RMOperators.ofAssoc.obj (cutFunctor.obj n)))
          (Y := (lcutFunctor.obj m, RMOperators.ofAssoc.obj (cutFunctor.obj n)))
          (lcutFunctor.map (𝟙 m), RMOperators.ofAssoc.map (cutFunctor.map (𝟙 n))) = 𝟙 _
      rw [lcutFunctor.map_id, cutFunctor.map_id, RMOperators.ofAssoc.map_id]; exact prAssoc.map_id _
  map_comp {p q r} φ ψ := by
    rcases p with ⟨x, sp⟩
    rcases q with ⟨y, sq⟩
    rcases r with ⟨z, sr⟩
    cases sp <;> cases sq <;> cases sr <;> try exact False.elim φ.2.le
    all_goals try exact False.elim ψ.2.le
    · change prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (lcutFunctor.obj z.1, rcutFunctor.obj z.2))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1), rcutFunctor.map (φ.1.2 ≫ ψ.1.2)) = _
      rw [lcutFunctor.map_comp, rcutFunctor.map_comp]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
        (Y := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
        (Z := (lcutFunctor.obj z.1, rcutFunctor.obj z.2))
        (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2)
        (lcutFunctor.map ψ.1.1, rcutFunctor.map ψ.1.2)
    · change prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1) ≫ gammaNat.app z.1, rcutFunctor.map (φ.1.2 ≫ ψ.1.2)) = _
      rw [lcutFunctor.map_comp, Category.assoc, rcutFunctor.map_comp]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
        (Y := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
        (Z := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
        (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2)
        (lcutFunctor.map ψ.1.1 ≫ gammaNat.app z.1, rcutFunctor.map ψ.1.2)
    · change prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1), rcutFunctor.map (φ.1.2 ≫ ψ.1.2) ≫ rGammaNat.app z.2) = _
      rw [lcutFunctor.map_comp, rcutFunctor.map_comp, Category.assoc]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
        (Y := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
        (Z := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
        (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2)
        (lcutFunctor.map ψ.1.1, rcutFunctor.map ψ.1.2 ≫ rGammaNat.app z.2)
    · change prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1) ≫ gammaNat.app z.1, rcutFunctor.map (φ.1.2 ≫ ψ.1.2)) =
        prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
          (lcutFunctor.map φ.1.1 ≫ gammaNat.app y.1, rcutFunctor.map φ.1.2) ≫
        prAssoc.map (X := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
          (LMOperators.ofAssoc.map (cutFunctor.map ψ.1.1), rcutFunctor.map ψ.1.2)
      rw [lcutFunctor.map_comp, Category.assoc, gammaNat.naturality ψ.1.1, ← Category.assoc,
        rcutFunctor.map_comp]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
        (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
        (Z := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
        (lcutFunctor.map φ.1.1 ≫ gammaNat.app y.1, rcutFunctor.map φ.1.2)
        (LMOperators.ofAssoc.map (cutFunctor.map ψ.1.1), rcutFunctor.map ψ.1.2)
    · change prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1), rcutFunctor.map (φ.1.2 ≫ ψ.1.2) ≫ rGammaNat.app z.2) =
        prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
          (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2 ≫ rGammaNat.app y.2) ≫
        prAssoc.map (X := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
          (Y := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
          (lcutFunctor.map ψ.1.1, RMOperators.ofAssoc.map (cutFunctor.map ψ.1.2))
      rw [lcutFunctor.map_comp, rcutFunctor.map_comp, Category.assoc, rGammaNat.naturality ψ.1.2,
        ← Category.assoc]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
        (Y := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
        (Z := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
        (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2 ≫ rGammaNat.app y.2)
        (lcutFunctor.map ψ.1.1, RMOperators.ofAssoc.map (cutFunctor.map ψ.1.2))
    · change prAssoc.map (X := (LMOperators.ofAssoc.obj (cutFunctor.obj x.1), rcutFunctor.obj x.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
          (LMOperators.ofAssoc.map (cutFunctor.map (φ.1.1 ≫ ψ.1.1)), rcutFunctor.map (φ.1.2 ≫ ψ.1.2)) = _
      rw [cutFunctor.map_comp, LMOperators.ofAssoc.map_comp, rcutFunctor.map_comp]
      exact prAssoc.map_comp (X := (LMOperators.ofAssoc.obj (cutFunctor.obj x.1), rcutFunctor.obj x.2))
        (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
        (Z := (LMOperators.ofAssoc.obj (cutFunctor.obj z.1), rcutFunctor.obj z.2))
        (LMOperators.ofAssoc.map (cutFunctor.map φ.1.1), rcutFunctor.map φ.1.2)
        (LMOperators.ofAssoc.map (cutFunctor.map ψ.1.1), rcutFunctor.map ψ.1.2)
    · change prAssoc.map (X := (lcutFunctor.obj x.1, RMOperators.ofAssoc.obj (cutFunctor.obj x.2)))
          (Y := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
          (lcutFunctor.map (φ.1.1 ≫ ψ.1.1), RMOperators.ofAssoc.map (cutFunctor.map (φ.1.2 ≫ ψ.1.2))) = _
      rw [lcutFunctor.map_comp, cutFunctor.map_comp, RMOperators.ofAssoc.map_comp]
      exact prAssoc.map_comp (X := (lcutFunctor.obj x.1, RMOperators.ofAssoc.obj (cutFunctor.obj x.2)))
        (Y := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
        (Z := (lcutFunctor.obj z.1, RMOperators.ofAssoc.obj (cutFunctor.obj z.2)))
        (lcutFunctor.map φ.1.1, RMOperators.ofAssoc.map (cutFunctor.map φ.1.2))
        (lcutFunctor.map ψ.1.1, RMOperators.ofAssoc.map (cutFunctor.map ψ.1.2))

/-- Natural transformation `prSpanFunctor ⟶ SpanShape.toDeltaOp ⋙ cutFunctor` whose components
are the canonical isomorphisms `prToCutMidIso`, `prToCutLeftIso`, `prToCutRightIso`. -/
noncomputable def prToCutSpanNat : prSpanFunctor.{u} ⟶ SpanShape.toDeltaOp.{u} ⋙ cutFunctor.{u} where
  app p :=
    match p with
    | ⟨⟨m, n⟩, .mid⟩ => (prToCutMidIso m n).hom
    | ⟨⟨m, n⟩, .left⟩ => (prToCutLeftIso m n).hom
    | ⟨⟨m, n⟩, .right⟩ => (prToCutRightIso m n).hom
  naturality {p q} φ := by
    rcases p with ⟨x, sp⟩
    rcases q with ⟨y, sq⟩
    cases sp <;> cases sq <;> try exact False.elim φ.2.le
    · exact prToCutMidIso_naturality φ.1
    · change prAssoc.map (lcutFunctor.map φ.1.1 ≫ gammaNat.app y.1, rcutFunctor.map φ.1.2) ≫
          (prToCutLeftIso y.1 y.2).hom =
        (prToCutMidIso x.1 x.2).hom ≫ cutFunctor.map (deltaJoin.map φ.1 ≫ deltaJoinToLeft.app y)
      have hsplit : prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
          (lcutFunctor.map φ.1.1 ≫ gammaNat.app y.1, rcutFunctor.map φ.1.2) =
          prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
            (Y := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
            (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2) ≫
            prAssoc.map (X := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
              (Y := (LMOperators.ofAssoc.obj (cutFunctor.obj y.1), rcutFunctor.obj y.2))
              (gammaNat.app y.1, 𝟙 (rcutFunctor.obj y.2)) := by
        rw [← prAssoc.map_comp]; congr 1; simp
      rw [hsplit, Category.assoc, prToCut_left_compat, ← Category.assoc,
        prToCutMidIso_naturality φ.1, Category.assoc, cutFunctor.map_comp]
    · change prAssoc.map (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2 ≫ rGammaNat.app y.2) ≫
          (prToCutRightIso y.1 y.2).hom =
        (prToCutMidIso x.1 x.2).hom ≫ cutFunctor.map (deltaJoin.map φ.1 ≫ deltaJoinToRight.app y)
      have hsplit : prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
          (Y := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
          (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2 ≫ rGammaNat.app y.2) =
          prAssoc.map (X := (lcutFunctor.obj x.1, rcutFunctor.obj x.2))
            (Y := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
            (lcutFunctor.map φ.1.1, rcutFunctor.map φ.1.2) ≫
            prAssoc.map (X := (lcutFunctor.obj y.1, rcutFunctor.obj y.2))
              (Y := (lcutFunctor.obj y.1, RMOperators.ofAssoc.obj (cutFunctor.obj y.2)))
              (𝟙 (lcutFunctor.obj y.1), rGammaNat.app y.2) := by
        rw [← prAssoc.map_comp]; congr 1; simp
      rw [hsplit, Category.assoc, prToCut_right_compat, ← Category.assoc,
        prToCutMidIso_naturality φ.1, Category.assoc, cutFunctor.map_comp]
    · exact prToCutLeftIso_naturality φ.1
    · exact prToCutRightIso_naturality φ.1

/-- Generic cylinder functor `C × Fin 2 ⥤ D` realizing a natural transformation `α : F ⟶ G`. -/
def natTransCylinder {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ⟶ G) :
    C × Fin 2 ⥤ D where
  obj p :=
    match p.2 with
    | ⟨0, _⟩ => F.obj p.1
    | ⟨1, _⟩ => G.obj p.1
  map {p q} φ :=
    match p, q, φ with
    | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => F.map φ.1
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨1, _⟩⟩, φ => G.map φ.1
    | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨1, _⟩⟩, φ => F.map φ.1 ≫ α.app y
    | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨0, _⟩⟩, φ => absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
  map_id p := by
    rcases p with ⟨x, ⟨k, hk⟩⟩
    match k, hk with
    | 0, _ => exact F.map_id x
    | 1, _ => exact G.map_id x
  map_comp {p q r} φ ψ := by
    rcases p with ⟨x, ⟨kp, hkp⟩⟩
    rcases q with ⟨y, ⟨kq, hkq⟩⟩
    rcases r with ⟨z, ⟨kr, hkr⟩⟩
    match kp, hkp, kq, hkq, kr, hkr with
    | 0, _, 0, _, 0, _ => exact F.map_comp φ.1 ψ.1
    | 1, _, 1, _, 1, _ => exact G.map_comp φ.1 ψ.1
    | 0, _, 0, _, 1, _ =>
      change F.map (φ.1 ≫ ψ.1) ≫ α.app z = F.map φ.1 ≫ (F.map ψ.1 ≫ α.app z)
      rw [F.map_comp, Category.assoc]
    | 0, _, 1, _, 1, _ =>
      change F.map (φ.1 ≫ ψ.1) ≫ α.app z = (F.map φ.1 ≫ α.app y) ≫ G.map ψ.1
      rw [F.map_comp, Category.assoc, α.naturality ψ.1, ← Category.assoc]
    | 1, _, 0, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 1, _, 0, _, 1, _ => exact absurd (show (1 : ℕ) ≤ 0 from φ.2.le) (by decide)
    | 0, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)
    | 1, _, 1, _, 0, _ => exact absurd (show (1 : ℕ) ≤ 0 from ψ.2.le) (by decide)

/-- Cylinder functor `(Δ^op × Δ^op) × (SpanShape × Fin 2) ⥤ Assoc^⊗` realizing `prToCutSpanNat`. -/
noncomputable def prToCutSpanFunctor :
    (DeltaOp.{u} × DeltaOp.{u}) × (SpanShape.{u} × Fin 2) ⥤ AssocOperators.{u} :=
  Functor.prod'
    (Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _))
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
  natTransCylinder prToCutSpanNat.{u}

/-- Simplicial homotopy `(N(Δ)^op × N(Δ)^op) × (N(SpanShape) × Δ¹) ⟶ N(Assoc^⊗)` realizing
`prToCutSpanNat`. -/
noncomputable def prToCutSpanNerve :
    (deltaOpNerve.{u} ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      assocNerve.{u} where
  app n := ↾fun p ↦
    let e : Fin (n.unop.len + 1) ⥤ Fin 2 := (SSet.stdSimplex.objEquiv p.2.2).toOrderHom.monotone.functor
    (Functor.prod' (Functor.prod' p.1.1 p.1.2) (Functor.prod' p.2.1 e) ⋙ prToCutSpanFunctor.{u} :
      ComposableArrows AssocOperators.{u} n.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

/-- Right-leg restriction of `prToCutSpanNerve` to `s = SpanShape.right`. -/
noncomputable def prToCutRightNerve :
    (deltaOpNerve.{u} ⊗ deltaOpNerve.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ assocNerve.{u} :=
  (𝟙 (deltaOpNerve.{u} ⊗ deltaOpNerve.{u}) ⊗ₘ
    lift (SSet.const (ComposableArrows.mk₀ SpanShape.right : (nerve SpanShape.{u}) _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u}))) ≫ prToCutSpanNerve

theorem prToCutRightNerve_at_one :
    lift (𝟙 (deltaOpNerve.{u} ⊗ deltaOpNerve.{u})) (SSet.const deltaOneVertex1) ≫
      prToCutRightNerve = snd deltaOpNerve.{u} deltaOpNerve.{u} ≫ cutNerve := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  change cutFunctor.map (p.2.map' i (i + 1)) = 𝟙 _ ≫ cutFunctor.map (p.2.map' i (i + 1)) ≫ 𝟙 _
  simp

/-! ### Evaluation maps from `ℳ^⊛` and the canonical `RMod_A(𝒞)` bottom span -/

/-- Evaluation `ℳ^⊛ × Δ¹ ⟶ ℳ^⊗` realizing the inert natural transformation `α → α'` of
Construction 4.8.4.4(b). -/
noncomputable def rCircEval {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircObj q_M ⊗ (Δ[1] : SSet.{u}) ⟶ M_tens where
  app n := match n with
    | op k => ↾fun p ↦
      SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.yonedaEquiv.symm p.2) ≫
        p.1.1.hom)
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    have hp2 : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f.op p.2) =
        stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.2 := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f.op p.2)) ≫
        (stdSimplex.map f ▷ (Δ[1] : SSet.{u})) ≫ p.1.1.hom) =
      M_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm p.2) ≫ p.1.1.hom))
    rw [hp2, SSet.yonedaEquiv_naturality]
    congr 1

/-- Evaluation `ℳ^⊛ ⟶ 𝒞^⊗ = ℳ^⊗ ×_{RM^⊗} Assoc^⊗` at vertex `1 ∈ Δ¹`. -/
noncomputable def rCircAtOne {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u}) :
    rCircObj q_M ⟶ pullback q_M inclAssocRM :=
  rCircToCCirc q_M ≫ pullback.fst (pullback.snd q_M inclAssocRM) cutNerve

/-- Total space `X = ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛` for a right-tensored `q_M : ℳ^⊗ ⟶ N(RM^⊗)` and
algebra `A : N(Assoc^⊗) ⟶ 𝒞^⊗`. -/
noncomputable abbrev rModBarTotal {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) : SSet.{u} :=
  barTotal q_M (𝟙 (pullback q_M inclAssocRM)) (Category.id_comp _)
    (rModAProj (pullback.snd q_M inclAssocRM) A)
    (rModAPiA (pullback.snd q_M inclAssocRM) A)
    (rModAPiA_comp (pullback.snd q_M inclAssocRM) A)

/-- Canonical projection `q_X : X ⟶ N(Δ)^op`. -/
noncomputable abbrev rModBarProj {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) :
    rModBarTotal q_M A ⟶ deltaOpNerve.{u} :=
  barProj q_M (𝟙 (pullback q_M inclAssocRM)) (Category.id_comp _)
    (rModAProj (pullback.snd q_M inclAssocRM) A)
    (rModAPiA (pullback.snd q_M inclAssocRM) A)
    (rModAPiA_comp (pullback.snd q_M inclAssocRM) A)

/-- Indicator `Δ[k] ⟶ Δ[1]` of a `k`-simplex `τ` of `nerve SpanShape` mapping `mid ↦ 0` and
non-`mid` to `1`. -/
noncomputable def spanSimplexToDeltaOne {k : SimplexCategory}
    (τ : (nerve SpanShape.{u}).obj (op k)) : (stdSimplex.obj k : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm <| SSet.stdSimplex.objEquiv.symm <| SimplexCategory.Hom.mk
    { toFun := fun i ↦ if τ.obj i = .mid then 0 else 1
      monotone' := fun a b hab ↦ by
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · have hle : τ.obj a ≤ τ.obj b := leOfHom (τ.map (homOfLE hab))
          rw [hb] at hle
          cases hτ : τ.obj a <;> rw [hτ] at hle ha
          · exact (ha rfl).elim
          · exact False.elim hle
          · exact False.elim hle
        · exact le_rfl }

theorem spanSimplexToDeltaOne_natural {m n : SimplexCategory} (f : n ⟶ m)
    (τ : (nerve SpanShape.{u}).obj (op m)) :
    spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op τ) =
      stdSimplex.map f ≫ spanSimplexToDeltaOne τ := by
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality, spanSimplexToDeltaOne, spanSimplexToDeltaOne,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply SSet.stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext i
  rfl

/-- Every simplex of `nerve SpanShape` either avoids `right` or avoids `left`. -/
theorem spanSimplex_cases {k : SimplexCategory} (τ : (nerve SpanShape.{u}).obj (op k)) :
    (∀ i, τ.obj i ≠ .right) ∨ (∀ i, τ.obj i ≠ .left) := by
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  rcases le_total i j with hij | hji
  · have hle : τ.obj i ≤ τ.obj j := leOfHom (τ.map (homOfLE hij))
    rw [hi, hj] at hle; exact hle
  · have hle : τ.obj j ≤ τ.obj i := leOfHom (τ.map (homOfLE hji))
    rw [hi, hj] at hle; exact hle

/-- Canonical `RMod_A(𝒞)` bottom span `(X × N(Δ)^op) × N(SpanShape) ⟶ 𝒞^⊗` induced directly by
`x_R ∈ RMod_A(𝒞)^⊛` evaluated on `γ_R : N(Δ)^op × Δ¹ ⟶ N(RM^⊗)`. -/
noncomputable def rModBottomSpan {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) :
    (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ nerve SpanShape.{u} ⟶
      pullback q_M inclAssocRM where
  app n := match n with
    | op k => ↾fun p ↦ by
      classical
      let xR := (pullback.snd (rCircToCCircVia q_M (𝟙 _) (Category.id_comp _))
        (mCircToCCircVia (rModAProj (pullback.snd q_M inclAssocRM) A)
          (rModAPiA (pullback.snd q_M inclAssocRM) A)
          (rModAPiA_comp (pullback.snd q_M inclAssocRM) A))).app (op k) p.1.1
      let σn : (stdSimplex.obj k : SSet.{u}) ⟶ deltaOpNerve.{u} := SSet.yonedaEquiv.symm p.1.2
      let e : (stdSimplex.obj k : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := spanSimplexToDeltaOne p.2
      exact if ∀ i, p.2.obj i ≠ .right then
        let y : RModASimplex (pullback.snd q_M inclAssocRM) A k :=
          SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj k : SSet.{u})) e ≫ xR.1.hom)
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (σn ≫ rcutNerve) ≫ y.map)
      else
        let y0 : RModASimplex (pullback.snd q_M inclAssocRM) A k :=
          SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (SSet.const deltaOneVertex0) ≫
            xR.1.hom)
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj k : SSet.{u})) (lift σn e ≫ rGammaNerve) ≫
          y0.map)
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    classical
    let projR := pullback.snd (rCircToCCircVia q_M (𝟙 _) (Category.id_comp _))
      (mCircToCCircVia (rModAProj (pullback.snd q_M inclAssocRM) A)
        (rModAPiA (pullback.snd q_M inclAssocRM) A)
        (rModAPiA_comp (pullback.snd q_M inclAssocRM) A))
    let xR_m := projR.app (op m) p.1.1
    let xR_n := projR.app (op n) ((rModBarTotal q_M A).map f.op p.1.1)
    have hxR : xR_n = (mCircObj (rModAProj (pullback.snd q_M inclAssocRM) A)).map f.op xR_m :=
      ConcreteCategory.congr_hom (projR.naturality f.op) p.1.1
    have hσ : SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2) =
        stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2 := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have he : spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2) =
        stdSimplex.map f ≫ spanSimplexToDeltaOne p.2 :=
      spanSimplexToDeltaOne_natural f p.2
    have hleft_step : ∀ (e_m : (stdSimplex.obj m : SSet.{u}) ⟶ (Δ[1] : SSet.{u})),
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            ((stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2) ≫ rcutNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u})) (stdSimplex.map f ≫ e_m) ≫
            xR_n.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A n).map) =
        (pullback q_M inclAssocRM).map f.op (SSet.yonedaEquiv
          (lift (𝟙 (stdSimplex.obj m : SSet.{u})) (SSet.yonedaEquiv.symm p.1.2 ≫ rcutNerve) ≫
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u})) e_m ≫ xR_m.1.hom) :
              RModASimplex (pullback.snd q_M inclAssocRM) A m).map)) := fun e_m ↦ by
      have hy : (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u})) (stdSimplex.map f ≫ e_m) ≫
            xR_n.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A n) =
          (rModAObj (pullback.snd q_M inclAssocRM) A).map f.op
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u})) e_m ≫ xR_m.1.hom)) := by
        rw [hxR, SSet.yonedaEquiv_naturality]
        congr 1
      rw [hy]
      conv_rhs => rw [SSet.yonedaEquiv_naturality]
      have hL : lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            ((stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2) ≫ rcutNerve) ≫
          (stdSimplex.map f ▷ rmNerve.{u}) =
          stdSimplex.map f ≫ lift (𝟙 (stdSimplex.obj m : SSet.{u}))
            (SSet.yonedaEquiv.symm p.1.2 ≫ rcutNerve) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      change SSet.yonedaEquiv (lift (𝟙 _) _ ≫ (stdSimplex.map f ▷ rmNerve.{u}) ≫ _) = _
      rw [← Category.assoc, hL, Category.assoc]
    have hright_step : ∀ (e_m : (stdSimplex.obj m : SSet.{u}) ⟶ (Δ[1] : SSet.{u})),
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            (lift (stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2) (stdSimplex.map f ≫ e_m) ≫
              rGammaNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u})) (SSet.const deltaOneVertex0) ≫
            xR_n.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A n).map) =
        (pullback q_M inclAssocRM).map f.op (SSet.yonedaEquiv
          (lift (𝟙 (stdSimplex.obj m : SSet.{u}))
            (lift (SSet.yonedaEquiv.symm p.1.2) e_m ≫ rGammaNerve) ≫
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u})) (SSet.const deltaOneVertex0) ≫
              xR_m.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A m).map)) := fun e_m ↦ by
      have hy0 : (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            (SSet.const deltaOneVertex0) ≫ xR_n.1.hom) :
            RModASimplex (pullback.snd q_M inclAssocRM) A n) =
          (rModAObj (pullback.snd q_M inclAssocRM) A).map f.op
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u})) (SSet.const deltaOneVertex0) ≫
              xR_m.1.hom)) := by
        rw [hxR, SSet.yonedaEquiv_naturality]
        congr 1
      rw [hy0]
      conv_rhs => rw [SSet.yonedaEquiv_naturality]
      have hpair : lift (stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2) (stdSimplex.map f ≫ e_m) =
          stdSimplex.map f ≫ lift (SSet.yonedaEquiv.symm p.1.2) e_m := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have hR : lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            (lift (stdSimplex.map f ≫ SSet.yonedaEquiv.symm p.1.2) (stdSimplex.map f ≫ e_m) ≫
              rGammaNerve) ≫ (stdSimplex.map f ▷ rmNerve.{u}) =
          stdSimplex.map f ≫ lift (𝟙 (stdSimplex.obj m : SSet.{u}))
            (lift (SSet.yonedaEquiv.symm p.1.2) e_m ≫ rGammaNerve) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd]
          rw [hpair, Category.assoc]
      change SSet.yonedaEquiv (lift (𝟙 _) _ ≫ (stdSimplex.map f ▷ rmNerve.{u}) ≫ _) = _
      rw [← Category.assoc, hR, Category.assoc]
    dsimp only [types_comp_apply]
    change (if ∀ (i : Fin (n.len + 1)), ((nerve SpanShape.{u}).map f.op p.2).obj i ≠ .right then
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2) ≫ rcutNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
              (spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2)) ≫ xR_n.1.hom) :
            RModASimplex (pullback.snd q_M inclAssocRM) A n).map)
      else
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
            (lift (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2))
              (spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2)) ≫ rGammaNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u})) (SSet.const deltaOneVertex0) ≫
            xR_n.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A n).map)) =
      (pullback q_M inclAssocRM).map f.op (if ∀ (i : Fin (m.len + 1)), p.2.obj i ≠ .right then
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u}))
            (SSet.yonedaEquiv.symm p.1.2 ≫ rcutNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u}))
              (spanSimplexToDeltaOne p.2) ≫ xR_m.1.hom) :
            RModASimplex (pullback.snd q_M inclAssocRM) A m).map)
      else
        SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u}))
            (lift (SSet.yonedaEquiv.symm p.1.2) (spanSimplexToDeltaOne p.2) ≫ rGammaNerve) ≫
          (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj m : SSet.{u})) (SSet.const deltaOneVertex0) ≫
            xR_m.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A m).map))
    split_ifs with h1 h2 h2
    · rw [hσ, he]; exact hleft_step (spanSimplexToDeltaOne p.2)
    · -- `p.2` avoids `left` (since `¬ h2`), and `f^* p.2` avoids `right` (`h1`), so `f^* p.2` is constant at `mid`.
      have hmid : ∀ (i : Fin (n.len + 1)), ((nerve SpanShape.{u}).map f.op p.2).obj i = .mid := fun i ↦ by
        have hnoL : ∀ j, p.2.obj j ≠ .left := (spanSimplex_cases p.2).resolve_left h2
        have h1i := h1 i
        have h2i := hnoL (f.toOrderHom i)
        cases hτ : p.2.obj (f.toOrderHom i)
        · exact hτ
        · exact (h2i hτ).elim
        · exact (h1i hτ).elim
      have he0 : spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2) =
          SSet.const deltaOneVertex0 := by
        apply SSet.yonedaEquiv.injective
        rw [spanSimplexToDeltaOne, Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext i
        change (if ((nerve SpanShape.{u}).map f.op p.2).obj i = .mid then (0 : Fin 2) else 1).1 = _
        simp only [hmid i, ↓reduceIte]
        rfl
      have hrg : lift (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2))
            (spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2)) ≫ rGammaNerve =
          SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2) ≫ rcutNerve := by
        rw [he0]
        have hfac : lift (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2))
              (SSet.const deltaOneVertex0) =
            SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2) ≫
              lift (𝟙 deltaOpNerve.{u}) (SSet.const deltaOneVertex0) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
            exact (SSet.comp_const _ _).symm
        rw [hfac, Category.assoc, rGammaNerve_at_zero]
      have hlhs_eq :
          SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
              (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2) ≫ rcutNerve) ≫
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
                (spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2)) ≫ xR_n.1.hom) :
              RModASimplex (pullback.snd q_M inclAssocRM) A n).map) =
          SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u}))
              (lift (SSet.yonedaEquiv.symm (deltaOpNerve.{u}.map f.op p.1.2))
                (spanSimplexToDeltaOne ((nerve SpanShape.{u}).map f.op p.2)) ≫ rGammaNerve) ≫
            (SSet.yonedaEquiv (lift (𝟙 (stdSimplex.obj n : SSet.{u})) (SSet.const deltaOneVertex0) ≫
              xR_n.1.hom) : RModASimplex (pullback.snd q_M inclAssocRM) A n).map) := by
        rw [hrg, he0]
      rw [hlhs_eq, hσ, he]
      exact hright_step (spanSimplexToDeltaOne p.2)
    · exact (h1 fun i ↦ h2 (f.toOrderHom i)).elim
    · rw [hσ, he]; exact hright_step (spanSimplexToDeltaOne p.2)

/-! ### Construction 4.8.4.4 datum and characterization -/

/-- Projection of `diag` to the left vertical edge `(left, 0) → (left, 1)`. -/
noncomputable def spanLeftVertIncl :
    (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const (ComposableArrows.mk₀ SpanShape.left : (nerve SpanShape.{u}) _⦋0⦌))
    (𝟙 (Δ[1] : SSet.{u}))

/-- Projection of `diag` to the right vertical edge `(right, 0) → (right, 1)`. -/
noncomputable def spanRightVertIncl :
    (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const (ComposableArrows.mk₀ SpanShape.right : (nerve SpanShape.{u}) _⦋0⦌))
    (𝟙 (Δ[1] : SSet.{u}))

/-- Inclusion of the bottom row `(·, 1)` into `nerve SpanShape ⊗ Δ[1]`. -/
noncomputable def spanBottomIncl :
    nerve SpanShape.{u} ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 (nerve SpanShape.{u})) (SSet.const deltaOneVertex1)

/-- Inclusion of the top row `(·, 0)` into `nerve SpanShape ⊗ Δ[1]`. -/
noncomputable def spanTopIncl :
    nerve SpanShape.{u} ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 (nerve SpanShape.{u})) (SSet.const deltaOneVertex0)

/-- The edge `mid → left` in `nerve SpanShape`. -/
noncomputable def spanMidToLeftEdge : (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show SpanShape.mid ≤ SpanShape.left from trivial)))

/-- The edge `mid → right` in `nerve SpanShape`. -/
noncomputable def spanMidToRightEdge : (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show SpanShape.mid ≤ SpanShape.right from trivial)))

/-- Left square `Δ[1] ⊗ Δ[1] ⟶ nerve SpanShape ⊗ Δ[1]` sending `(0, 0) ↦ (mid, 0)`,
`(1, 0) ↦ (left, 0)`, `(0, 1) ↦ (mid, 1)`, `(1, 1) ↦ (left, 1)`. -/
noncomputable def leftSquareMap :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  spanMidToLeftEdge ⊗ₘ 𝟙 (Δ[1] : SSet.{u})

/-- Top-right edge `Δ[1] ⟶ nerve SpanShape ⊗ Δ[1]` sending `0 ↦ (mid, 0)` and `1 ↦ (right, 0)`. -/
noncomputable def topRightEdgeMap :
    (Δ[1] : SSet.{u}) ⟶ nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift spanMidToRightEdge (SSet.const deltaOneVertex0)

/-- Restrict a lifted diagram `diag` to the left square at a vertex `p : (X ⊗ N(Δ)^op)_0`. -/
noncomputable def diagLeftSquareAt {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocRM}
    (diag : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      M_tens)
    (p : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ M_tens :=
  lift (SSet.const p) leftSquareMap ≫ diag

/-- Restrict a lifted diagram `diag` to the top-right edge `β : F̄ → F̄_+` at a vertex `p`. -/
noncomputable def diagTopRightEdgeAt {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocRM}
    (diag : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      M_tens)
    (p : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ M_tens :=
  lift (SSet.const p) topRightEdgeMap ≫ diag

/-- Restrict `diag` to the right vertical edge `γ : F̄_+ → F̄'_+`, reassociated as a map
`X ⊗ (N(Δ)^op ⊗ Δ¹) ⟶ ℳ^⊗`. -/
noncomputable def diagRightVertical {M_tens : SSet.{u}} {q_M : M_tens ⟶ rmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocRM}
    (diag : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      M_tens) :
    rModBarTotal q_M A ⊗ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) ⟶ M_tens :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _ ≫ spanRightVertIncl) ≫ diag

/-- Bundled data of HA Construction 4.8.4.4: the lifted diagram `σ̄`, the bottom-row coCartesian
transport `bottomTransport` from `rModBottomSpan`, and the induced map
`Ψ : ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛ ⟶ RMod_A^{A_∞}(ℳ)`. -/
structure RightModTensorMapDatum {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM) where
  /-- Lifted commutative diagram `σ̄ : (X × N(Δ)^op) × (N(SpanShape) × Δ¹) ⟶ ℳ^⊗`. -/
  diag : (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
    M_tens
  /-- `p_C`-coCartesian equivalence natural transformation transporting the canonical `RMod_A(𝒞)`
  bottom span `rModBottomSpan` along `prToCutSpanNerve` to the bottom row of `diag`. -/
  bottomTransport :
    (rModBarTotal q_M A ⊗ deltaOpNerve.{u}) ⊗ (nerve SpanShape.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      pullback q_M inclAssocRM
  /-- Induced functor `Ψ : ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛ ⟶ RMod_A^{A_∞}(ℳ)`. -/
  psi : rModBarTotal q_M A ⟶ (rModMAInfSubcomplex q_M A : SSet.{u})

/-- Predicate asserting that `C : RightModTensorMapDatum` satisfies all clauses (a)–(f) of HA
Construction 4.8.4.4 and that `C.psi` is the functor induced by its right vertical edge `γ`. -/
def IsRightModTensorMapDatum {M_tens : SSet.{u}} (q_M : M_tens ⟶ rmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocRM)
    (C : RightModTensorMapDatum q_M A) : Prop :=
  let X := rModBarTotal q_M A
  let q_X := rModBarProj q_M A
  let p_C := pullback.snd q_M inclAssocRM
  -- 1. `diag` covers the base diagram `σ : (N(Δ)^op × N(Δ)^op) × (N(SpanShape) × Δ¹) ⟶ N(RM^⊗)`.
  C.diag ≫ q_M = ((q_X ⊗ₘ 𝟙 deltaOpNerve.{u}) ⊗ₘ 𝟙 _) ≫ sigmaNerve ∧
  -- 2. Clauses (a)–(b): the left vertical edge `F̄_- → F̄'_-` comes from `ℳ^⊛ × Δ¹ ⟶ ℳ^⊗`.
  (𝟙 (X ⊗ deltaOpNerve.{u}) ⊗ₘ spanLeftVertIncl) ≫ C.diag =
    (fst X deltaOpNerve.{u} ▷ (Δ[1] : SSet.{u})) ≫
      (pullback.fst (rCircToCCircVia q_M (𝟙 _) (Category.id_comp _))
        (mCircToCCircVia (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A)) ▷
          (Δ[1] : SSet.{u})) ≫
      rCircEval q_M ∧
  -- 3. Clauses (c) and (e): the bottom row `(F̄'_- ← F̄' → F̄'_+)` is the `p_C`-coCartesian transport
  --    of `rModBottomSpan` along `prToCutSpanNerve`, normalized to the identity at `(left, [0])`
  --    and strictly equal to `prToCutRightNerve ≫ A` at `right`.
  (𝟙 (X ⊗ deltaOpNerve.{u}) ⊗ₘ spanTopIncl) ≫ C.bottomTransport = rModBottomSpan q_M A ∧
  (𝟙 (X ⊗ deltaOpNerve.{u}) ⊗ₘ spanBottomIncl) ≫ C.bottomTransport ≫ pullback.fst q_M inclAssocRM =
    (𝟙 (X ⊗ deltaOpNerve.{u}) ⊗ₘ spanBottomIncl) ≫ C.diag ∧
  C.bottomTransport ≫ p_C = ((q_X ⊗ₘ 𝟙 deltaOpNerve.{u}) ⊗ₘ 𝟙 _) ≫ prToCutSpanNerve ∧
  (∀ (p : (X ⊗ deltaOpNerve.{u}) _⦋0⦌) (s : (nerve SpanShape.{u}) _⦋0⦌),
    HigherToposTheory.IsCocartesianEdge p_C
      (lift (SSet.const p) (lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u}))) ≫ C.bottomTransport)) ∧
  (lift (lift (fst X (Δ[1] : SSet.{u})) (SSet.const (deltaOpVertex 0)))
      (snd X (Δ[1] : SSet.{u}) ≫ spanLeftVertIncl) ≫ C.bottomTransport =
    fst X (Δ[1] : SSet.{u}) ≫
      pullback.fst (rCircToCCircVia q_M (𝟙 _) (Category.id_comp _))
        (mCircToCCircVia (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A)) ≫
      rCircAtOne q_M) ∧
  ((𝟙 (X ⊗ deltaOpNerve.{u}) ⊗ₘ spanRightVertIncl) ≫ C.bottomTransport =
    ((q_X ⊗ₘ 𝟙 deltaOpNerve.{u}) ▷ (Δ[1] : SSet.{u})) ≫ prToCutRightNerve ≫ A) ∧
  -- 4. Clause (d): for every object of `X × N(Δ)^op`, the left square is a `q_M`-limit square.
  (∀ p : (X ⊗ deltaOpNerve.{u}) _⦋0⦌,
    IsRelativeLimitDiagram q_M (horn22LeftConeIsoSquare.hom ≫ diagLeftSquareAt C.diag p)) ∧
  -- 5. Clause (f): for every object of `X × N(Δ)^op`, `β : F̄ → F̄_+` is `q_M`-coCartesian.
  (∀ p : (X ⊗ deltaOpNerve.{u}) _⦋0⦌,
    HigherToposTheory.IsCocartesianEdge q_M (diagTopRightEdgeAt C.diag p)) ∧
  -- 6. `C.psi` is the functor `X ⟶ RMod_A^{A_∞}(ℳ)` curried from the right vertical edge `γ`.
  (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
    ((C.psi ≫ (rModMAInfSubcomplex q_M A).ι).app n x).hom =
      (SSet.yonedaEquiv.symm x ▷ (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))) ≫
        diagRightVertical C.diag)

end Ch04S08S04I006Helpers

namespace HASpec

open Ch04S08S04I006Helpers

/-- Higher Algebra, Theorem 4.8.4.6 (September 18, 2017, printed p. 737). Let `𝒦` be a small
collection of simplicial sets which includes `N(Δ)^op`, let `𝒞^⊗` be a monoidal ∞-category, let
`ℳ^⊗ → 𝒞^⊗` be an ∞-category right-tensored over `𝒞`, and let `A ∈ Alg(𝒞)` be an algebra object
of `𝒞`. Suppose that the ∞-categories `𝒞` and `ℳ` admit `𝒦`-indexed colimits, and the tensor
product functors `𝒞 × 𝒞 → 𝒞` and `ℳ × 𝒞 → ℳ` preserve `𝒦`-indexed colimits separately in each
variable. Then the construction of Construction 4.8.4.4 and Remark 4.8.4.5 yields an equivalence of
∞-categories `ℳ ⊗_𝒞 RMod_A(𝒞) → RMod_A(ℳ)`, where the tensor product is taken in `Cat_∞(𝒦)`.

The pair `(𝒞^⊗, ℳ)` is encoded by a coCartesian fibration of ∞-operads `q_M : M_tens ⟶ N(RM^⊗)`
(HA Definition 4.2.1.19 and Remark 4.2.1.36), with `𝒞^⊗ := M_tens ×_{N(RM^⊗)} N(Assoc^⊗)`. The
relative tensor product `ℳ ⊗_𝒞 RMod_A(𝒞)` in `Cat_∞(𝒦)` and its universal map
`μ : ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛ ⟶ ℳ ⊗_𝒞 RMod_A(𝒞)` are characterized by `IsBarComparisonDatum`
(from HA Lemma 4.8.4.3), and the functor `Ψ : ℳ^⊛ ×_{𝒞^⊛} RMod_A(𝒞)^⊛ ⟶ RMod_A^{A_∞}(ℳ)` is
characterized by `IsRightModTensorMapDatum` (HA Construction 4.8.4.4). Both non-vacuous existence
of the Bar comparison and Construction 4.8.4.4 data, existence of the induced `𝒦`-colimit-preserving
functor `Φ : ℳ ⊗_𝒞 RMod_A(𝒞) ⟶ RMod_A(ℳ)` compatible with `Ψ` under `RMod_A(ℳ) → RMod_A^{A_∞}(ℳ)`,
and the assertion that every such `Φ` is a categorical equivalence are stated. -/
def relativeTensorWithRightModules : Prop :=
  ∀ (I : Type u) (K : I → SSet.{u}),
    let 𝒦 : ObjectProperty SSet.{u} := fun S ↦ ∃ i, S = K i
    𝒦 deltaOpNerve.{u} →
    ∀ (M_tens : SSet.{u}) [M_tens.Quasicategory] (q_M : M_tens ⟶ rmNerve.{u}),
      IsOperadCocartesianFibration rmNerveProj q_M →
      let C_tens : SSet.{u} := pullback q_M inclAssocRM
      let p_C : C_tens ⟶ assocNerve.{u} := pullback.snd q_M inclAssocRM
      let C : SSet.{u} := strictFiber p_C (ComposableArrows.mk₀ (AssocOperators.of (FinitePointed.obj 1)))
      let M : SSet.{u} := strictFiber q_M (ComposableArrows.mk₀ RMOperators.modObj)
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
      AdmitsColimitsIndexedBy 𝒦 C →
      AdmitsColimitsIndexedBy 𝒦 M →
      (∀ T_C : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ⟶ C,
        IsTensorFunctor p_C cProjEdges cMulEdge T_C →
        PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_C)) →
      (∀ T_M : (∏ᶜ fun i : ULift.{u} (Fin 2) ↦
          strictFiber q_M (ComposableArrows.mk₀ (rmActTarget i))) ⟶ M,
        IsTensorFunctor q_M rProjEdges rMulEdge T_M →
        PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_M)) →
      ∀ (A : assocNerve.{u} ⟶ C_tens),
        A ≫ p_C = 𝟙 assocNerve.{u} →
        IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A →
        (∃ D : BarComparisonDatum 𝒦 q_M (𝟙 C_tens) (Category.id_comp p_C)
            (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A),
          IsBarComparisonDatum 𝒦 q_M (𝟙 C_tens) (Category.id_comp p_C)
            (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A) D) ∧
        (∃ C : RightModTensorMapDatum q_M A, IsRightModTensorMapDatum q_M A C) ∧
        (∀ D : BarComparisonDatum 𝒦 q_M (𝟙 C_tens) (Category.id_comp p_C)
            (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A),
          IsBarComparisonDatum 𝒦 q_M (𝟙 C_tens) (Category.id_comp p_C)
            (rModAProj p_C A) (rModAPiA p_C A) (rModAPiA_comp p_C A) D →
          ∀ C : RightModTensorMapDatum q_M A,
            IsRightModTensorMapDatum q_M A C →
            (∃ Φ : D.tensorObj.1 ⟶ (rModMSubcomplex q_M A : SSet.{u}),
              PreservesColimitsIndexedBy 𝒦 Φ ∧
              AreHomotopic (D.mu ≫ Φ ≫ rModMToAInf q_M A) C.psi ∧
              IsCategoricalEquivalence Φ) ∧
            (∀ Φ : D.tensorObj.1 ⟶ (rModMSubcomplex q_M A : SSet.{u}),
              PreservesColimitsIndexedBy 𝒦 Φ →
              AreHomotopic (D.mu ≫ Φ ≫ rModMToAInf q_M A) C.psi →
              IsCategoricalEquivalence Φ))

end HASpec
