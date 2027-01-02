module

public import HigherAlgebra.Operad.NormMappingSpaces.NormSections
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherAlgebra.Operad.Corolla.Basic
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Corolla.MapExtensions
import HigherAlgebra.Operad.RelativeAlgebraRestriction
import HigherAlgebra.Operad.OperadFibrationPullback
import HigherAlgebra.Quasicategory.IdentityFibration
import HigherAlgebra.Quasicategory.SectionSpaceFibers
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Sections over an active edge in a norm

Let `p : C ⟶ O` be a coCartesian fibration of ∞-operads, let `qE : E ⟶ O` and `q : D ⟶ S` be
fibrations of ∞-operads, let `u : C ⟶ S` be a map of ∞-operads, and let `β : E ×_O C ⟶ D` be a map
over `S`. For a map `f : A ⟶ O`, `β` gives a map `normMap` from the sections of `E` along `f` to the
sections of `D` along the map from the base change `A ×_O C` to `S`. Suppose that `normMap` is an
equivalence on algebras for all maps of ∞-operads `f`. For `u = 𝟙 C` this is the norm property of
`E`; for `u = p` it is the norm property for `C ×_O D` in place of `D` (`exists_normAlgebras`).

An active edge over `N ⟶ ⟨1⟩` extends to a map from the corolla operad. Algebras over the corolla
are given by a section over the active edge and an algebra over the input colors that agree at the
source. So we can compare sections over the active edge of `E` and of `D`
(`exists_normCorollaComparison`). We deduce that `normMap` is an equivalence on the sections over an
active edge with fixed values at the endpoints (`categoricalEquivalences_normMap_fiber`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherAlgebra.Operad.Corolla
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.NormMappingSpaces

variable {O C D E S A B : SSet.{u}} {p : C ⟶ O} {u : C ⟶ S} {q : D ⟶ S} {qE : E ⟶ O}

section Shapes

variable {k : B ⟶ A} {f : A ⟶ O} {f' : B ⟶ O}

/-- Maps between base changes are compatible with composition. -/
private theorem baseChangeMap_comp (p : C ⟶ O) {B' : SSet.{u}} {k' : B' ⟶ B} {l : B' ⟶ A}
    {f'' : B' ⟶ O} (hk : k' ≫ k = l) (h : k ≫ f = f') (h' : k' ≫ f' = f'') (h'' : l ≫ f = f'') :
    baseChangeMap h' p ≫ baseChangeMap h p = baseChangeMap h'' p := by
  subst hk
  apply pullback.hom_ext <;> simp

/-- The map from sections of `E` along `f` to sections of `D` along the base change of `C`. -/
noncomputable abbrev normMap {β : pullback qE p ⟶ D} (hβ : β ≫ q = pullback.snd qE p ≫ u)
    (f : A ⟶ O) : sectionSpace qE f ⟶ sectionSpace q (pullback.snd f p ≫ u) :=
  normSections hβ pullback.condition rfl rfl

/-- `normMap` commutes with restriction. -/
theorem restrictTo_normMap {β : pullback qE p ⟶ D} (hβ : β ≫ q = pullback.snd qE p ≫ u)
    (h : k ≫ f = f') : sectionSpaceRestrictTo qE k h ≫ normMap hβ f' =
      normMap hβ f ≫ sectionSpaceRestrictTo q (baseChangeMap (r := k) h p)
        (baseChangeMap_snd_assoc h p u) :=
  sectionSpaceRestrictTo_normSections hβ _ _ _ _ _ _ (pullback.lift_fst _ _ _) _
    (pullback.lift_snd _ _ _) _

end Shapes

private theorem hom_eq_const (y : (Δ[0] : SSet.{u}) ⟶ O) :
    y = SSet.const (y.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
  (congrArg (· ≫ y) (stdSimplex.isTerminalObj₀.hom_ext (𝟙 _) (SSet.const _))).trans
    (SSet.const_comp _ _)

variable [O.Quasicategory] [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {β : pullback qE p ⟶ D}

/-- The base change of a coCartesian fibration of ∞-operads along a map of ∞-operads. -/
private theorem baseChange_operad (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) [A.Quasicategory] {f : A ⟶ O} {a : A ⟶ FinitePointed.nerve.{u}}
    (hA : IsInfinityOperad a) (hf : IsOperadMap a r f) :
    ∃ _ : (pullback f p).Quasicategory, IsCocartesianFibration (pullback.fst f p) ∧
      IsInfinityOperad (pullback.fst f p ≫ a) ∧
      IsOperadMap (pullback.fst f p ≫ a) (p ≫ r) (pullback.snd f p) := by
  have sq := IsPullback.of_hasPullback f p
  obtain rfl := hf.1
  have hp' := hO.1.isOperadFibration_of_isCocartesianFibration hp
  obtain ⟨h, h₁, h₂, h₃⟩ := isOperadFibration_of_isPullback sq.flip hO hA hf hC hp'
  exact ⟨h, HigherToposTheory.isCocartesianFibration_of_isPullback sq.flip hp, h₁,
    sq.flip.w_assoc r, fun e he ↦ ((h₃ e).1 he).1⟩

omit [E.Quasicategory] in
/-- The defining property of a norm of the base change `C ×_O D`, in terms of algebras in `D` over
`O`. -/
theorem exists_normAlgebras {q : D ⟶ O} (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) {α : pullback qE p ⟶ pullback p q}
    (hα : α ≫ pullback.fst p q = pullback.snd qE p)
    (hβ : (α ≫ pullback.snd p q) ≫ q = pullback.snd qE p ≫ p) [A.Quasicategory] {f : A ⟶ O}
    (hA : IsInfinityOperad (f ≫ r)) (hf : IsOperadMap (f ≫ r) r f)
    (h : ∃ Φ : (relativeAlgebraSubcomplex r f qE : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p) (pullback.fst p q) : SSet.{u}),
      Φ ≫ (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p) (pullback.fst p q)).ι =
        (relativeAlgebraSubcomplex r f qE).ι ≫ normComparison p (pullback.fst p q) qE α hα f ∧
      categoricalEquivalences Φ) :
    ∃ Φ : (relativeAlgebraSubcomplex r f qE : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q : SSet.{u}),
      Φ ≫ (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q).ι =
        (relativeAlgebraSubcomplex r f qE).ι ≫ normMap hβ f ∧ categoricalEquivalences Φ := by
  obtain ⟨Φ, hΦ, e⟩ := h
  obtain ⟨J, _, hJ⟩ := exists_sectionSpace_isIso_of_isPullback
    (IsPullback.of_hasPullback p q).flip (a' := pullback.snd f p) rfl
  obtain ⟨_, -, -, hsnd⟩ := baseChange_operad hO hp hC hA hf
  obtain ⟨_, -, -, hInert⟩ := isOperadFibration_of_isPullback
    (IsPullback.of_hasPullback p q).flip hO hC
    (hO.1.isOperadFibration_of_isCocartesianFibration hp).1 hD hq
  obtain ⟨l, _, hl⟩ : ∃ l : (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p)
        (pullback.fst p q) : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q : SSet.{u}), IsIso l ∧
      l ≫ (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q).ι =
        (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p) (pullback.fst p q)).ι ≫ J :=
    exists_mapsOverSubcomplex_isIso J fun g x ↦ by
      have h₁ : sectionAt (g ≫ J) x = sectionAt g x ≫ pullback.snd p q := by
        rw [sectionAt, hJ, Category.assoc]
      have h₂ := sectionAt_comp g x
      have h₃ := sectionAt_comp (g ≫ J) x
      generalize sectionAt g x = F at *
      generalize sectionAt (g ≫ J) x = G at *
      rw [Category.assoc]
      refine and_congr (iff_of_true (by rw [reassoc_of% h₂]) (by rw [reassoc_of% h₃]))
        (forall₂_congr fun e he ↦ ?_)
      rw [hInert, Category.assoc, Category.assoc, h₂, ← h₁]
      exact and_iff_left (hsnd.2 e (by rwa [← pullback.condition_assoc] at he))
  refine ⟨Φ ≫ l, ?_, categoricalEquivalences.comp_mem _ _ e (MorphismProperty.of_isIso _ _)⟩
  have : normComparison p (pullback.fst p q) qE α hα f ≫ J = normMap hβ f := by
    apply sectionSpace_hom_ext
    change _ = (sectionSpaceHomEquiv q _ (sectionSpace qE f) _).val
    rw [hJ, normMap, normSections, Equiv.apply_symm_apply]
    simp only [normComparison, overMappingSpaceHomEquiv_eq]
    exact (congrArg (fun f ↦ Subtype.val f ≫ _) (Equiv.apply_symm_apply _ _)).trans
      (Category.assoc _ _ _)
  rw [← this, Category.assoc, hl, reassoc_of% hΦ]

omit [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] [O.Quasicategory] in
/-- If algebras over `A` are determined by their restrictions along `k : B ⟶ A`, then the norm
property for `A` passes to sections over `B`. -/
private theorem categoricalEquivalences_normMap_of_restriction
    {hβ : β ≫ q = pullback.snd qE p ≫ u} {s : S ⟶ FinitePointed.nerve.{u}} {f : A ⟶ O}
    (hN : ∃ Φ : (relativeAlgebraSubcomplex r f qE : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s (pullback.snd f p ≫ u) q : SSet.{u}),
      Φ ≫ (relativeAlgebraSubcomplex s (pullback.snd f p ≫ u) q).ι =
        (relativeAlgebraSubcomplex r f qE).ι ≫ normMap hβ f ∧ categoricalEquivalences Φ)
    {k : B ⟶ A} {f' : B ⟶ O} (h : k ≫ f = f')
    (h₁ : categoricalEquivalences
      ((relativeAlgebraSubcomplex r f qE).ι ≫ sectionSpaceRestrictTo qE k h))
    (h₂ : categoricalEquivalences ((relativeAlgebraSubcomplex s (pullback.snd f p ≫ u) q).ι ≫
      sectionSpaceRestrictTo q (baseChangeMap (r := k) h p) (baseChangeMap_snd_assoc h p u))) :
    categoricalEquivalences (normMap hβ f') := by
  obtain ⟨Φ, hΦ, e⟩ := hN
  refine categoricalEquivalences.of_precomp _ _ h₁ ?_
  rw [Category.assoc, restrictTo_normMap, ← reassoc_of% hΦ]
  exact categoricalEquivalences.comp_mem _ _ e h₂

variable [S.Quasicategory] {s : S ⟶ FinitePointed.nerve.{u}}
  {hβ : β ≫ q = pullback.snd qE p ≫ u} (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
  (hC : IsInfinityOperad (p ≫ r)) (hS : IsInfinityOperad s) (hu : IsOperadMap (p ≫ r) s u)
  (hD : IsInfinityOperad (q ≫ s)) (hq : IsOperadFibration (q ≫ s) s q)
  (hE : IsInfinityOperad (qE ≫ r)) (hqE : IsOperadFibration (qE ≫ r) r qE)
  (hN : ∀ {A : SSet.{u}} [A.Quasicategory] (f : A ⟶ O), IsInfinityOperad (f ≫ r) →
    IsOperadMap (f ≫ r) r f → ∃ Φ : (relativeAlgebraSubcomplex r f qE : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s (pullback.snd f p ≫ u) q : SSet.{u}),
      Φ ≫ (relativeAlgebraSubcomplex s (pullback.snd f p ≫ u) q).ι =
        (relativeAlgebraSubcomplex r f qE).ι ≫ normMap hβ f ∧ categoricalEquivalences Φ)
include hO hp hC hS hu hD hq hE hqE hN

private theorem categoricalEquivalences_normMap_unary {y : (Δ[0] : SSet.{u}) ⟶ O}
    (hy : y ≫ r = SSet.const (nerveVertex (FinitePointed.obj 1))) :
    categoricalEquivalences (normMap hβ y) := by
  have hT : IsInfinityOperad (𝟙 _ ≫ trivialOperad.{u}) := by
    rw [Category.id_comp]
    exact isInfinityOperad_inert
  obtain ⟨g, hg, h⟩ := exists_trivialOperadMap hO
    (x := (y.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    ((ConcreteCategory.congr_hom (congr_app hy _) _).trans (ComposableArrows.ext₀ rfl))
  have h : SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩) ≫ g = y :=
    h.trans (hom_eq_const y).symm
  obtain ⟨_, hQ, hQ', hQu⟩ := baseChange_operad hO hp hC isInfinityOperad_inert hg
  exact categoricalEquivalences_normMap_of_restriction
    (hN g (hg.1.symm ▸ isInfinityOperad_inert) (hg.1.symm ▸ hg)) h
    (categoricalEquivalences_restrictTo_unary hO hT (by rwa [Category.id_comp]) hE hqE
      IsPullback.of_id_snd h)
    (categoricalEquivalences_restrictTo_unary hS hQ' (hQu.comp hu) hD hq
      (isPullback_baseChangeMap h p).flip _)

/-- Let `φ` be an active edge over `N ⟶ ⟨1⟩`, and let `F` be a map of ∞-operads from the input
colors of the corolla whose value at the source is the source of `φ`. Consider the fiber product of
the sections of `E` over `φ` and the algebras in `E` over `F`, over the sections at the source, and
the same fiber product for `D` and the base changes of `C`. Up to trivial Kan fibrations `A` and
`A'` onto them, `normMap` induces an equivalence `a` between these fiber products. -/
theorem exists_normCorollaComparison {φ : (Δ[1] : SSet.{u}) ⟶ O} {N : FinitePointed.{u}}
    (hφ : φ ≫ r = activeEdge N ≫ corollaProj N) {F : inputNerve N ⟶ O}
    (hF : IsOperadMap (inputProj N) r F)
    (hFφ : SSet.const (nerveVertex (allInputsObj N)) ≫ F = stdSimplex.δ 1 ≫ φ) :
    ∃ (A A' : SSet.{u}) (l : A ⟶ sectionSpace qE φ)
      (l₀ : A ⟶ (relativeAlgebraSubcomplex r F qE : SSet.{u}))
      (k : A' ⟶ sectionSpace q (pullback.snd φ p ≫ u))
      (k₀ : A' ⟶ (relativeAlgebraSubcomplex s (pullback.snd F p ≫ u) q : SSet.{u})) (a : A ⟶ A')
      (a₀ : (relativeAlgebraSubcomplex r F qE : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s (pullback.snd F p ≫ u) q : SSet.{u}))
      (w : l ≫ sectionSpaceRestrictTo qE (stdSimplex.δ 1) rfl =
        l₀ ≫ (relativeAlgebraSubcomplex r F qE).ι ≫ sectionSpaceRestrictTo qE _ hFφ)
      (w' : k ≫ sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 1) rfl p)
        (baseChangeMap_snd_assoc rfl p u) =
          k₀ ≫ (relativeAlgebraSubcomplex s (pullback.snd F p ≫ u) q).ι ≫
            sectionSpaceRestrictTo q (baseChangeMap hFφ p) (baseChangeMap_snd_assoc hFφ p u)),
      trivialKanFibrations (pullback.lift l l₀ w) ∧ trivialKanFibrations (pullback.lift k k₀ w') ∧
      a ≫ k = l ≫ normMap hβ φ ∧ a ≫ k₀ = l₀ ≫ a₀ ∧
      a₀ ≫ (relativeAlgebraSubcomplex s (pullback.snd F p ≫ u) q).ι =
        (relativeAlgebraSubcomplex r F qE).ι ≫ normMap hβ F ∧
      categoricalEquivalences a ∧ categoricalEquivalences a₀ := by
  obtain ⟨f, hf, rfl, rfl⟩ := exists_corollaOperadMap hO hφ hF hFφ
  have hin : (SSet.const (nerveVertex (allInputsObj N)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ inputIncl N =
      SSet.const (nerveVertex (sourceObj N)) :=
    (SSet.const_comp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
  have hT := isInfinityOperad_corollaProj N
  obtain ⟨_, hQ, hQ', hQu⟩ := baseChange_operad hO hp hC hT hf
  obtain ⟨l₀, w, hl₀, hl⟩ := exists_trivialKanFibrations_corolla (d := 𝟙 (corollaNerve N))
    (isCocartesianFibration_id _) hO (by rwa [Category.id_comp]) (by rwa [Category.id_comp]) hE hqE
    (IsPullback.of_id_fst (f := activeEdge N)) (IsPullback.of_id_fst (f := inputIncl N))
    (IsPullback.of_id_fst (f := SSet.const (nerveVertex (sourceObj N)))) (δ_one_activeEdge N)
    (by simp) hin rfl rfl rfl hFφ
  obtain ⟨k₀, w', hk₀, hk⟩ := exists_trivialKanFibrations_corolla hQ hS hQ' (hQu.comp hu) hD hq
    (isPullback_baseChangeMap (rfl : activeEdge N ≫ f = _) p)
    (isPullback_baseChangeMap (rfl : inputIncl N ≫ f = _) p)
    (isPullback_baseChangeMap (show SSet.const (nerveVertex (sourceObj N)) ≫ f =
      stdSimplex.δ 1 ≫ activeEdge N ≫ f by rw [reassoc_of% δ_one_activeEdge]) p)
    (jε := baseChangeMap (r := stdSimplex.δ 1) rfl p)
    (baseChangeMap_comp p (δ_one_activeEdge N) _ _ _) (pullback.lift_fst _ _ _)
    (j₀ := baseChangeMap (r := SSet.const (nerveVertex (allInputsObj N))) hFφ p)
    (baseChangeMap_comp p hin _ _ _)
    (baseChangeMap_snd_assoc rfl p u) (baseChangeMap_snd_assoc rfl p u)
    (baseChangeMap_snd_assoc rfl p u) (baseChangeMap_snd_assoc hFφ p u)
  obtain ⟨Φ, hΦ, e⟩ := hN f (hf.1.symm ▸ hT) (hf.1.symm ▸ hf)
  obtain ⟨Φ₀, hΦ₀, e₀⟩ := hN (inputIncl N ≫ f) (hF.1.symm ▸ isInfinityOperad_inputProj N)
    (hF.1.symm ▸ hF)
  refine ⟨_, _, _, l₀, _, k₀, Φ, Φ₀, w, w', hl, hk, ?_, ?_, hΦ₀, e, e₀⟩
  · rw [reassoc_of% hΦ, Category.assoc, restrictTo_normMap]
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hk₀, reassoc_of% hΦ, Category.assoc, hΦ₀,
      reassoc_of% hl₀, restrictTo_normMap]

/-- Let `φ` be an active edge over `N ⟶ ⟨1⟩`. The norm property gives an equivalence between the
sections over `φ` with fixed values at the endpoints. -/
theorem categoricalEquivalences_normMap_fiber {φ : (Δ[1] : SSet.{u}) ⟶ O} {N : FinitePointed.{u}}
    (hφ : φ ≫ r = activeEdge N ≫ corollaProj N)
    {x : (Δ[0] : SSet.{u}) ⟶ sectionSpace qE (stdSimplex.δ 1 ≫ φ)}
    {y : (Δ[0] : SSet.{u}) ⟶ sectionSpace qE (stdSimplex.δ 0 ≫ φ)} {T T' : SSet.{u}}
    {i : T ⟶ sectionSpace qE φ} {t : T ⟶ Δ[0]}
    (sq : IsPullback i t (lift (sectionSpaceRestrictTo qE (stdSimplex.δ 1) rfl)
      (sectionSpaceRestrictTo qE (stdSimplex.δ 0) rfl)) (lift x y))
    {i' : T' ⟶ sectionSpace q (pullback.snd φ p ≫ u)} {t' : T' ⟶ Δ[0]}
    (sq' : IsPullback i' t' (lift
      (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 1) rfl p)
        (baseChangeMap_snd_assoc rfl p u))
      (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 0) rfl p)
        (baseChangeMap_snd_assoc rfl p u)))
      (lift (x ≫ normMap hβ _) (y ≫ normMap hβ _)))
    {m : T ⟶ T'} (hm : m ≫ i' = i ≫ normMap hβ φ) : categoricalEquivalences m := by
  have hδ (j : Fin 2) : stdSimplex.δ.{u} j = SSet.const (stdSimplex.obj₀Equiv.symm j.rev) := by
    fin_cases j
    exacts [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  have hπ (j : Fin 2) : baseChangeMap (r := stdSimplex.δ j) rfl p ≫ pullback.fst φ p =
      SSet.const (stdSimplex.obj₀Equiv.symm j.rev) := by
    rw [baseChangeMap_fst, hδ, SSet.comp_const]
  have hm' (j : Fin 2) : Mono (stdSimplex.δ.{u} j) := stdSimplex.isTerminalObj₀.mono_from _
  have hm'' (j : Fin 2) : Mono (baseChangeMap (r := stdSimplex.δ j) (q := φ) rfl p) :=
    (MorphismProperty.monomorphisms _).of_isPullback (isPullback_baseChangeMap rfl p) (hm' j)
  have hs := categoricalFibrations_lift_sectionSpaceRestrictTo (stdSimplex.δ 1) (stdSimplex.δ 0)
    (π := 𝟙 _) (hδ 1) (hδ 0)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations qE).1 hqE.2)
    (b := φ) rfl rfl
  have hσ := categoricalFibrations_lift_sectionSpaceRestrictTo
    (baseChangeMap (r := stdSimplex.δ 1) rfl p)
      (baseChangeMap (r := stdSimplex.δ 0) rfl p) (hπ 1) (hπ 0)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2)
    (baseChangeMap_snd_assoc rfl p u) (baseChangeMap_snd_assoc rfl p u)
  have : InnerFibration qE := SimplicialMap.IsCategoricalFibration.innerFibration hqE.2
  have : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have {P : SSet.{u}} (b : P ⟶ O) : (sectionSpace qE b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have {P : SSet.{u}} (b : P ⟶ S) : (sectionSpace q b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have ey : categoricalEquivalences (normMap hβ (stdSimplex.δ 0 ≫ φ)) :=
    categoricalEquivalences_normMap_unary hO hp hC hS hu hD hq hE hqE hN (by
      rw [Category.assoc, hφ, reassoc_of% δ_zero_activeEdge, SSet.const_comp]
      exact congrArg _ (ComposableArrows.ext₀ rfl))
  obtain ⟨G, hxG⟩ : ∃ G, sectionAt x (stdSimplex.obj₀Equiv.symm 0) = G := ⟨_, rfl⟩
  have hG : G ≫ qE = stdSimplex.δ 1 ≫ φ := hxG ▸ sectionAt_comp _ _
  obtain ⟨F₀, hF₀, h₀⟩ := exists_inputOperadMap hE (N := N)
    (x := G.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (by
      have h := hG =≫ r
      rw [Category.assoc, Category.assoc, hφ, reassoc_of% δ_one_activeEdge, SSet.const_comp] at h
      exact (ConcreteCategory.congr_hom (congr_app h _) _).trans (ComposableArrows.ext₀ rfl))
  have h₀ : SSet.const (nerveVertex (allInputsObj N)) ≫ F₀ = G := h₀.trans (hom_eq_const G).symm
  have hF₀' := hF₀.comp hqE.1
  have hF : SSet.const (nerveVertex (allInputsObj N)) ≫ F₀ ≫ qE = stdSimplex.δ 1 ≫ φ := by
    rw [reassoc_of% h₀, hG]
  obtain ⟨A, A', l, l₀, k, k₀, a, a₀, w, w', hl, hk, h₁, h₂, h₃, e, e₀⟩ :=
    exists_normCorollaComparison hO hp hC hS hu hD hq hE hqE hN hφ hF₀' hF
  obtain ⟨x', hx'⟩ := exists_relativeAlgebra_sectionAt_eq (s := r) (q := qE) (F := F₀) rfl
    (by rwa [hF₀'.1])
  have hxx : x' ≫ (relativeAlgebraSubcomplex r (F₀ ≫ qE) qE).ι ≫
      sectionSpaceRestrictTo qE _ hF = x := by
    refine sectionSpace_hom_ext_of_sectionAt
      ((sectionAt_restrictTo _ _ (x' ≫ Subcomplex.ι _) _).trans ?_)
    rw [hx', h₀, hxG]
  have := hqE.quasicategory_relativeAlgebraSubcomplex (α := F₀ ≫ qE)
  have := hq.quasicategory_relativeAlgebraSubcomplex (α := pullback.snd (F₀ ≫ qE) p ≫ u)
  exact categoricalEquivalences_fiber_of_corner hs hl hσ hk (c := normMap hβ _) (a := a)
    (a₀ := a₀) (c₁ := normMap hβ _) (restrictTo_normMap hβ rfl).symm h₁ h₂ e e₀ ey x' y
    (by rwa [hxx]) (by
      rwa [reassoc_of% h₃, ← restrictTo_normMap, reassoc_of% hxx]) hm

end HigherAlgebra.Operad.NormMappingSpaces
