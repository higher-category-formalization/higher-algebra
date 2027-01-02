module

public import HigherAlgebra.Operad.NormMappingSpaces.NormComparison
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherAlgebra.Operad.Corolla.MapExtensions
import HigherAlgebra.Operad.Corolla.SourceValue
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.HomotopyPullbackCorner
import HigherAlgebra.Quasicategory.MapsOverSections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# A homotopy pullback square for active edges in a norm

Let `p : C ⟶ O` be a coCartesian fibration of ∞-operads, let `qC : Ct ⟶ C` and `qO : Ot ⟶ O` be
fibrations of ∞-operads, and let `α : Ot ×_O C ⟶ Ct` exhibit `Ot` as a norm of `Ct`. For an active
edge `φ` of `O` from `X` to an object over `⟨1⟩`, we show that the sections of `Ot` over `φ` are the
homotopy pullback of the fiber `Ot_X` and the sections of `Ct` over the base change of `φ`, over the
sections of `Ct_X ⟶ C_X` (`exists_isJoyalHomotopyPullback_normComparison`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad.Corolla
  HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.NormMappingSpaces

variable {O C Ct Ot A : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O} {qC : Ct ⟶ C}
  {qO : Ot ⟶ O} {α : pullback qO p ⟶ Ct}

private theorem normComparison_eq_normMap (hα : α ≫ qC = pullback.snd qO p)
    (hα' : α ≫ qC = pullback.snd qO p ≫ 𝟙 C) (f : A ⟶ O) :
    normComparison p qC qO α hα f = normMap hα' f := by
  simp only [normMap, normSections, normComparison, overMappingSpaceHomEquiv_eq]
  rfl

/-- Let `X` be the source of `φ`. The sections of `Ct` over the base change of `C` to the source of
`φ` are the sections of the map of fibers `qX : Ct_X ⟶ C_X`. Under this isomorphism `bot` is
restriction to the source, and `right` is the norm comparison map. -/
private theorem exists_fiberSections {φ : (Δ[1] : SSet.{u}) ⟶ O} {X : O _⦋0⦌}
    (hX : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ φ = (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))
    (hα : α ≫ qC = pullback.snd qO p ≫ 𝟙 C)
    {qX : strictFiber (qC ≫ p) X ⟶ strictFiber p X}
    (hqX : qX ≫ pullback.fst _ _ = pullback.fst _ _ ≫ qC)
    {k : strictFiber p X ⟶ pullback φ p}
    (hk₁ : k ≫ pullback.fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hk₂ : k ≫ pullback.snd _ _ = pullback.fst _ _)
    {right : strictFiber qO X ⟶ sectionSpace qX (𝟙 _)} {w}
    (hright : (sectionSpaceHomEquiv qX (𝟙 _) _ right).val ≫ pullback.fst _ _ =
      pullback.lift (snd _ _ ≫ pullback.fst _ _) (fst _ _ ≫ pullback.fst _ _) w ≫ α)
    {bot : sectionSpace qC (pullback.snd φ p ≫ 𝟙 C) ⟶ sectionSpace qX (𝟙 _)}
    (hbot : (sectionSpaceHomEquiv qX (𝟙 _) _ bot).val ≫ pullback.fst _ _ =
      k ▷ _ ≫ (sectionSpaceHomEquiv qC _ _ (𝟙 _)).val)
    (hX' : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ 1 ≫ φ = SSet.const X) :
    ∃ j : sectionSpace qC (pullback.snd (stdSimplex.δ 1 ≫ φ) p ≫ 𝟙 C) ⟶ sectionSpace qX (𝟙 _),
      IsIso j ∧ sectionSpaceRestrictTo qC (baseChangeMap (r := stdSimplex.δ 1) rfl p)
        (baseChangeMap_snd_assoc rfl p (𝟙 C)) ≫ j = bot ∧
      normMap hα (stdSimplex.δ 1 ≫ φ) ≫ j =
        sectionSpaceEval qO _ (stdSimplex.obj₀Equiv.symm 0) hX' ≫ right := by
  have hφ : stdSimplex.δ 1 ≫ φ = SSet.const X := by
    rw [stdSimplex.δ_one_eq_const, hX]
  let i : strictFiber p X ⟶ pullback (stdSimplex.δ 1 ≫ φ) p :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _) (by rw [hφ, pullback.condition])
  have : IsIso i := ⟨pullback.lift (pullback.snd _ _) (pullback.fst _ _)
    (pullback.condition.symm.trans (congrArg (_ ≫ ·) hφ)),
    pullback.hom_ext (by simp [i]) (by simp [i]), pullback.hom_ext (by simp [i]) (by simp [i])⟩
  have sq : IsPullback (pullback.fst (qC ≫ p) (SSet.const X)) qX qC (pullback.fst p _) := by
    refine IsPullback.of_bot ?_ hqX.symm (IsPullback.of_hasPullback p (SSet.const X))
    rw [stdSimplex.isTerminalObj₀.hom_ext (qX ≫ pullback.snd _ _) (pullback.snd _ _)]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨J, _, hJ⟩ := exists_sectionSpace_isIso_of_isPullback sq (Category.id_comp _)
  have hi : i ≫ pullback.snd _ _ ≫ 𝟙 C = pullback.fst _ _ := by
    rw [Category.comp_id, pullback.lift_snd]
  refine ⟨sectionSpaceRestrictTo qC i hi ≫ inv J, inferInstance, ?_, ?_⟩
  · rw [← Category.assoc, IsIso.comp_inv_eq, sectionSpaceRestrictTo_comp]
    apply sectionSpace_hom_ext
    rw [hJ, hbot, ← Category.id_comp (sectionSpaceRestrictTo _ _ _),
      sectionSpaceHomEquiv_restrictTo]
    congr 2
    refine pullback.hom_ext ?_ ?_
    · rw [hk₁, Category.assoc, baseChangeMap_fst, ← Category.assoc]
      exact (congrArg (_ ≫ ·) stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
    · rw [hk₂, Category.assoc, baseChangeMap_snd, pullback.lift_snd]
  · rw [← Category.assoc, IsIso.comp_inv_eq]
    apply sectionSpace_hom_ext
    rw [hJ, sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_comp_parameter, Category.assoc,
      hright, ← Category.id_comp (normMap _ _), sectionSpaceHomEquiv_normSections,
      normFamily, ← Category.assoc (i ▷ _), ← Category.assoc (_ ◁ _)]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        whiskerLeft_snd_assoc, ← Category.id_comp (sectionSpaceEval qO _ _ hX'), Category.assoc,
        comp_sectionSpaceEval_fst, ← Category.assoc (i ▷ _), ← Category.assoc (snd _ _),
        ← comp_whiskerRight]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        whiskerRight_fst_assoc, whiskerLeft_fst_assoc, pullback.lift_snd]

/-- Let `α : Ot ×_O C ⟶ Ct` exhibit `Ot` as a norm of `Ct` (`hN`), and let `φ` be an active edge of
`O` from `X` to an object over `⟨1⟩`. Then the value at the source `top`, the norm comparison map,
the map `right` given by `α` on the fibers over `X`, and the restriction `bot` to the fiber `C_X`
over the source form a homotopy pullback square. -/
theorem exists_isJoyalHomotopyPullback_normComparison [O.Quasicategory] [C.Quasicategory]
    [Ct.Quasicategory] [Ot.Quasicategory] (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hCt : IsInfinityOperad (qC ≫ p ≫ r))
    (hqC : IsOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC) (hOt : IsInfinityOperad (qO ≫ r))
    (hqO : IsOperadFibration (qO ≫ r) r qO) (hα : α ≫ qC = pullback.snd qO p)
    (hN : ∀ {A : SSet.{u}} [A.Quasicategory] (f : A ⟶ O), IsInfinityOperad (f ≫ r) →
      IsOperadMap (f ≫ r) r f → ∃ Φ : (relativeAlgebraSubcomplex r f qO : SSet.{u}) ⟶
          (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p) qC : SSet.{u}),
        Φ ≫ (relativeAlgebraSubcomplex (p ≫ r) (pullback.snd f p) qC).ι =
          (relativeAlgebraSubcomplex r f qO).ι ≫ normComparison p qC qO α hα f ∧
        categoricalEquivalences Φ)
    {φ : (Δ[1] : SSet.{u}) ⟶ O} {N : FinitePointed.{u}}
    (hφ : φ ≫ r = activeEdge N ≫ corollaProj N) {X : O _⦋0⦌}
    (hX : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ φ = (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))
    {qX : strictFiber (qC ≫ p) X ⟶ strictFiber p X}
    (hqX : qX ≫ pullback.fst _ _ = pullback.fst _ _ ≫ qC)
    {top : sectionSpace qO φ ⟶ strictFiber qO X}
    (htop : top ≫ pullback.fst _ _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (sectionSpaceHomEquiv qO φ _ (𝟙 _)).val)
    {right : strictFiber qO X ⟶ sectionSpace qX (𝟙 _)}
    (hright : ∀ w, (sectionSpaceHomEquiv qX (𝟙 _) _ right).val ≫ pullback.fst _ _ =
      pullback.lift (snd _ _ ≫ pullback.fst _ _) (fst _ _ ≫ pullback.fst _ _) w ≫ α)
    {k : strictFiber p X ⟶ pullback φ p}
    (hk₁ : k ≫ pullback.fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hk₂ : k ≫ pullback.snd _ _ = pullback.fst _ _)
    {bot : sectionSpace qC (pullback.snd φ p) ⟶ sectionSpace qX (𝟙 _)}
    (hbot : (sectionSpaceHomEquiv qX (𝟙 _) _ bot).val ≫ pullback.fst _ _ =
      k ▷ _ ≫ (sectionSpaceHomEquiv qC _ _ (𝟙 _)).val) :
    ∃ sq : CommSq top (normComparison p qC qO α hα φ) right bot, IsJoyalHomotopyPullback sq := by
  have hα' : α ≫ qC = pullback.snd qO p ≫ 𝟙 C := by rw [hα, Category.comp_id]
  have hφX : stdSimplex.δ 1 ≫ φ = SSet.const X := by
    rw [stdSimplex.δ_one_eq_const, hX]
  have hX' : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      stdSimplex.δ 1 ≫ φ = SSet.const X := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 (Δ[0] : SSet.{u})), Category.id_comp,
      hφX]
  -- `bot` is used here as a map from the sections over `pullback.snd φ p ≫ 𝟙 C`. This is the form
  -- of the base in `exists_normCorollaComparison`, and it is `pullback.snd φ p` by definition.
  obtain ⟨j, _, hj, hj'⟩ := exists_fiberSections hX hα' hqX hk₁ hk₂ (hright (by
    rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition, SSet.comp_const,
      SSet.comp_const, SSet.comp_const, SSet.comp_const])) hbot hX'
  have := isIso_sectionSpaceEval qO stdSimplex.isTerminalObj₀ _ _ hX'
  have hXN : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ N := by
    have h : SSet.const (r.app (op ⦋0⦌) X) = (SSet.const ((corollaProj N).app (op ⦋0⦌)
        (nerveVertex (sourceObj N))) : (Δ[0] : SSet.{u}) ⟶ _) := by
      rw [← SSet.const_comp, ← hφX, Category.assoc, hφ, reassoc_of% δ_one_activeEdge,
        SSet.const_comp]
    have h := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨F, hF, hF'⟩ := exists_inputOperadMap hO hXN
  have hFφ := hF'.trans hφX.symm
  obtain ⟨A, A', l, l₀, k', k₀, a, a₀, w, w', hl, hk, h₁, h₂, h₃, e, e₀⟩ :=
    exists_normCorollaComparison (hβ := hα') hO hp hC hC (IsOperadMap.id _) hCt hqC hOt hqO
      (fun f hA hf ↦ by
        rw [← normComparison_eq_normMap hα]
        exact hN f hA hf) hφ hF hFφ
  have := hqO.quasicategory_relativeAlgebraSubcomplex (α := F)
  have := hqC.quasicategory_relativeAlgebraSubcomplex (α := pullback.snd F p ≫ 𝟙 C)
  have iO : InnerFibration qO := SimplicialMap.IsCategoricalFibration.innerFibration hqO.2
  have iC : InnerFibration qC := SimplicialMap.IsCategoricalFibration.innerFibration hqC.2
  have {P : SSet.{u}} (b : P ⟶ O) : (sectionSpace qO b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have {P : SSet.{u}} (b : P ⟶ C) : (sectionSpace qC b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have : (strictFiber qO X).Quasicategory := quasicategory_strictFiber X
  have : (sectionSpace qX (𝟙 _)).Quasicategory := quasicategory_of_iso (asIso j).symm
  have m₁ : Mono (stdSimplex.δ.{u} (1 : Fin 2)) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (baseChangeMap (r := stdSimplex.δ 1) (q := φ) rfl p) :=
    (MorphismProperty.monomorphisms _).of_isPullback (isPullback_baseChangeMap rfl p) m₁
  have hs := categoricalFibrations_sectionSpaceRestrictTo
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations qO).1 hqO.2)
    (stdSimplex.δ 1) (rfl : _ ≫ φ = _)
  have hσ := categoricalFibrations_sectionSpaceRestrictTo
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations qC).1 hqC.2)
    (baseChangeMap (r := stdSimplex.δ 1) (q := φ) rfl p) (baseChangeMap_snd_assoc rfl p (𝟙 C))
  have er : categoricalEquivalences ((relativeAlgebraSubcomplex r F qO).ι ≫
      sectionSpaceRestrictTo qO _ hFφ) := by
    refine categoricalEquivalences.of_postcomp _ _
      (MorphismProperty.of_isIso categoricalEquivalences (sectionSpaceEval qO _ _ hX')) ?_
    have h₀ : (SSet.const (nerveVertex (allInputsObj N)) : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = nerveVertex (allInputsObj N) :=
      SSet.yonedaEquiv_const (X := inputNerve N) (nerveVertex (allInputsObj N))
    rw [Category.assoc, sectionSpaceRestrictTo_eval qO _ hFφ _ hX' (by rw [h₀, hF'])]
    simp only [h₀]
    exact categoricalEquivalences_sectionSpaceEval_allInputsObj hO hOt hqO hF hF'
  have ht : sectionSpaceRestrictTo qO (stdSimplex.δ 1) rfl ≫ sectionSpaceEval qO _ _ hX' = top := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [htop, Category.assoc, comp_sectionSpaceEval_fst,
      ← Category.id_comp (sectionSpaceRestrictTo qO _ _), sectionSpaceHomEquiv_restrictTo,
      lift_whiskerRight_assoc]
    congr 2
  have hc := (restrictTo_normMap hα' (rfl : stdSimplex.δ 1 ≫ φ = _)).symm
  have H := categoricalEquivalences_lift_of_corner hs hσ hc.symm
    (categoricalEquivalences_of_trivialKanFibrations' hl)
    (categoricalEquivalences_of_trivialKanFibrations' hk) h₁ h₂
    (by rw [reassoc_of% h₃, ← restrictTo_normMap, Category.assoc]) e e₀ er
  rw [normComparison_eq_normMap hα hα']
  refine ⟨⟨?_⟩, isJoyalHomotopyPullback_of_isIso hσ H hj' ht hj _⟩
  rw [← ht, ← hj, Category.assoc, ← hj', ← reassoc_of% hc]

end HigherAlgebra.Operad.NormMappingSpaces
