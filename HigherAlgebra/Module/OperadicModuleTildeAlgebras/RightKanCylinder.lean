module
import HigherToposTheory.Chapter5.FactorizationLocalization

import HigherAlgebra.Operad.BifunctorEdges

import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.InertPullbackLimits
import all HigherAlgebra.AdjointableDiagrams.CylinderCocartesianEdges
import all HigherAlgebra.Limits.SquareCone
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.CofinalComposition
import HigherAlgebra.AdjointableDiagrams.CylinderRightKan
import HigherAlgebra.Quasicategory.ProductProjection
import HigherAlgebra.Operads.CocartesianLifts
import LeanFormalizations.Quasicategories.CocartesianFibrations
import LeanFormalizations.Quasicategories.FinalObjects
import all HigherAlgebra.Quasicategories.LocalizationFamilies
import all HigherAlgebra.AdjointableDiagrams.CylinderComma
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import all HigherAlgebra.Operad.InertLimit
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Operad.InertEdge
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Quasicategories.ConstantArrows
import HigherAlgebra.Quasicategories.MappingSpaceFamilies
import HigherAlgebra.Quasicategory.RelativeProduct
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import all HigherAlgebra.Operad.InertFactorizations

universe u

section

/-! ### Comma links of the cylinder -/

open CategoryTheory HigherAlgebra HigherAlgebra.AdjointableDiagrams HigherAlgebra.Operad
open HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (fullSubcategory simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeFunctor simplicialLeftConePoint simplicialUndercategory
  simplicialUndercategoryHomEquiv simplicialUndercategoryProjection)
open HigherToposTheory.CartesianIntervalCorrespondence (correspondence targetOver probeEquiv_targetOver probeEquiv_ext)
open HigherToposTheory.PointwiseKanExtension (rightCommaLink vertexAt)
open HigherAlgebra.AdjointableDiagrams.CartesianCylinder (isPullback_rightCommaTarget
  rightCommaToUnder rightCommaToUnder_val targetProperty targetIso targetIso_hom_targetInclusion)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

variable {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))

theorem exists_commaBridge (X : (KO r : SSet.{u}) _⦋0⦌) :
    let z := (i₀M γO).app (op ⦋0⦌) X
    let σ : (Δ[0] : SSet.{u}) ⟶ (KO r : SSet.{u}) := SSet.const X
    ∃ e : rightCommaLink (P₁ γO) z ≅ pullback γO (simplicialUndercategoryProjection σ),
      e.hom ≫ pullback.fst _ _ ≫ i₁M γO =
        rightCommaTarget (P₁ γO) z ≫ (fullSubcategory _ (P₁ γO)).ι ∧
      ∀ {Y : SSet.{u}} (a : Y ⟶ rightCommaLink (P₁ γO) z),
        (simplicialUndercategoryHomEquiv σ Y (a ≫ e.hom ≫ pullback.snd _ _)).val =
          simplicialLeftConeFunctor.map a ≫ rightCommaCone (P₁ γO) z ≫ rM γO := by
  intro z σ
  have hz : ¬ targetProperty γO (vertexAt z 0) := by
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have hx : vertexAt z 0 = HomotopyCategory.mk z := by simp [vertexAt, h]
    rw [hx]
    change ¬ (pM γO).app (op ⦋0⦌) z = v1
    have h0 : (pM γO).app (op ⦋0⦌) z = v0 :=
      ConcreteCategory.congr_hom (congr_app (i₀M_proj γO) (op ⦋0⦌)) X
    rw [h0]
    exact fun h01 ↦ (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h01)
  have hσ : σ = SSet.const ((rM γO).app (op ⦋0⦌) z) := by
    have h : (rM γO).app (op ⦋0⦌) z = X :=
      ConcreteCategory.congr_hom (congr_app (i₀M_rM γO) (op ⦋0⦌)) X
    rw [h]
  rw [hσ]
  let p := isPullback_rightCommaTarget γO z hz
  refine ⟨p.isoPullback, ?_, ?_⟩
  · erw [← Category.assoc, p.isoPullback_hom_fst, Category.assoc,
      ← targetInclusion_eq_i₁M]
    exact congrArg (rightCommaTarget (targetProperty γO) z ≫ ·) (targetIso_hom_targetInclusion γO)
  · intro Y a
    erw [p.isoPullback_hom_snd]
    exact rightCommaToUnder_val γO z a

open LeanFormalizations.Quasicategories (IsInitial IsLeftCofinal leftFibrations)
open HigherToposTheory (IsCocartesianEdge isCocartesianEdge_iff_shared)

private theorem initialInIntervalFiber {A B D : SSet.{u}}
    (γ : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (π : D ⟶ B)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (i : Fin 2) (hi : stdSimplex.δ i = SSet.const v)
    (y : (pullback (lift (𝟙 A) (SSet.const v) ≫ γ) π) _⦋0⦌)
    (hy : IsInitial _ y) :
    let p := pullback.fst γ π ≫ snd A (Δ[1] : SSet.{u})
    ∃ y' : (pullback p (stdSimplex.δ i)) _⦋0⦌, IsInitial _ y' ∧
      (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ ≫ pullback.fst γ π =
        SSet.const y ≫ pullback.fst _ _ ≫ lift (𝟙 A) (SSet.const v) ∧
      (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ ≫ pullback.snd γ π =
        SSet.const y ≫ pullback.snd _ _ := by
  intro p
  let j : A ⟶ A ⊗ (Δ[1] : SSet.{u}) := lift (𝟙 A) (SSet.const v)
  let m : pullback (j ≫ γ) π ⟶ pullback γ π :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hm : IsPullback m (pullback.fst _ _) (pullback.fst γ π) j := by
    apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback γ π).flip
    rw [show m ≫ pullback.snd γ π = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact (IsPullback.of_hasPullback _ _).flip
  have hj : IsPullback j (stdSimplex.isTerminalObj₀.from A) (snd A (Δ[1] : SSet.{u}))
      (stdSimplex.δ i) := by
    rw [hi]
    exact HigherAlgebra.Quasicategories.isPullback_fiber A v
  let e := (hm.paste_vert hj).isoPullback
  have he : e.hom ≫ pullback.fst p (stdSimplex.δ i) = m := (hm.paste_vert hj).isoPullback_hom_fst
  refine ⟨e.hom.app (op ⦋0⦌) y,
    LeanFormalizations.Quasicategories.IsFinal.map_iso hy (SSet.opFunctor.mapIso e), ?_, ?_⟩
  · rw [← SSet.const_comp, Category.assoc, ← Category.assoc e.hom, he, pullback.lift_fst]
  · rw [← SSet.const_comp, Category.assoc, ← Category.assoc e.hom, he, pullback.lift_snd]

/-- Over the interval the two initial slice objects determine a left cofinal cospan.
The first arrow is a lift of the constant first coordinate. -/
private theorem cofinalIntervalPullback {A B D : SSet.{u}} [A.Quasicategory]
    (γ : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (π : D ⟶ B) (hπ : leftFibrations π)
    (y : (pullback (lift (𝟙 A) (SSet.const v0) ≫ γ) π) _⦋0⦌)
    (hy : IsInitial _ y)
    (z : (pullback (lift (𝟙 A) (SSet.const v1) ≫ γ) π) _⦋0⦌)
    (hz : IsInitial _ z) :
    ∃ c : (Λ[2, 2] : SSet.{u}) ⟶ pullback γ π, IsLeftCofinal c ∧
      horn₂₂.ι₀₂ ≫ c ≫ pullback.fst γ π =
        lift (SSet.const ((pullback.fst (lift (𝟙 A) (SSet.const v0) ≫ γ) π).app (op ⦋0⦌) y)) (𝟙 _) ∧
      horn₂₂.ι₁₂ ≫ c ≫ pullback.fst γ π ≫ snd _ _ = SSet.const v1 ∧
      stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ c ≫ pullback.fst γ π =
        SSet.const z ≫ pullback.fst _ _ ≫ lift (𝟙 A) (SSet.const v1) ∧
      stdSimplex.δ 1 ≫ horn₂₂.ι₀₂ ≫ c ≫ pullback.snd γ π =
        SSet.const y ≫ pullback.snd _ _ ∧
      stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ c ≫ pullback.snd γ π =
        SSet.const z ≫ pullback.snd _ _ := by
  let N := pullback γ π
  let a := pullback.fst γ π
  let p := a ≫ snd A (Δ[1] : SSet.{u})
  have ha := leftFibrations.of_isPullback (IsPullback.of_hasPullback γ π).flip hπ
  have hcc := LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations a ha
  have : InnerFibration p := ⟨innerFibrations.comp_mem a (snd _ _) hcc.1
    (mem_innerFibrations (snd A (Δ[1] : SSet.{u})))⟩
  have : N.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨y', hy', hya, hyb⟩ := initialInIntervalFiber γ π v0 1 stdSimplex.δ_one_eq_const y hy
  obtain ⟨z', hz', hza, hzb⟩ := initialInIntervalFiber γ π v1 0 stdSimplex.δ_zero_eq_const z hz
  let f₀ := pullback.fst p (stdSimplex.δ (1 : Fin 2))
  let f₁ := pullback.fst p (stdSimplex.δ (0 : Fin 2))
  let l := lift (SSet.const ((pullback.fst (lift (𝟙 A) (SSet.const v0) ≫ γ) π).app (op ⦋0⦌) y)) (𝟙 (Δ[1] : SSet.{u}))
  have hsrc : (SSet.const y' ≫ f₀) ≫ a = stdSimplex.δ 1 ≫ l := by
    rw [Category.assoc, hya]
    apply CartesianMonoidalCategory.hom_ext
    · simp [l, SSet.const_comp]
    · simp [l, SSet.comp_const, stdSimplex.δ_one_eq_const]
  obtain ⟨e, he, hea, hec⟩ := hcc.2 _ _ hsrc
  have hep : e ≫ p = 𝟙 _ := by rw [← Category.assoc, hea, CartesianMonoidalCategory.lift_snd]
  have hce : IsCocartesianEdge p e := by
    refine Operads.isCocartesianEdge_comp a (snd _ _) e
      ((isCocartesianEdge_iff_shared _ _).2 hec) ?_
    rw [hea, isCocartesianEdge_snd_iff, CartesianMonoidalCategory.lift_fst]
    exact HigherToposTheory.isEquivalenceEdge_const _
  let a₁ := pullback.lift (stdSimplex.δ 0 ≫ e) (𝟙 (Δ[0] : SSet.{u}))
    (by rw [Category.assoc, hep, Category.comp_id, Category.id_comp] :
      (stdSimplex.δ 0 ≫ e) ≫ p = 𝟙 _ ≫ stdSimplex.δ (0 : Fin 2))
  obtain ⟨g, hg₁, hg₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hz'
    (SSet.yonedaEquiv a₁)
  let eg : Edge z' (SSet.yonedaEquiv a₁) := ⟨g, hg₁, hg₀⟩
  let w := SSet.yonedaEquiv.symm eg.edge ≫ f₁
  have hw : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ w := by
    rw [← Category.assoc, eg.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply]
    exact (pullback.lift_fst _ _ _).symm
  have hw₁ : stdSimplex.δ 1 ≫ w = SSet.const z' ≫ f₁ := by
    rw [← Category.assoc, eg.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hwp : w ≫ p = SSet.const v1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg ((SSet.yonedaEquiv.symm eg.edge ≫ pullback.snd p (stdSimplex.δ 0)) ≫ ·)
      stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
  let c := horn₂₂.isPushout.desc e w hw
  have h₀ : horn₂₂.ι₀₂ ≫ c = e := horn₂₂.isPushout.inl_desc e w hw
  have h₁ : horn₂₂.ι₁₂ ≫ c = w := horn₂₂.isPushout.inr_desc e w hw
  refine ⟨c, isLeftCofinal_cospan_over_interval p c (by rw [h₀]; exact hep)
    (by rw [h₀]; exact hce) (by rw [h₁]; exact hwp) y' hy' (by rw [h₀]; exact he.symm)
    z' hz' (by rw [h₁]; exact hw₁.symm), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀]
    exact hea
  · rw [← Category.assoc, h₁]
    exact hwp
  · rw [← Category.assoc horn₂₂.ι₁₂, h₁, ← Category.assoc, hw₁, Category.assoc]
    exact hza
  · rw [← Category.assoc horn₂₂.ι₀₂, h₀, ← Category.assoc, he, Category.assoc]
    exact hyb
  · rw [← Category.assoc horn₂₂.ι₁₂, h₁, ← Category.assoc, hw₁, Category.assoc]
    exact hzb

/-- The two fiberwise initial arrows yield the span indexing the relative limit at X. -/
theorem exists_cofinalCommaCospan [O.Quasicategory] (X : (KO r : SSet.{u}) _⦋0⦌)
    {Y Z : O _⦋0⦌}
    (βt : Edge X ((lift (𝟙 O) (SSet.const v0) ≫ γO).app (op ⦋0⦌) Y))
    (hβt : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v0) ≫ γO) βt))
    (γt : Edge X ((lift (𝟙 O) (SSet.const v1) ≫ γO).app (op ⦋0⦌) Z))
    (hγt : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v1) ≫ γO) γt)) :
    let z := (i₀M γO).app (op ⦋0⦌) X
    let t := rightCommaTarget (P₁ γO) z ≫ (fullSubcategory _ (P₁ γO)).ι
    ∃ c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z, IsLeftCofinal c ∧
      horn₂₂.ι₀₂ ≫ c ≫ t = lift (SSet.const Y) (𝟙 _) ≫ i₁M γO ∧
      (∃ g : (Δ[1] : SSet.{u}) ⟶ O, horn₂₂.ι₁₂ ≫ c ≫ t = lift g (SSet.const v1) ≫ i₁M γO) ∧
      (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ c ≫ t =
        SSet.const ((i₁M γO).app (op ⦋0⦌) (Z, v1))) ∧
      (simplicialLeftConeFunctor.map (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂ ≫ c) ≫
        rightCommaCone (P₁ γO) z ≫ rM γO =
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm βt.edge) ∧
      (simplicialLeftConeFunctor.map (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ c) ≫
        rightCommaCone (P₁ γO) z ≫ rM γO =
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm γt.edge) := by
  intro z t
  let σ : (Δ[0] : SSet.{u}) ⟶ (KO r : SSet.{u}) := SSet.const X
  let π := simplicialUndercategoryProjection σ
  have hπ := (HigherToposTheory.isLeftFibration_iff_leftFibrations π).1
    (HigherToposTheory.isLeftFibration_simplicialUndercategoryProjection σ)
  obtain ⟨e, he, hev⟩ := exists_commaBridge γO X
  obtain ⟨a, ha, h₀, h₁, hZ, hb, hg⟩ := cofinalIntervalPullback γO π hπ _ hβt _ hγt
  have he' : e.inv ≫ t = pullback.fst _ _ ≫ i₁M γO := by
    dsimp only [t]
    rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨a ≫ e.inv, ha.comp ((HigherToposTheory.isLeftCofinal_iff_isCofinal_opFunctor _).2
    (HigherToposTheory.isCofinal_of_isIso _)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc a, he', ← Category.assoc a, ← Category.assoc]
    rw [h₀, underPullbackVertex_fst]
  · let k := horn₂₂.ι₁₂ ≫ a ≫ pullback.fst γO π
    refine ⟨k ≫ fst _ _, ?_⟩
    have h : k = lift (k ≫ fst _ _) (SSet.const v1) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
      · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, Category.assoc]
        exact h₁
    rw [Category.assoc a, he', ← Category.assoc a, ← Category.assoc]
    exact congrArg (· ≫ i₁M γO) h
  · rw [Category.assoc a, he', ← Category.assoc a, ← Category.assoc horn₂₂.ι₁₂,
      ← Category.assoc, hZ, ← Category.assoc (SSet.const _), SSet.const_comp,
      underPullbackVertex_fst, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (congrArg ((i₁M γO).app (op ⦋0⦌)) (Prod.ext rfl
      (by apply stdSimplex.obj₀Equiv.injective; rfl)))
  · rw [← hev, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hb]
    exact underPullbackVertex_arrow _ βt
  · rw [← hev, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hg]
    exact underPullbackVertex_arrow _ γt

open HigherAlgebra.AdjointableDiagrams.CartesianCylinder (label hom_ext_label isPullback_id
  exists_hom_label comp_label hom_ext_zero label_comp)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)

private theorem isPullback_sigmaFirst :
    IsPullback (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 0) (𝟙 _)
      (stdSimplex.σ 0 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) CartesianCylinder.one := by
  refine IsPullback.mk' ?_ (fun _ _ _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun A a b h ↦ ⟨b, ?_, Category.comp_id _⟩
  · ext n x
    refine stdSimplex.ext _ _ fun i ↦ ?_
    change (0 : Fin 2).predAbove ((0 : Fin 3).succAbove
      ((0 : Fin 2).succAbove (stdSimplex.asOrderHom x i))) = 1
    generalize stdSimplex.asOrderHom x i = k
    revert k
    decide
  · ext n x
    have hh := congr_arg (fun k ↦ k.app n x) h
    refine stdSimplex.ext _ _ fun i ↦ ?_
    have hi : (0 : Fin 2).predAbove (stdSimplex.asOrderHom (a.app n x) i) = 1 :=
      congrArg (fun s ↦ stdSimplex.asOrderHom s i) hh
    change (0 : Fin 3).succAbove ((0 : Fin 2).succAbove (stdSimplex.asOrderHom (b.app n x) i)) =
      stdSimplex.asOrderHom (a.app n x) i
    generalize stdSimplex.asOrderHom (b.app n x) i = j
    generalize stdSimplex.asOrderHom (a.app n x) i = k at hi ⊢
    revert k j
    decide

private theorem label_eq_of_target {C D : SSet.{u}} {g : C ⟶ D}
    {e e' : (Δ[1] : SSet.{u}) ⟶ CartesianCylinder.cylinder g}
    (h : e ≫ CartesianCylinder.projection g = 𝟙 _)
    (h' : e' ≫ CartesianCylinder.projection g = 𝟙 _)
    (ht : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ e') :
    label isPullback_id e h = label isPullback_id e' h' := by
  unfold label
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
      Category.assoc, pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst, ht]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem crossTriangle (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ M γO) (h : e ≫ pM γO = 𝟙 _)
    (ht : stdSimplex.δ 0 ≫ e = SSet.const ((i₁M γO).app (op ⦋0⦌) y)) :
    IsCompositeTriangle (e ≫ rM γO ≫ i₀M γO) (crossEdgeOver γO y).left e := by
  have hδ (i : Fin 3) (j : Fin 2) (hij : j.val ≤ i.val ∧ i.val ≤ j.val + 1) :
      stdSimplex.δ i ≫ (stdSimplex.σ j : (Δ[2] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := by
    ext n x
    refine stdSimplex.ext _ _ fun k ↦ ?_
    change j.predAbove (i.succAbove (stdSimplex.asOrderHom x k)) = _
    change _ = stdSimplex.asOrderHom x k
    generalize stdSimplex.asOrderHom x k = q
    revert i j q
    decide
  have h₂₀ : stdSimplex.δ 2 ≫ (stdSimplex.σ 0 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const v0 := by
    ext n x
    refine stdSimplex.ext _ _ fun i ↦ ?_
    change (0 : Fin 2).predAbove ((2 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) = 0
    generalize stdSimplex.asOrderHom x i = k
    revert k
    decide
  have h₀₁ : stdSimplex.δ 0 ≫ (stdSimplex.σ 1 : (Δ[2] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    ext n x
    refine stdSimplex.ext _ _ fun i ↦ ?_
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x i)) = 1
    generalize stdSimplex.asOrderHom x i = k
    revert k
    decide
  obtain ⟨T, hT, hb, hl⟩ := exists_hom_label isPullback_sigmaFirst
    (g := γO) (stdSimplex.σ 1 ≫ e ≫ rM γO) (label isPullback_id e h) (by
      rw [label_comp, Category.assoc (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 3)),
        ← Category.assoc (stdSimplex.δ (0 : Fin 3)), h₀₁, Category.assoc,
        ← Category.assoc (stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.from _), show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _ =
          𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp])
  have h₀ : (stdSimplex.δ 0 ≫ T) ≫ pM γO = 𝟙 _ := by
    rw [Category.assoc, hT, hδ 0 0 (by decide)]
  have h₁ : (stdSimplex.δ 1 ≫ T) ≫ pM γO = 𝟙 _ := by
    rw [Category.assoc, hT, hδ 1 0 (by decide)]
  have hc : (crossEdgeOver γO y).left ≫ pM γO = 𝟙 _ := Over.w _
  refine ⟨T, ?_, ?_, ?_⟩
  · refine hom_ext_zero ?_ ?_ ?_
    · rw [Category.assoc, hT, h₂₀]
    · change (e ≫ rM γO ≫ i₀M γO) ≫ pM γO = _
      rw [Category.assoc, Category.assoc, i₀M_proj, SSet.comp_const, SSet.comp_const]
    · change _ ≫ rM γO = (e ≫ rM γO ≫ i₀M γO) ≫ rM γO
      rw [Category.assoc, hb, ← Category.assoc, hδ 2 1 (by decide), Category.id_comp,
        Category.assoc, Category.assoc, i₀M_rM, Category.comp_id]
  · refine hom_ext_label isPullback_id h₀ hc ?_ ?_
    · change _ ≫ rM γO = _ ≫ rM γO
      rw [Category.assoc, hb, ← Category.assoc, h₀₁, Category.assoc,
        ← Category.assoc (stdSimplex.δ _), ht, SSet.const_comp, SSet.comp_const, crossEdgeOver_base_eq]
      exact congrArg SSet.const (ConcreteCategory.congr_hom (congr_app (i₁M_rM γO) (op ⦋0⦌)) y)
    · rw [comp_label isPullback_sigmaFirst isPullback_id (stdSimplex.δ 0) (𝟙 _)
        (Category.id_comp _) T hT, hl, Category.id_comp]
      exact label_eq_of_target h hc (ht.trans (crossEdgeOver_target γO y).symm)
  · refine hom_ext_label isPullback_id h₁ h ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, hδ 1 1 (by decide), Category.id_comp]
    · rw [comp_label isPullback_sigmaFirst isPullback_id (stdSimplex.δ 1) (𝟙 _)
        ((Category.id_comp _).trans (stdSimplex.δ_comp_δ (i := 0) (j := 0) (by decide)).symm)
        T hT, hl, Category.id_comp]

open HigherToposTheory (leftConeEdge horn22LeftConeIsoSquare simplicialJoinStdIso)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge
  squareRightEdge)

private theorem commaLeg_eval {B D R : SSet.{u}} {ι : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u})}
    {c : (Λ[2, 2] : SSet.{u}) ⟶ R} {k : simplicialLeftCone R ⟶ B} {d : B ⟶ D}
    {f : (Δ[1] : SSet.{u}) ⟶ D}
    (h : simplicialLeftConeFunctor.map (stdSimplex.δ 1 ≫ ι ≫ c) ≫ k ≫ d =
      (simplicialJoinStdIso 0 0).hom ≫ f) :
    leftConeEdge (simplicialLeftConeFunctor.map c ≫ k) (ι.app (op ⦋0⦌) v0) ≫ d = f := by
  have hx : SSet.yonedaEquiv.symm (ι.app (op ⦋0⦌) v0) = stdSimplex.δ 1 ≫ ι := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  rw [leftConeEdge, hx]
  change ((simplicialJoinStdIso 0 0).inv ≫
    simplicialLeftConeFunctor.map (stdSimplex.δ 1 ≫ ι) ≫ simplicialLeftConeFunctor.map c ≫ k) ≫ d = f
  erw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), h, Iso.inv_hom_id_assoc]

private theorem commaLeg_triangle {X : (KO r : SSet.{u}) _⦋0⦌}
    {e : (Δ[1] : SSet.{u}) ⟶ M γO}
    (h₀ : stdSimplex.δ 1 ≫ e = SSet.const ((i₀M γO).app (op ⦋0⦌) X))
    (y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌)
    (h₁ : stdSimplex.δ 0 ≫ e = SSet.const ((i₁M γO).app (op ⦋0⦌) y)) :
    IsCompositeTriangle (e ≫ rM γO ≫ i₀M γO) (crossEdgeOver γO y).left e := by
  refine crossTriangle γO y e ?_ h₁
  rcases HigherToposTheory.stdSimplex_one_edge_eq_id_or_const (e ≫ pM γO) with h | ⟨i, hi⟩
  · exact h
  have heq : stdSimplex.δ 0 ≫ e ≫ pM γO = stdSimplex.δ 1 ≫ e ≫ pM γO := by
    rw [hi, SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, h₁, ← Category.assoc, h₀] at heq
  exfalso
  apply HigherToposTheory.stdSimplex_δ_zero_ne_δ_one.{u}
  rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  rw [← SSet.const_comp, ← SSet.const_comp X, Category.assoc, i₁M_proj, SSet.comp_const,
    Category.assoc, i₀M_proj, SSet.comp_const] at heq
  exact heq

private theorem point_square_edges {B R : SSet.{u}} (c : (Λ[2, 2] : SSet.{u}) ⟶ R)
    (k : simplicialLeftCone R ⟶ B) :
    let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫ k
    squareRightEdge σ = horn₂₂.ι₀₂ ≫ c ≫ simplicialLeftConeDiagram.app _ ≫ k ∧
    squareBottomEdge σ = horn₂₂.ι₁₂ ≫ c ≫ simplicialLeftConeDiagram.app _ ≫ k ∧
    stdSimplex.δ 1 ≫ squareTopEdge σ = simplicialLeftConePoint.app _ ≫ k ∧
    stdSimplex.δ 1 ≫ squareLeftEdge σ = simplicialLeftConePoint.app _ ≫ k ∧
    stdSimplex.δ 0 ≫ squareTopEdge σ = stdSimplex.δ 1 ≫ horn₂₂.ι₀₂ ≫ c ≫
      simplicialLeftConeDiagram.app _ ≫ k ∧
    stdSimplex.δ 0 ≫ squareLeftEdge σ = stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ c ≫
      simplicialLeftConeDiagram.app _ ≫ k := by
  intro σ
  have hsq : horn22LeftConeIsoSquare.hom ≫ σ = simplicialLeftConeFunctor.map c ≫ k :=
    Iso.hom_inv_id_assoc _ _
  have hd : HigherToposTheory.bookCospanInSquare ≫ σ = c ≫ simplicialLeftConeDiagram.app _ ≫ k := by
    change (simplicialLeftConeDiagram.app _ ≫ horn22LeftConeIsoSquare.hom) ≫ σ = _
    erw [Category.assoc, hsq, ← simplicialLeftConeDiagram.naturality_assoc]
    rfl
  have hr : squareRightEdge σ = horn₂₂.ι₀₂ ≫ c ≫ simplicialLeftConeDiagram.app _ ≫ k := by
    rw [← hd, ← Category.assoc, HigherToposTheory.bookCospanInSquare_first]
    rfl
  have hb : squareBottomEdge σ = horn₂₂.ι₁₂ ≫ c ≫ simplicialLeftConeDiagram.app _ ≫ k := by
    rw [← hd, ← Category.assoc, HigherToposTheory.bookCospanInSquare_second]
    rfl
  have hp : stdSimplex.δ 1 ≫ squareTopEdge σ = simplicialLeftConePoint.app _ ≫ k := by
    erw [← leftConeEdge_horn22_comp_top σ, hsq, HigherAlgebra.Limits.δ_one_leftConeEdge]
    change simplicialLeftConePoint.app _ ≫ simplicialLeftConeFunctor.map c ≫ k = _
    rw [← simplicialLeftConePoint.naturality_assoc]
    exact Category.id_comp _
  refine ⟨hr, hb, hp, (δ_one_squareLeft_eq_δ_one_squareTop σ).trans hp, ?_, ?_⟩
  · rw [← hr]
    simp only [squareTopEdge, squareRightEdge, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · rw [← hb, δ_one_squareBottom_eq_δ_zero_squareLeft]

/-- A cofinal square for testing the relative right extension on the source fiber.
Its two edges starting at the cone vertex factor through the standard Cartesian
lifts of the target-fiber objects. -/
theorem exists_cofinalCommaSquare [O.Quasicategory] (X : (KO r : SSet.{u}) _⦋0⦌)
    {Y Z : O _⦋0⦌}
    (βt : Edge X ((lift (𝟙 O) (SSet.const v0) ≫ γO).app (op ⦋0⦌) Y))
    (hβt : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v0) ≫ γO) βt))
    (γt : Edge X ((lift (𝟙 O) (SSet.const v1) ≫ γO).app (op ⦋0⦌) Z))
    (hγt : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v1) ≫ γO) γt)) :
    let z := (i₀M γO).app (op ⦋0⦌) X
    ∃ (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z) (g : (Δ[1] : SSet.{u}) ⟶ O),
      let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
        rightCommaCone (P₁ γO) z
      IsLeftCofinal c ∧
      squareRightEdge σ = lift (SSet.const Y) (𝟙 _) ≫ i₁M γO ∧
      squareBottomEdge σ = lift g (SSet.const v1) ≫ i₁M γO ∧
      squareTopEdge σ ≫ rM γO = SSet.yonedaEquiv.symm βt.edge ∧
      squareLeftEdge σ ≫ rM γO = SSet.yonedaEquiv.symm γt.edge ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm βt.edge ≫ i₀M γO)
        (crossEdgeOver γO (Y, v0)).left (squareTopEdge σ) ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm γt.edge ≫ i₀M γO)
        (crossEdgeOver γO (Z, v1)).left (squareLeftEdge σ) ∧
      horn₂₂.ι₁₂ ≫ c ≫ rightCommaTarget (P₁ γO) z ≫ (fullSubcategory _ _).ι =
        lift g (SSet.const v1) ≫ i₁M γO := by
  intro z
  obtain ⟨c, hc, hr, ⟨g, hb⟩, hZ, hβ, hγ⟩ := exists_cofinalCommaCospan γO X βt hβt γt hγt
  refine ⟨c, g, ?_⟩
  intro σ
  obtain ⟨hR, hB, ht₀, hl₀, ht₁, hl₁⟩ := point_square_edges c (rightCommaCone (P₁ γO) z)
  rw [diagram_rightCommaCone] at hR hB ht₁ hl₁
  rw [point_rightCommaCone] at ht₀ hl₀
  have ht : squareTopEdge σ ≫ rM γO = SSet.yonedaEquiv.symm βt.edge := by
    erw [← leftConeEdge_horn22_comp_top σ, Iso.hom_inv_id_assoc]
    exact commaLeg_eval hβ
  have hl : squareLeftEdge σ ≫ rM γO = SSet.yonedaEquiv.symm γt.edge := by
    erw [← leftConeEdge_horn22_comp_left σ, Iso.hom_inv_id_assoc]
    exact commaLeg_eval hγ
  refine ⟨hc, hR.trans hr, hB.trans hb, ht, hl, ?_, ?_, hb⟩
  · have htY : stdSimplex.δ 0 ≫ squareTopEdge σ =
        SSet.const ((i₁M γO).app (op ⦋0⦌) (Y, v0)) := by
      rw [ht₁, hr, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const Y) (𝟙 (Δ[1] : SSet.{u})) =
          (SSet.const (Y, v0) : (Δ[0] : SSet.{u}) ⟶ O ⊗ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
          exact (SSet.const_comp (X := (Δ[0] : SSet.{u})) (Y := O ⊗ Δ[1]) (Y, v0)
            (fst O Δ[1])).symm
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
            stdSimplex.δ_one_eq_const]
          exact (SSet.const_comp (X := (Δ[0] : SSet.{u})) (Y := O ⊗ Δ[1]) (Y, v0)
            (snd O Δ[1])).symm
      rw [h]
      exact SSet.const_comp (Y := O ⊗ Δ[1]) (Y, v0) (i₁M γO)
    rw [← ht, Category.assoc]
    exact commaLeg_triangle γO (X := X) ht₀ (Y, v0) htY
  · rw [← hl, Category.assoc]
    exact commaLeg_triangle γO (X := X) hl₀ (Z, v1) (hl₁.trans hZ)

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Restriction to the target fiber -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (intervalMax trivialKanFibrations fullSubcategory overMappingSpaceHomEquiv)
open HigherToposTheory.PointwiseKanExtension (HasRelativeCommaLimits
  IsPointwiseRelativeRightKanExtension IsPointwiseRelativeLeftKanExtension)
open LeanFormalizations.Quasicategories (IsPointed)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

private theorem trivialKanFibrations_restrictOverIso {A B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {T : ObjectProperty B.HomotopyCategory} {q : D ⟶ E}
    (hq : categoricalFibrations q) {G : B ⟶ E}
    (e : (fullSubcategory B T : SSet.{u}) ≅ A) {i : A ⟶ B}
    (hi : e.inv ≫ (fullSubcategory B T).ι = i)
    {a : A ⟶ E} (ha : i ≫ G = a)
    {P : (A ⟶ D) → Prop} {Q : (B ⟶ D) → Prop}
    (hT : ∀ F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D,
      F₀ ≫ q = (fullSubcategory B T).ι ≫ G → P (e.inv ≫ F₀) → HasRelativeCommaLimits T F₀ q G)
    (hQ : ∀ F, F ≫ q = G →
      (Q F ↔ P (i ≫ F) ∧
        IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) q G F))
    {R : (mapsOverSubcomplex G q Q : SSet.{u}) ⟶ (mapsOverSubcomplex a q P : SSet.{u})}
    (hR : R ≫ mapsOverInclusion a q P = mapsOverInclusion G q Q ≫ (pre i).app D) :
    trivialKanFibrations R := by
  let j := (fullSubcategory B T).ι
  let P' : ((fullSubcategory B T : SSet.{u}) ⟶ D) → Prop := fun F ↦ P (e.inv ≫ F)
  have he : e.inv ≫ (j ≫ G) = a := by rw [← Category.assoc, hi, ha]
  have he' : e.hom ≫ a = j ≫ G := by rw [← he, Iso.hom_inv_id_assoc]
  obtain ⟨c, hc⟩ := exists_mapsOverSubcomplex_precomp (p := q) (Q := P') (Q' := P)
    e.inv he (fun _ _ h ↦ h)
  obtain ⟨d, hd⟩ := exists_mapsOverSubcomplex_precomp (p := q) (Q := P) (Q' := P')
    e.hom he' (fun F _ h ↦ by simpa only [P', Iso.inv_hom_id_assoc] using h)
  have hcd : c ≫ d = 𝟙 _ := by
    apply (cancel_mono (mapsOverInclusion _ _ _)).1
    rw [Category.assoc, hd, ← Category.assoc, hc, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre_app, ← Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hdc : d ≫ c = 𝟙 _ := by
    apply (cancel_mono (mapsOverInclusion _ _ _)).1
    rw [Category.assoc, hc, ← Category.assoc, hd, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre_app, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have : IsIso c := ⟨d, hcd, hdc⟩
  have hRd : trivialKanFibrations (R ≫ d) := by
    refine trivialKanFibrations_of_isPointwiseRelativeRightKanExtension_subcomplex hq
      (Q₀ := P') (Q := Q) hT (fun F hf ↦ ?_) ?_
    · dsimp only [P']
      rw [← Category.assoc, hi]
      exact hQ F hf
    · rw [Category.assoc, hd, ← Category.assoc, hR]
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_pre_app, uncurry_pre_app, ← Category.assoc,
        ← comp_whiskerRight, ← hi, Iso.hom_inv_id_assoc]
  simpa only [Category.assoc, hdc, Category.comp_id] using
    trivialKanFibrations.comp_mem _ _ hRd (trivialKanFibrations.of_isIso c)

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private def endpointAlgebras (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (F : O ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v0) ≫ F) ∧
  IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫ F)

private def cylinderAlgebras (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (q : C ⟶ O) (F : M γO ⟶ C) : Prop :=
  IsPointwiseRelativeLeftKanExtension (P₀ γO)
    ((fullSubcategory (M γO) (P₀ γO)).ι ≫ F) q (πM_O γO) F ∧
  ∀ u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}), IsInertEdgeKO r u →
    IsInertEdge (q ≫ r) (u ≫ i₀M γO ≫ F)

private theorem trivialKanFibrations_res₁_of_comma [InnerFibration q]
    (hr : IsInfinityOperad r) (hq : IsOperadFibration (q ≫ r) r q)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (hex : ∀ F₁ : (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) ⟶ C,
      F₁ ≫ q = (fullSubcategory (M γO) (P₁ γO)).ι ≫ πM_O γO →
      endpointAlgebras r q ((M₁Iso γO).inv ≫ F₁) →
      HasRelativeCommaLimits (P₁ γO) F₁ q (πM_O γO))
    (htest : ∀ F, F ≫ q = πM_O γO → endpointAlgebras r q (i₁M γO ≫ F) →
      (cylinderAlgebras γO q F ↔ IsPointwiseRelativeRightKanExtension (P₁ γO)
        ((fullSubcategory (M γO) (P₁ γO)).ι ≫ F) q (πM_O γO) F)) :
    trivialKanFibrations (res₁ γO (q := q) hr sSec hsSec hγO hγ₁) := by
  have hinc : (M₁Iso γO).inv ≫ (fullSubcategory (M γO) (P₁ γO)).ι = i₁M γO := by
    dsimp only [M₁Iso]; exact Subcomplex.lift_ι _ _
  have hproj : i₁M γO ≫ πM_O γO = fst O (Δ[1] : SSet.{u}) := by
    rw [πM_O, ← Category.assoc, i₁M_rM, hγ₁]
  let R : (mapsOverSubcomplex (πM_O γO) q (cylinderAlgebras γO q) : SSet.{u}) ⟶
      (mapsOverSubcomplex (fst O (Δ[1] : SSet.{u})) q (endpointAlgebras r q) : SSet.{u}) :=
    res₁ γO (q := q) hr sSec hsSec hγO hγ₁
  have hR : R ≫ mapsOverInclusion (fst O (Δ[1] : SSet.{u})) q (endpointAlgebras r q) =
      mapsOverInclusion (πM_O γO) q (cylinderAlgebras γO q) ≫ (pre (i₁M γO)).app C := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    dsimp only [mapsOverInclusion]
    rw [← Category.assoc, overMappingSpaceHomEquiv_val_eq_uncurry,
      overMappingSpaceHomEquiv_val_eq_uncurry]
    dsimp only [R, res₁, XSub, AlgM1, cylinderAlgebras, endpointAlgebras]
    erw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    rfl
  refine trivialKanFibrations_restrictOverIso
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2)
    (M₁Iso γO) hinc hproj hex (fun F hF ↦ ?_) hR
  constructor
  · intro h
    obtain ⟨t, ht, _⟩ := exists_mapsOverInclusion_app_eq (Q := cylinderAlgebras γO q) F hF h
    have hP := prop_of_mapsOverSubcomplex (Q := endpointAlgebras r q) (a := fst O (Δ[1] : SSet.{u})) (p := q)
      (R.app (op ⦋0⦌) t)
    have hval := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) t
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ht, functionSpaceVertexEquiv_pre] at hval
    rw [hval, Equiv.symm_apply_apply] at hP
    exact ⟨hP, (htest F hF hP).1 h⟩
  · rintro ⟨hP, hlim⟩
    exact (htest F hF hP).2 hlim

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Cofinal squares and the relative limit criterion -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (intervalMax trivialKanFibrations fullSubcategory overMappingSpaceHomEquiv)
open HigherToposTheory.PointwiseKanExtension (HasRelativeCommaLimits
  IsPointwiseRelativeRightKanExtension IsPointwiseRelativeLeftKanExtension)
open LeanFormalizations.Quasicategories (IsPointed)
open scoped CategoryTheory.Prod Simplicial

open HigherToposTheory.StronglySaturatedClasses
open HigherToposTheory (IsEquivalenceEdge nerveEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

private theorem nerveTriangleExt {D : Type u} [SmallCategory D] {a b : (Δ[2] : SSet.{u}) ⟶ nerve D}
    (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b)
    (h₂ : stdSimplex.δ 2 ≫ a = stdSimplex.δ 2 ≫ b) : a = b := by
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  refine SSet.Path.ext' fun i ↦ ?_
  change (nerve D).map (SimplexCategory.mkOfSucc i).op _ =
    (nerve D).map (SimplexCategory.mkOfSucc i).op _
  fin_cases i
  · change (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _ =
      (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _
    rw [SimplexCategory.mkOfSucc_zero_eq_δ]
    have hh := congrArg SSet.yonedaEquiv h₂
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hh
    exact hh
  · change (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _ =
      (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _
    rw [SimplexCategory.mkOfSucc_one_eq_δ]
    have hh := congrArg SSet.yonedaEquiv h₀
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hh
    exact hh

private theorem nerveSquareBottom {D : Type u} [SmallCategory D]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D)
    {x y : (nerve D) _⦋0⦌} (hl : squareLeftEdge σ = SSet.const x)
    (hr : squareRightEdge σ = SSet.const y) :
    squareBottomEdge σ = squareTopEdge σ := by
  let t := squareUpperTriangle.{u}
  let b := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
  have hu : t ≫ σ = t ≫ fst _ _ ≫ squareTopEdge σ := by
    apply nerveTriangleExt
    · rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) t, δ0_squareUpperTriangle]
      change squareRightEdge σ = _
      rw [hr]
      have hy := congrArg (fun f ↦ (SSet.const v0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f) hr
      simpa [squareRightEdge, squareTopEdge, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, SSet.comp_const, v0, v1] using hy.symm
    · rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) t, δ2_squareUpperTriangle]
      simp [squareTopEdge]
  have hd : t ≫ b ≫ σ = t ≫ snd _ _ ≫ squareBottomEdge σ := by
    apply nerveTriangleExt
    · rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) t, δ0_squareUpperTriangle]
      change squareRightEdge (b ≫ σ) = _
      simp [b, squareRightEdge, squareBottomEdge, ← Category.assoc]
    · rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) t, δ2_squareUpperTriangle]
      change squareTopEdge (b ≫ σ) = _
      rw [squareTopEdge_braiding, hl]
      have hx := congrArg (fun f ↦ (SSet.const v1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f) hl
      simpa [squareLeftEdge, squareTopEdge, squareBottomEdge, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, SSet.comp_const, v0, v1] using hx.symm
  have hu' := congrArg (fun f ↦ stdSimplex.δ (1 : Fin 3) ≫ f) hu
  have hd' := congrArg (fun f ↦ stdSimplex.δ (1 : Fin 3) ≫ f) hd
  dsimp only [t] at hu' hd'
  rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) squareUpperTriangle, δ1_squareUpperTriangle,
    ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] at hu'
  rw [← Category.assoc, ← Category.assoc (stdSimplex.δ _) squareUpperTriangle, δ1_squareUpperTriangle,
    ← Category.assoc _ (snd _ _), CartesianMonoidalCategory.lift_snd, Category.id_comp] at hd'
  exact hd'.symm.trans hu'

private theorem baseFacts {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {N K : FinitePointed.{u}} {β : N ⟶ K}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O)
    {x y : O _⦋0⦌} (hl : squareLeftEdge σ = SSet.const x)
    (hr : squareRightEdge σ = SSet.const y)
    (ht : IsInertEdge r (squareTopEdge σ))
    (htb : squareTopEdge σ ≫ r = nerveEdge β) :
    IsInertEdge r (squareBottomEdge σ) ∧ squareBottomEdge σ ≫ r = nerveEdge β ∧
      IsEquivalenceEdge (squareLeftEdge σ) ∧ squareLeftEdge σ ≫ r = nerveEdge (𝟙 N) ∧
      squareRightEdge σ ≫ r = nerveEdge (𝟙 K) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have hbot : squareBottomEdge σ ≫ r = nerveEdge β := by
    have hb := nerveSquareBottom (σ ≫ r) (x := r.app (op ⦋0⦌) x) (y := r.app (op ⦋0⦌) y)
      (by rw [squareLeftEdge, ← Category.assoc, ← squareLeftEdge, hl, SSet.const_comp])
      (by rw [squareRightEdge, ← Category.assoc, ← squareRightEdge, hr, SSet.const_comp])
    simpa only [squareTopEdge, squareBottomEdge, Category.assoc] using
      hb.trans (show squareTopEdge (σ ≫ r) = nerveEdge β by rw [squareTopEdge, ← Category.assoc]; exact htb)
  have hleft := δ_one_squareLeft_eq_δ_one_squareTop σ
  rw [hl, SSet.comp_const, δ_one_eq_const_δ_one] at hleft
  have hx := congrArg SSet.yonedaEquiv hleft
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hx
  have hright : stdSimplex.δ 1 ≫ squareRightEdge σ = stdSimplex.δ 0 ≫ squareTopEdge σ := by
    simp only [squareRightEdge, squareTopEdge, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [hr, SSet.comp_const, δ_zero_eq_const_δ_zero] at hright
  have hy := congrArg SSet.yonedaEquiv hright
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
  refine ⟨⟨ht.1.imp ?_, ?_⟩, hbot, hl.symm ▸ HigherToposTheory.isEquivalenceEdge_const x, ?_, ?_⟩
  · rintro A ⟨B, f, hf, hi⟩
    exact ⟨B, f, hbot.trans (htb.symm.trans hf), hi⟩
  · let H : SSet.Homotopy (squareTopEdge σ) (squareBottomEdge σ) :=
      { h := σ
        h₀ := rfl
        h₁ := rfl
        rel := by ext d z; exact z.1.2.elim }
    have hH : ∀ a, IsIso (HomotopyCategory.homMk (homEdge H a)) := by
      intro a
      rw [← isEquivalenceEdge_edge_iff, homEdge_yoneda]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
      fin_cases i
      · change IsEquivalenceEdge (squareLeftEdge σ)
        rw [hl]; exact HigherToposTheory.isEquivalenceEdge_const x
      · change IsEquivalenceEdge (squareRightEdge σ)
        rw [hr]; exact HigherToposTheory.isEquivalenceEdge_const y
    simpa only [Category.id_comp] using
      (isCocartesianEdge_comp_iff_of_homotopy (q := r) H hH (𝟙 _)).1 (by simpa using ht.2)
  · rw [hl, SSet.const_comp, hx, nerveEdge_δ_one_app htb]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq N).symm).symm
  · rw [hr, SSet.const_comp, hy, nerveEdge_δ_zero_app htb]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq K).symm).symm

open HigherToposTheory (horn22LeftConeIsoSquare simplicialLeftConeFunctor)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsLeftCofinal IsInitial)
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private theorem cofinalSquares (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    ∀ X : (KO r : SSet.{u}) _⦋0⦌,
      let z := (i₀M γO).app (op ⦋0⦌) X
      ∃ (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z)
        (N K : FinitePointed.{u}) (β : N ⟶ K),
        let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
          inducedRightCommaCone (P₁ γO) (πM_O γO) z
        IsLeftCofinal c ∧ FinitePointed.IsInert β ∧
        IsInertEdge r (squareTopEdge σ) ∧ squareTopEdge σ ≫ r = nerveEdge β ∧
        IsInertEdge r (squareBottomEdge σ) ∧ squareBottomEdge σ ≫ r = nerveEdge β ∧
        IsEquivalenceEdge (squareLeftEdge σ) ∧ squareLeftEdge σ ≫ r = nerveEdge (𝟙 N) ∧
        squareRightEdge σ ≫ r = nerveEdge (𝟙 K) ∧
        ∃ g : (Δ[1] : SSet.{u}) ⟶ O, horn₂₂.ι₁₂ ≫ c ≫ rightCommaTarget (P₁ γO) z ≫
          (fullSubcategory _ _).ι = lift g (SSet.const v1) ≫ i₁M γO := by
  intro X z
  obtain ⟨Y, βt, hβt, hβ, hβr, _⟩ := exists_initial_fiber_zero hr hPt sSec hsSec γO hγO X
  obtain ⟨γt, hγt, hγ⟩ := exists_initial_fiber_one sSec hsSec γO hγO X
  obtain ⟨c, g, hc, hR, _, ht, hl, _, _, hg⟩ :=
    exists_cofinalCommaSquare γO X βt hβt γt hγt
  let S := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
    rightCommaCone (P₁ γO) z
  let α := (functionSpaceVertexEquiv Δ[1] O).symm X.1
  let f := ComposableArrows.arrowEquiv (r.app (op ⦋1⦌) (SSet.yonedaEquiv α))
  refine ⟨c, _, _, semiInertPushoutMap f.hom, ?_⟩
  intro σ
  have hs : σ = S ≫ πM_O γO := by
    dsimp only [σ, S, inducedRightCommaCone, rightCommaCone]
    rw [Category.assoc]
    exact congrArg (horn22LeftConeIsoSquare.inv ≫ ·)
      (Category.assoc (simplicialLeftConeFunctor.map c) (rightCommaCone (P₁ γO) z) (πM_O γO)).symm
  have ht' : squareTopEdge σ = SSet.yonedaEquiv.symm βt.edge ≫ e₁ r := by
    rw [hs, squareTopEdge, ← Category.assoc, ← squareTopEdge, πM_O, ← Category.assoc, ht]
  have hl' : squareLeftEdge σ = SSet.const ((e₁ r).app (op ⦋0⦌) X) := by
    rw [hs, squareLeftEdge, ← Category.assoc, ← squareLeftEdge, πM_O, ← Category.assoc, hl]
    exact hγ
  have hr' : squareRightEdge σ = SSet.const Y := by
    rw [hs, squareRightEdge, ← Category.assoc, ← squareRightEdge, hR]
    rw [Category.assoc, πM_O, ← Category.assoc (i₁M γO), i₁M_rM, hγ₁,
      CartesianMonoidalCategory.lift_fst]
  rw [← ht'] at hβ hβr
  obtain ⟨hb, hbr, hle, hlr, hrr⟩ := baseFacts σ hl' hr' hβ hβr
  exact ⟨hc, isInert_semiInertPushoutMap _, hβ, hβr, hb, hbr, hle, hlr, hrr, g, hg⟩

open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)

private theorem squareLimitCriterion
    {γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})}
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {F : M γO ⟶ C} (hF : F ≫ q = πM_O γO)
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (hp : IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const v1) ≫ i₁M γO ≫ F))
    (z : (M γO) _⦋0⦌) (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z)
    (hc : IsLeftCofinal c) (N K : FinitePointed.{u}) (β : N ⟶ K) (hβ : FinitePointed.IsInert β) :
    let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
      rightCommaCone (P₁ γO) z
    ∀ (x y : O _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ O),
      squareLeftEdge σ ≫ πM_O γO = SSet.const x →
      squareRightEdge σ ≫ πM_O γO = SSet.const y →
      IsInertEdge r (squareTopEdge σ ≫ πM_O γO) →
      (squareTopEdge σ ≫ πM_O γO) ≫ r = nerveEdge β →
      squareBottomEdge σ = lift g (SSet.const v1) ≫ i₁M γO →
      (IsRelativeLimitDiagram q (inducedRightCommaCone (P₁ γO) F z) ↔
        IsInertEdge (q ≫ r) (squareTopEdge σ ≫ F) ∧
          ∀ (i : ULift.{u} (Fin N.arity)), β.toFun (some i) = none →
          ∀ (d a : (Δ[1] : SSet.{u}) ⟶ C),
            stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ (squareLeftEdge σ ≫ F) →
            IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
            IsCompositeTriangle (squareLeftEdge σ ≫ F) d a → IsInertEdge (q ≫ r) a) := by
  intro σ x y g hl hr' ht htr hb
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hv : squareBottomEdge (σ ≫ πM_O γO) = g := by
    rw [squareBottomEdge, ← Category.assoc, ← squareBottomEdge, hb, Category.assoc,
      πM_O, ← Category.assoc (i₁M γO), i₁M_rM, hγ₁, CartesianMonoidalCategory.lift_fst]
  have ht' : squareTopEdge (σ ≫ πM_O γO) = squareTopEdge σ ≫ πM_O γO :=
    (Category.assoc _ _ _).symm
  obtain ⟨hg, hbr, hle, hlr, _⟩ := baseFacts (σ ≫ πM_O γO)
    ((Category.assoc _ _ _).symm.trans hl)
    ((Category.assoc _ _ _).symm.trans hr') (ht'.symm ▸ ht) ((congrArg (· ≫ r) ht').trans htr)
  have hbot : IsInertEdge (q ≫ r) (squareBottomEdge (σ ≫ F)) := by
    rw [hv] at hg
    have h := hp.2 g hg
    rw [squareBottomEdge, ← Category.assoc, ← squareBottomEdge, hb, Category.assoc]
    simpa only [← Category.assoc g, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      SSet.comp_const] using h
  have hbotr : squareBottomEdge (σ ≫ F) ≫ q ≫ r = nerveEdge β := by
    simp only [squareBottomEdge, Category.assoc] at hbr ⊢
    rw [← Category.assoc F, hF, πM_O, Category.assoc (rM γO)]
    exact hbr
  have hlim := inertSquare_isRelativeLimitDiagram_iff hr hs hq hβ (σ ≫ F)
    (by rw [Category.assoc, hF, ht']; exact ht)
    (by rw [Category.assoc, hF, ht']; exact htr)
    hbot hbotr (by rw [Category.assoc, hF]; exact hle)
    (by rw [Category.assoc, hF]; exact hlr)
  refine (isRelativeLimitDiagram_iff_of_isLeftCofinal q hc
    (inducedRightCommaCone (P₁ γO) F z)).trans ?_
  have hh : horn22LeftConeIsoSquare.hom ≫ σ ≫ F =
      simplicialLeftConeFunctor.map c ≫ inducedRightCommaCone (P₁ γO) F z := by
    rw [← Category.assoc, show horn22LeftConeIsoSquare.hom ≫ σ = _ from
      Iso.hom_inv_id_assoc _ _]
    exact Category.assoc _ (rightCommaCone (P₁ γO) z) F
  erw [← hh, hlim]
  simp only [squareTopEdge, squareLeftEdge, Category.assoc]

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Existence of the right comma limits -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (fullSubcategory simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeFunctor IsEquivalenceEdge nerveEdge bookCospanInSquare
  bookCospanInSquare_second horn22LeftConeIsoSquare)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge
  squareRightEdge)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private theorem hasRelativeCommaLimits_of_cospans [InnerFibration q]
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (hdata : ∀ X : (KO r : SSet.{u}) _⦋0⦌,
      let z := (i₀M γO).app (op ⦋0⦌) X
      ∃ (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z)
        (N K : FinitePointed.{u}) (β : N ⟶ K),
        let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
          inducedRightCommaCone (P₁ γO) (πM_O γO) z
        IsLeftCofinal c ∧ FinitePointed.IsInert β ∧
        IsInertEdge r (squareTopEdge σ) ∧ squareTopEdge σ ≫ r = nerveEdge β ∧
        IsInertEdge r (squareBottomEdge σ) ∧ squareBottomEdge σ ≫ r = nerveEdge β ∧
        IsEquivalenceEdge (squareLeftEdge σ) ∧ squareLeftEdge σ ≫ r = nerveEdge (𝟙 N) ∧
        squareRightEdge σ ≫ r = nerveEdge (𝟙 K) ∧
        ∃ g : (Δ[1] : SSet.{u}) ⟶ O, horn₂₂.ι₁₂ ≫ c ≫ rightCommaTarget (P₁ γO) z ≫
          (fullSubcategory _ _).ι = lift g (SSet.const v1) ≫ i₁M γO)
    (F₁ : (fullSubcategory (M γO) (P₁ γO) : SSet.{u}) ⟶ C)
    (hF : F₁ ≫ q = (fullSubcategory (M γO) (P₁ γO)).ι ≫ πM_O γO)
    (hend : endpointAlgebras r q ((M₁Iso γO).inv ≫ F₁)) :
    HasRelativeCommaLimits (P₁ γO) F₁ q (πM_O γO) := by
  have hinc : (M₁Iso γO).inv ≫ (fullSubcategory (M γO) (P₁ γO)).ι = i₁M γO := by
    dsimp only [M₁Iso]; exact Subcomplex.lift_ι _ _
  have hproj : i₁M γO ≫ πM_O γO = fst O (Δ[1] : SSet.{u}) := by
    rw [πM_O, ← Category.assoc, i₁M_rM, hγ₁]
  have hex (X : (KO r : SSet.{u}) _⦋0⦌) :
      let z := (i₀M γO).app (op ⦋0⦌) X
      ∃ t : simplicialLeftCone (rightCommaLink (P₁ γO) z) ⟶ C,
        IsRelativeCommaLimit (P₁ γO) F₁ q (πM_O γO) t := by
    intro z
    obtain ⟨c, N, K, β, hc, hβ, ht, htr, hb, hbr, hl, hlr, hrr, g, hg⟩ := hdata X
    let G := rightCommaCone (P₁ γO) z ≫ πM_O γO
    let H := rightCommaTarget (P₁ γO) z ≫ F₁
    let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫ G
    have hbase : H ≫ q = simplicialLeftConeDiagram.app _ ≫ G := by
      rw [show H = rightCommaTarget (P₁ γO) z ≫ F₁ from rfl, Category.assoc, hF]
      exact (diagram_rightCommaCone_assoc _ _ _).symm
    have hcq : (c ≫ H) ≫ q = bookCospanInSquare ≫ σ := by
      dsimp only [σ, bookCospanInSquare]
      erw [Category.assoc, hbase, Category.assoc, Iso.hom_inv_id_assoc]
      exact simplicialLeftConeDiagram.naturality_assoc c G
    have hge : horn₂₂.ι₁₂ ≫ c ≫ rightCommaTarget (P₁ γO) z =
        g ≫ lift (𝟙 O) (SSet.const v1) ≫ (M₁Iso γO).inv := by
      apply (cancel_mono (fullSubcategory (M γO) (P₁ γO)).ι).1
      rw [Category.assoc, Category.assoc, hg, Category.assoc, Category.assoc, hinc,
        ← Category.assoc g, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    have hg' : g = squareBottomEdge σ := by
      have h : horn₂₂.ι₁₂ ≫ (c ≫ H) ≫ q = g := by
        dsimp only [H]
        rw [Category.assoc c, Category.assoc (rightCommaTarget _ _), hF,
          reassoc_of% hg, hproj, CartesianMonoidalCategory.lift_fst]
      rw [hcq, ← Category.assoc, bookCospanInSquare_second] at h
      exact h.symm
    have hinert : IsInertEdge (q ≫ r) (horn₂₂.ι₁₂ ≫ c ≫ H) := by
      have hi : IsInertEdge r g := hg'.symm ▸ hb
      dsimp only [H]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ c, hge, Category.assoc,
        Category.assoc]
      exact hend.2.2 g hi
    obtain ⟨d, hd, hdq, hlim⟩ :=
      exists_inertSquare_isRelativeLimitDiagram hr hs hq hβ σ ht htr hb hbr hl hlr hrr
        (c ≫ H) hcq hinert
    have hd' : d ≫ q = simplicialLeftConeFunctor.map c ≫ G := by
      rw [hdq]; dsimp only [σ]
      erw [Iso.hom_inv_id_assoc]
      rfl
    obtain ⟨t, ht₁, ht₂, ht₃⟩ := exists_leftCone_extension_of_isLeftCofinal
      q hc d H G hd hd' hbase hlim
    exact ⟨t, ht₁, ht₂, ht₃⟩
  have hout (x : OutsideVertex (P₁ γO)) :
      ∃ t : simplicialLeftCone (rightCommaLink (P₁ γO) x.val) ⟶ C,
        IsRelativeCommaLimit (P₁ γO) F₁ q (πM_O γO) t := by
    have hx := HigherAlgebra.AdjointableDiagrams.CartesianCylinder.projection_eq_zero
      γO x.val x.property
    let y : (fullSubcategory (M γO) (P₀ γO) : SSet.{u}) _⦋0⦌ :=
      ⟨x.val, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 hx⟩
    have hy : (i₀M γO).app (op ⦋0⦌) ((M₀Iso γO).hom.app (op ⦋0⦌) y) = x.val := by
      have h : (M₀Iso γO).hom ≫ i₀M γO = (fullSubcategory (M γO) (P₀ γO)).ι := by
        have hinv : (M₀Iso γO).inv ≫ (fullSubcategory (M γO) (P₀ γO)).ι = i₀M γO := by
          dsimp only [M₀Iso]
          exact Subcomplex.lift_ι _ _
        rw [← hinv, Iso.hom_inv_id_assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
    rw [← hy]
    exact hex _
  choose d hd using hout
  have hp := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_strictExtension_of_outsideRelativeCommaLimits
    (P₁ γO) F₁ q (πM_O γO) hp hF d hd
  refine IsPointwiseRelativeRightKanExtension.hasRelativeCommaLimits _ _ _ _ (F := F)
    ⟨h₁, h₂, fun x ↦ ?_⟩
  by_cases hx : P₁ γO (vertexAt x 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included _ _ _ _ hx
  · rw [h₃ ⟨x, hx⟩]
    exact (hd ⟨x, hx⟩).isLimit

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Coordinates hit by a semi-inert operation -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (intervalMax fullSubcategory IsEquivalenceEdge IsCocartesianEdge nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsPointwiseRelativeLeftKanExtension)
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory (evalAtVertex)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

omit [O.Quasicategory] in
private theorem projectionTriangleOver {a b c : (Δ[1] : SSet.{u}) ⟶ O}
    {L N K : FinitePointed.{u}} {f : L ⟶ N} {g : N ⟶ K} (h : IsCompositeTriangle a b c)
    (ha : a ≫ r = nerveEdge f) (hb : b ≫ r = nerveEdge g) : c ≫ r = nerveEdge (f ≫ g) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  obtain ⟨x, y, z, e, d, k, t, ht⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ)
  have h₂ : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    rw [← t.d₂, ht, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  have h₀ : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm d.edge := by
    rw [← t.d₀, ht, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  have h₁ : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm k.edge := by
    rw [← t.d₁, ht, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  rw [h₂] at ha
  rw [h₀] at hb
  rw [h₁]
  exact (symm_edge_comp_eq_nerveEdge_iff k _).2
    (EdgeOver.comp t ((symm_edge_comp_eq_nerveEdge_iff e _).1 ha)
      ((symm_edge_comp_eq_nerveEdge_iff d _).1 hb))

private theorem projectionTriangleInert {a b c : (Δ[1] : SSet.{u}) ⟶ O}
    (h : IsCompositeTriangle a b c) (ha : IsInertEdge r a) (hb : IsInertEdge r b) :
    IsInertEdge r c := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact isInertEdge_of_simplex σ ha hb

omit [O.Quasicategory] in
private theorem projectionConstOver {N : FinitePointed.{u}} {x : O _⦋0⦌}
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ O) ≫ r = nerveEdge (𝟙 N) := by
  rw [const_eq_yonedaEquiv_symm_edgeId]
  exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (EdgeOver.id hx)

omit [O.Quasicategory] in
private theorem diagonalProjectionTriangles
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    {X : (KO r : SSet.{u}) _⦋0⦌} {Y : O _⦋0⦌}
    (w : Edge X (δ.app (op ⦋0⦌) Y)) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ O,
      IsCompositeTriangle ((functionSpaceVertexEquiv Δ[1] O).symm X.1)
        (SSet.yonedaEquiv.symm w.edge ≫ e₁ r) d ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm w.edge ≫ e₀ r) (SSet.const Y) d := by
  let W := SSet.yonedaEquiv.symm w.edge
  have hw₀ : W.app (op ⦋0⦌) v0 = X := by
    have h := w.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h
    have hh := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hh
  have hw₁ : W.app (op ⦋0⦌) v1 = δ.app (op ⦋0⦌) Y := by
    have h := w.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h
    have hh := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hh
  have hA : HigherToposTheory.PullbackStableSaturation.arrowAt (W ≫ (KO r).ι) v0 =
      (functionSpaceVertexEquiv Δ[1] O).symm X.1 := by
    rw [HigherToposTheory.PullbackStableSaturation.arrowAt, NatTrans.comp_app,
      ConcreteCategory.comp_apply, hw₀]
    rfl
  have hB : HigherToposTheory.PullbackStableSaturation.arrowAt (W ≫ (KO r).ι) v1 =
      SSet.const Y := by
    rw [HigherToposTheory.PullbackStableSaturation.arrowAt, NatTrans.comp_app,
      ConcreteCategory.comp_apply, hw₁]
    change (functionSpaceVertexEquiv Δ[1] O).symm ((δ ≫ (KO r).ι).app (op ⦋0⦌) Y) = _
    rw [hδ, HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app,
      uncurry_curry, CartesianMonoidalCategory.lift_snd]
  obtain ⟨d, h₁, h₂⟩ := HigherToposTheory.PullbackStableSaturation.exists_square_composite_triangles
    (W ≫ (KO r).ι)
  rw [hA] at h₁
  rw [hB] at h₂
  change IsCompositeTriangle _ (W ≫ e₁ r) d at h₁
  change IsCompositeTriangle (W ≫ e₀ r) (SSet.const Y) d at h₂
  exact ⟨d, h₁, h₂⟩

/-- An inert map into a diagonal object can project only to a coordinate in the image. -/
private theorem inertDiagonal_image
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    {X : (KO r : SSet.{u}) _⦋0⦌} {Y : O _⦋0⦌}
    {L N : FinitePointed.{u}} {α : L ⟶ N}
    (hα : (functionSpaceVertexEquiv Δ[1] O).symm X.1 ≫ r = nerveEdge α)
    {i : ULift.{u} (Fin N.arity)}
    (a : Edge X (δ.app (op ⦋0⦌) Y))
    (ha : IsInertEdgeKO r (SSet.yonedaEquiv.symm a.edge))
    (ha' : SSet.yonedaEquiv.symm a.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N i)) :
    (semiInertPushoutMap α).toFun (some i) = none := by
  obtain ⟨d, h₁, h₂⟩ := diagonalProjectionTriangles δ hδ a
  have hd : d ≫ r = nerveEdge (α ≫ FinitePointed.ρ N i) :=
    projectionTriangleOver h₁ hα (by rw [Category.assoc]; exact ha')
  have hi := HigherAlgebra.Operad.isInert_of_isInertEdge
    (projectionTriangleInert h₂ ha.1 (HigherAlgebra.Operad.isInertEdge_const _ Y)) hd
  obtain ⟨x, hx, -⟩ := hi ⟨0⟩
  have hx' := (FinitePointed.comp_ρ_toFun_eq_some_iff α i ⟨0⟩ x).1 hx
  apply (semiInertPushoutMap_toFun_eq_none_iff α i).2
  cases x with
  | none => rw [α.map_point] at hx'; contradiction
  | some j => exact ⟨j, hx'⟩

private theorem inertKO_to_diagonal
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    {X : (KO r : SSet.{u}) _⦋0⦌} {Y : O _⦋0⦌}
    {L N : FinitePointed.{u}} {α : L ⟶ N}
    (hα : (functionSpaceVertexEquiv Δ[1] O).symm X.1 ≫ r = nerveEdge α)
    (hsemi : FinitePointed.atMostOnePreimage α)
    {i : ULift.{u} (Fin L.arity)} {j : ULift.{u} (Fin N.arity)}
    (hij : α.toFun (some i) = some j)
    (w : Edge X (δ.app (op ⦋0⦌) Y))
    (hw : IsInertEdge r (SSet.yonedaEquiv.symm w.edge ≫ e₁ r))
    (hw' : SSet.yonedaEquiv.symm w.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N j)) :
    IsInertEdgeKO r (SSet.yonedaEquiv.symm w.edge) ∧
    SSet.yonedaEquiv.symm w.edge ≫ e₀ r ≫ r = nerveEdge (FinitePointed.ρ L i) := by
  let W := SSet.yonedaEquiv.symm w.edge
  obtain ⟨d, h₁, h₂⟩ := diagonalProjectionTriangles δ hδ w
  have hd : d ≫ r = nerveEdge (FinitePointed.ρ L i) := by
    rw [← comp_ρ_eq_ρ_of_semiInert hsemi hij]
    exact projectionTriangleOver h₁ hα (by rw [Category.assoc]; exact hw')
  have hdIn : IsInertEdge r d := by
    have hx : SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm X.1) :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 X.2
    obtain ⟨σ, ht₂, ht₀, ht₁⟩ := h₁
    rw [← ht₁]
    exact hx.2 σ ht₂ (ht₀.symm ▸ hw) ⟨L, _, _, ht₁.symm ▸ hd, FinitePointed.isInert_ρ L i⟩
  have hY : HigherToposTheory.PullbackStableSaturation.endpoint (W ≫ e₀ r) 1 = Y := by
    have h := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.middle_eq h₂
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.comp_const] at h
    have hh := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hh
  have ht := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.id_right (W ≫ e₀ r)
  rw [hY] at ht
  have hu := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.compare_long h₂ ht
  refine ⟨⟨projectionTriangleInert hu hdIn (HigherAlgebra.Operad.isInertEdge_const _ _), hw⟩, ?_⟩
  have hy : r.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    have he := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.target_eq h₂
    have hh := congrArg (fun u ↦ u ≫ r) he
    rw [SSet.comp_const, SSet.const_comp, Category.assoc, hd] at hh
    have h := congrArg SSet.yonedaEquiv hh
    rw [SSet.yonedaEquiv_const] at h
    exact h.trans (nerve.edgeMk (FinitePointed.ρ L i)).tgt_eq
  rw [← Category.assoc]
  have hconst : HigherToposTheory.PullbackStableSaturation.endpoint
      (SSet.const Y : (Δ[1] : SSet.{u}) ⟶ O) 1 = Y := by
    change (SSet.const Y : (Δ[1] : SSet.{u}) ⟶ O).app (op ⦋0⦌) v1 = Y
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
    simp [SSet.const, h]
  rw [hconst] at hu
  simpa only [Category.comp_id] using projectionTriangleOver hu hd (projectionConstOver hy)

private theorem projectionLift
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    {X : (KO r : SSet.{u}) _⦋0⦌} {Y : O _⦋0⦌}
    {L N : FinitePointed.{u}} {α : L ⟶ N}
    (hα : (functionSpaceVertexEquiv Δ[1] O).symm X.1 ≫ r = nerveEdge α)
    (hsemi : FinitePointed.atMostOnePreimage α)
    {i : ULift.{u} (Fin L.arity)} {j : ULift.{u} (Fin N.arity)}
    (hij : α.toFun (some i) = some j)
    (γt : Edge X (δ.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X)))
    (hγt : SSet.yonedaEquiv.symm γt.edge ≫ e₁ r = SSet.const ((e₁ r).app (op ⦋0⦌) X))
    (g : Edge ((e₁ r).app (op ⦋0⦌) X) Y) (hg : IsCocartesianLift r g (FinitePointed.ρ N j))
    {w : Edge X (δ.app (op ⦋0⦌) Y)} (τ : γt.CompStruct (g.map δ) w) :
    IsInertEdgeKO r (SSet.yonedaEquiv.symm (g.map δ).edge) ∧
    IsInertEdgeKO r (SSet.yonedaEquiv.symm w.edge) ∧
    SSet.yonedaEquiv.symm w.edge ≫ e₀ r ≫ r = nerveEdge (FinitePointed.ρ L i) ∧
    SSet.yonedaEquiv.symm w.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N j) := by
  have hev₀ : δ ≫ e₀ r = 𝟙 O := by
    rw [e₀, ← Category.assoc, hδ, HigherToposTheory.comp_evalAtVertex, uncurry_curry,
      CartesianMonoidalCategory.lift_snd]
  have hev₁ : δ ≫ e₁ r = 𝟙 O := by
    rw [e₁, ← Category.assoc, hδ, HigherToposTheory.comp_evalAtVertex, uncurry_curry,
      CartesianMonoidalCategory.lift_snd]
  have h₀ : SSet.yonedaEquiv.symm (g.map δ).edge ≫ e₀ r = SSet.yonedaEquiv.symm g.edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hev₀, Category.comp_id]
  have h₁ : SSet.yonedaEquiv.symm (g.map δ).edge ≫ e₁ r = SSet.yonedaEquiv.symm g.edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hev₁, Category.comp_id]
  have hgin : IsInertEdge r (SSet.yonedaEquiv.symm g.edge) :=
    isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N j, hg⟩
  refine ⟨⟨h₀.symm ▸ hgin, h₁.symm ▸ hgin⟩, ?_⟩
  have ht : IsCompositeTriangle (SSet.yonedaEquiv.symm γt.edge ≫ e₁ r)
      (SSet.yonedaEquiv.symm (g.map δ).edge ≫ e₁ r) (SSet.yonedaEquiv.symm w.edge ≫ e₁ r) := by
    refine ⟨SSet.yonedaEquiv.symm τ.simplex ≫ e₁ r, ?_, ?_, ?_⟩
    · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
    · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
    · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]
  rw [hγt, h₁] at ht
  have hw : SSet.yonedaEquiv.symm w.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N j) := by
    rw [← Category.assoc]
    simpa only [Category.id_comp] using projectionTriangleOver ht
      (projectionConstOver hg.1.source) ((symm_edge_comp_eq_nerveEdge_iff g _).2 hg.1)
  obtain ⟨h₁', h₂'⟩ := inertKO_to_diagonal δ hδ hα hsemi hij w
    (projectionTriangleInert ht (HigherAlgebra.Operad.isInertEdge_const _ _) hgin) hw
  exact ⟨h₁', h₂', hw⟩

omit [O.Quasicategory] in
private theorem targetOverProjection {X : (KO r : SSet.{u}) _⦋0⦌}
    {L N : FinitePointed.{u}} {α : L ⟶ N}
    (hα : (functionSpaceVertexEquiv Δ[1] O).symm X.1 ≫ r = nerveEdge α) :
    r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X) = ComposableArrows.mk₀ N := by
  have h := HigherToposTheory.PullbackStableSaturation.arrowAt_endpoint (KO r).ι X 1
  change ((functionSpaceVertexEquiv Δ[1] O).symm X.1).app (op ⦋0⦌) v1 =
    (e₁ r).app (op ⦋0⦌) X at h
  rw [← h]
  have he := congrArg (fun u ↦ u.app (op ⦋0⦌) v1) hα
  refine he.trans ?_
  have he' := congrArg SSet.yonedaEquiv
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) v1 (nerveEdge α))
  rw [SSet.yonedaEquiv_const, ← stdSimplex.δ_zero_eq_const] at he'
  exact he'.symm.trans (nerve.edgeMk α).tgt_eq

private theorem cylinderLeftProjection [InnerFibration q]
    (hr : IsInfinityOperad r)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hdiag : (lift (𝟙 O) (SSet.const v1) ≫ γO) ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO) (hAlg : cylinderAlgebras γO q F)
    (X : (KO r : SSet.{u}) _⦋0⦌) {L N : FinitePointed.{u}} {α : L ⟶ N}
    (hα : (functionSpaceVertexEquiv Δ[1] O).symm X.1 ≫ r = nerveEdge α)
    (hsemi : FinitePointed.atMostOnePreimage α)
    (γt : Edge X ((lift (𝟙 O) (SSet.const v1) ≫ γO).app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X)))
    (hγt : SSet.yonedaEquiv.symm γt.edge ≫ e₁ r = SSet.const ((e₁ r).app (op ⦋0⦌) X))
    (l : (Δ[1] : SSet.{u}) ⟶ M γO)
    (hl : IsCompositeTriangle (SSet.yonedaEquiv.symm γt.edge ≫ i₀M γO)
      (crossEdgeOver γO ((e₁ r).app (op ⦋0⦌) X, v1)).left l) :
    ∀ (i : ULift.{u} (Fin N.arity)), (semiInertPushoutMap α).toFun (some i) = none →
      ∀ (d c : (Δ[1] : SSet.{u}) ⟶ C),
        stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ l ≫ F →
        IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
        IsCompositeTriangle (l ≫ F) d c → IsInertEdge (q ≫ r) c := by
  intro i hi d c _ hd hd' hc
  obtain ⟨k, hk⟩ := (semiInertPushoutMap_toFun_eq_none_iff α i).1 hi
  let δ := lift (𝟙 O) (SSet.const v1) ≫ γO
  let Z := (e₁ r).app (op ⦋0⦌) X
  let u := (crossEdgeOver γO (Z, v1)).left
  let P := i₀M γO ≫ F
  have hP : P ≫ q = e₁ r := by
    dsimp only [P]
    rw [Category.assoc, hF, πM_O, ← Category.assoc, i₀M_rM, Category.id_comp]
  have hN := targetOverProjection hα
  obtain ⟨Y, g, hg⟩ := hr.1 N _ (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) Z hN
  obtain ⟨w, ⟨τ⟩⟩ := exists_compStruct γt (g.map δ)
  obtain ⟨hg', hw, -, hw'⟩ := projectionLift δ hdiag hα hsemi hk γt hγt g hg τ
  have hdi : IsCocartesianLift (q ≫ r) ((g.map δ).map P) (FinitePointed.ρ N i) := by
    rw [show (g.map δ).map P = g.map (δ ≫ P) from rfl]
    constructor
    · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      have h₁ : δ ≫ e₁ r = 𝟙 O := by
        rw [e₁, ← Category.assoc, hdiag, HigherToposTheory.comp_evalAtVertex,
          uncurry_curry, CartesianMonoidalCategory.lift_snd]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
        ← Category.assoc P, hP, ← Category.assoc δ, h₁, Category.id_comp]
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 hg.1
    · have h := (hAlg.2 _ hg').2
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc] at h
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact h
  have hfi : IsCocartesianLift (q ≫ r) (w.map P) (FinitePointed.ρ N i) := by
    constructor
    · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, ← Category.assoc P, hP]
      exact hw'
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hAlg.2 _ hw).2
  let b := γt.map P
  have hb : SSet.yonedaEquiv.symm b.edge = (SSet.yonedaEquiv.symm γt.edge ≫ i₀M γO) ≫ F := by
    dsimp only [b, P]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  have hlF : IsCompositeTriangle (SSet.yonedaEquiv.symm b.edge) (u ≫ F) (l ≫ F) := by
    rw [hb]
    obtain ⟨s, h₂, h₀, h₁⟩ := hl
    exact ⟨s ≫ F, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₂),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₀),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₁)⟩
  obtain ⟨t, h₂, h₀⟩ := HigherToposTheory.PullbackStableSaturation.exists_triangle (u ≫ F) d
    ((HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.target_eq hlF).trans
      (HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.middle_eq hc))
  let d₀ := stdSimplex.δ 1 ≫ t
  have ht : IsCompositeTriangle (u ≫ F) d d₀ := ⟨t, h₂, h₀, rfl⟩
  have hu : IsInertEdge (q ≫ r) (u ≫ F) := isInertEdge_of_isEquivalenceEdge
    ((isPointwiseRelativeLeftKanExtension_P₀_iff γO hF).1 hAlg.1 (Z, v1))
  have hb' : SSet.yonedaEquiv.symm b.edge ≫ q ≫ r = nerveEdge (𝟙 N) := by
    dsimp only [b]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, ← Category.assoc P,
      hP, ← Category.assoc, hγt]
    exact projectionConstOver hN
  have hbc := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.assoc hlF hc ht
  have hu' : (u ≫ F) ≫ q ≫ r = nerveEdge (𝟙 N) := by
    have h₁ : δ ≫ e₁ r = 𝟙 O := by
      rw [e₁, ← Category.assoc, hdiag, HigherToposTheory.comp_evalAtVertex,
        uncurry_curry, CartesianMonoidalCategory.lift_snd]
    have hbase : u ≫ F ≫ q = SSet.const Z := by
      have hδZ : (e₁ r).app (op ⦋0⦌) (γO.app (op ⦋0⦌) (Z, v1)) = Z := by
        exact congrArg (fun f : O ⟶ O ↦ f.app (op ⦋0⦌) Z) h₁
      have hu₀ : u ≫ rM γO = SSet.const (γO.app (op ⦋0⦌) (Z, v1)) :=
        crossEdgeOver_base_eq γO (Z, v1)
      rw [hF, πM_O, ← Category.assoc, hu₀, SSet.const_comp, hδZ]
    rw [Category.assoc, ← Category.assoc F, ← Category.assoc u, hbase]
    exact projectionConstOver hN
  have hd₀ : d₀ ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) := by
    simpa only [Category.id_comp] using projectionTriangleOver ht hu' hd'
  exact isInertEdge_squareLeft_comp_ρ i _ hdi _ hfi b ⟨τ.map P⟩ _ _ d₀ c
    (HigherAlgebra.Operad.isInertEdge_const _ _).2
    (HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.id_left _)
    hb' (b.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    (HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.middle_eq hbc).symm
    (projectionTriangleInert ht hu hd) hd₀ hbc

omit [O.Quasicategory] in
private theorem semiInertData (X : (KO r : SSet.{u}) _⦋0⦌) :
    let a := (functionSpaceVertexEquiv Δ[1] O).symm X.1
    let α := ComposableArrows.arrowEquiv (r.app (op ⦋1⦌) (SSet.yonedaEquiv a))
    a ≫ r = nerveEdge α.hom ∧ FinitePointed.atMostOnePreimage α.hom := by
  intro a α
  constructor
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm.trans
      (Equiv.apply_symm_apply _ _).symm
  · have h : SemiInertEdgeMap r a := (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 X.2
    have h' : SemiInertEdgeMap r (SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv a)).edge) := by
      change SemiInertEdgeMap r (SSet.yonedaEquiv.symm (SSet.yonedaEquiv a))
      rwa [Equiv.symm_apply_apply]
    exact ((semiInertEdgeMap_iff_isSemiInertEdge (Edge.mk' (SSet.yonedaEquiv a))).1 h').1

private theorem exists_inertCoordinate (hr : IsInfinityOperad r)
    (hPt : LeanFormalizations.Quasicategories.IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (X : (KO r : SSet.{u}) _⦋0⦌) {N : FinitePointed.{u}}
    (hX : r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X) = ComposableArrows.mk₀ N)
    (i : ULift.{u} (Fin N.arity)) :
    ∃ (t : Fin 2) (Y : O _⦋0⦌)
      (a : Edge X ((lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ γO).app (op ⦋0⦌) Y)),
      IsInertEdgeKO r (SSet.yonedaEquiv.symm a.edge) ∧
      SSet.yonedaEquiv.symm a.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N i) := by
  let α := ComposableArrows.arrowEquiv
    (r.app (op ⦋1⦌) (SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] O).symm X.1)))
  obtain ⟨ha, hsemi⟩ := semiInertData X
  obtain rfl : N = α.right := congrArg
    (fun s : ComposableArrows FinitePointed.{u} 0 ↦ s.obj 0)
    (hX.symm.trans (targetOverProjection ha))
  let β := semiInertPushoutMap α.hom
  cases hi : β.toFun (some i) with
  | none =>
    obtain ⟨k, hk⟩ := (semiInertPushoutMap_toFun_eq_none_iff α.hom i).1 hi
    obtain ⟨γt, -, hγt⟩ := exists_initial_fiber_one sSec hsSec γO hγO X
    obtain ⟨Y, g, hg⟩ := hr.1 _ _ (FinitePointed.ρ α.right i) (FinitePointed.isInert_ρ _ i) _ hX
    let δ := lift (𝟙 O) (SSet.const v1) ≫ γO
    obtain ⟨a, ⟨τ⟩⟩ := exists_compStruct γt (g.map δ)
    obtain ⟨-, hin, -, hover⟩ := projectionLift δ (gammaOne_diagonal sSec hsSec γO hγO)
      ha hsemi hk γt hγt g hg τ
    exact ⟨1, Y, a, hin, hover⟩
  | some j =>
    obtain ⟨Z, βt, -, -, hβt, hβ⟩ := exists_initial_fiber_zero hr hPt sSec hsSec γO hγO X
    let δ := lift (𝟙 O) (SSet.const v0) ≫ γO
    have hδ : δ ≫ e₁ r = 𝟙 O := by
      dsimp only [δ]
      rw [Category.assoc, hγ₁, CartesianMonoidalCategory.lift_fst]
    have hZ : r.app (op ⦋0⦌) Z = ComposableArrows.mk₀ (semiInertPushoutObj α.hom) := by
      have h : EdgeOver (e₁ r ≫ r) βt β :=
        (symm_edge_comp_eq_nerveEdge_iff βt β).1 ((Category.assoc _ _ _).symm.trans hβt)
      have h' := h.target
      have hz : (e₁ r).app (op ⦋0⦌) (δ.app (op ⦋0⦌) Z) = Z :=
        congrArg (fun f : O ⟶ O ↦ f.app (op ⦋0⦌) Z) hδ
      rw [← hz]
      exact h'
    obtain ⟨Y, g, hg⟩ := hr.1 _ _ (FinitePointed.ρ _ j) (FinitePointed.isInert_ρ _ j) _ hZ
    obtain ⟨a, ⟨τ⟩⟩ := exists_compStruct βt (g.map δ)
    have hgin : IsInertEdgeKO r (SSet.yonedaEquiv.symm (g.map δ).edge) := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (isInertEdgeKO_comp_γO_endpoints hr sSec hsSec γO hγO hγ₁ _
        (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ _ j, hg⟩)).1
    have ht (e : (KO r : SSet.{u}) ⟶ O) :
        IsCompositeTriangle (SSet.yonedaEquiv.symm βt.edge ≫ e)
          (SSet.yonedaEquiv.symm (g.map δ).edge ≫ e) (SSet.yonedaEquiv.symm a.edge ≫ e) := by
      refine ⟨SSet.yonedaEquiv.symm τ.simplex ≫ e, ?_, ?_, ?_⟩
      · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
      · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
      · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]
    refine ⟨0, Y, a, ⟨projectionTriangleInert (ht _) hβ.1 hgin.1,
      projectionTriangleInert (ht _) hβ.2 hgin.2⟩, ?_⟩
    have hgo : (SSet.yonedaEquiv.symm (g.map δ).edge ≫ e₁ r) ≫ r =
        nerveEdge (FinitePointed.ρ _ j) := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc _ δ, hδ, Category.comp_id]
      exact (symm_edge_comp_eq_nerveEdge_iff g _).2 hg.1
    rw [← Category.assoc, ← HigherAlgebra.Operad.comp_ρ_eq
      (isInert_semiInertPushoutMap α.hom) hi]
    exact projectionTriangleOver (ht _) hβt hgo

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Pointwise right extensions preserve the crossing edges -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsEquivalenceEdge IsCocartesianEdge intervalMax nerveEdge
  fullSubcategory simplicialLeftConeFunctor horn22LeftConeIsoSquare)
open HigherToposTheory.StronglySaturatedClasses
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory.PointwiseKanExtension (rightCommaLink)
open LeanFormalizations.Quasicategories (IsInitial IsPointed IsLeftCofinal)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

noncomputable section

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

open HigherToposTheory (evalAtVertex)
open HigherToposTheory.SimplicialMap (IsFullyFaithful
  isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap
  toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace_kanComplex
  rightMappingSpace hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap)

private theorem initialIdentity_of_fullyFaithful {G : O ⟶ C} (hG : IsFullyFaithful G)
    (x : O _⦋0⦌) :
    IsInitial _ (underPullbackVertex G (y := x) (Edge.id _)) := by
  apply isInitial_pullback_undercategory_of_isUniversalArrow
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : O.op.Quasicategory := HigherToposTheory.quasicategory_op
  have (a b : O.op _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  have (a b : C.op _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  intro z
  unfold HigherToposTheory.UniversalMappingMap
  erw [Functor.map_comp, HigherToposTheory.opEdge_id,
    HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory, Category.comp_id]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      (HigherToposTheory.SimplicialMap.isFullyFaithful_op hG) _ _)

private theorem fullyFaithful_diagonal (O : SSet.{u}) [O.Quasicategory] :
    IsFullyFaithful (curry (snd (Δ[1] : SSet.{u}) O)) := by
  change IsFullyFaithful (constantDiagrams Δ[1] O)
  have : ((ihom (Δ[1] : SSet.{u})).obj O).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory Δ[1] O
  let δ := constantDiagrams (Δ[1] : SSet.{u}) O
  let ev := evalAtVertex v1 O
  apply (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  have hd : δ ≫ ev = 𝟙 O := Quasicategories.constantDiagrams_comp_evalAtVertex v1
  have h₁ : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap ev (δ.app (op ⦋0⦌) x) (δ.app (op ⦋0⦌) y)) := by
    apply (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap _ _ _).2
    dsimp only [δ]
    rw [Quasicategories.constantDiagrams_app _ y]
    exact Quasicategories.hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_one y _
  have h₂ : HasSimplicialHomotopyInverse (rightMappingSpaceMap (δ ≫ ev) x y) := by
    rw [hd]
    exact Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _
  have (a b : O _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  have (a b : ((ihom (Δ[1] : SSet.{u})).obj O) _⦋0⦌) :
      (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h₂
  have h₃ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h₂
  rw [Functor.map_comp] at h₃
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h₁
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map (rightMappingSpaceMap δ x y))
      (toKanHomotopyCategory.map (rightMappingSpaceMap ev (δ.app _ x) (δ.app _ y))))

private theorem cross_equivalence_of_leg {B : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⟶ B}
    {u : B _⦋0⦌} (T : IsCompositeTriangle (SSet.const u) f g)
    (G : B ⟶ C) (hg : IsEquivalenceEdge (g ≫ G)) :
    IsEquivalenceEdge (f ≫ G) := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := T
  have h := (HigherToposTheory.MonomorphismCriteria.isEquivalenceEdge_two_of_three (t ≫ G)).2.2
  rw [← Category.assoc, ht₂, SSet.const_comp, ← Category.assoc, ht₁,
    ← Category.assoc, ht₀] at h
  exact h (HigherToposTheory.isEquivalenceEdge_const _) hg

omit [O.Quasicategory] in
private theorem equivalence_of_inert_projections {N : FinitePointed.{u}}
    (hs : IsInfinityOperad (q ≫ r))
    (a : (Δ[1] : SSet.{u}) ⟶ C)
    (ha : a ≫ q ≫ r = nerveEdge (𝟙 N))
    (hρ : ∀ (i : ULift.{u} (Fin N.arity)) (d b : (Δ[1] : SSet.{u}) ⟶ C),
      stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ a →
      IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
      IsCompositeTriangle a d b → IsInertEdge (q ≫ r) b) :
    IsEquivalenceEdge a := by
  obtain ⟨a', rfl⟩ : ∃ a', SSet.yonedaEquiv.symm (Edge.mk' a').edge = a :=
    SSet.yonedaEquiv.symm.surjective a
  let e := Edge.mk' a'
  have hv : EdgeOver (q ≫ r) e (𝟙 N) := (symm_edge_comp_eq_nerveEdge_iff _ _).1 ha
  choose z d hd using fun i ↦ hs.1 N _ (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) _ hv.target
  choose b hb using fun i ↦ exists_compStruct e (d i)
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine isEquivalenceEdge_of_isCocartesianEdge_const (q := q ≫ r)
    ((isCocartesianEdge_iff_forall_ρ hs.1 hs.2.1
      (fun j ↦ ⟨some j, rfl, fun _ h ↦ h⟩) hv hd (fun i ↦ (hb i).some)).2 ?_)
    (x := ComposableArrows.mk₀ N) ?_
  · intro i
    exact (hρ i _ _ (by rw [(d i).δ_one_yonedaEquiv_symm, e.δ_zero_yonedaEquiv_symm])
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hd i⟩)
      ((symm_edge_comp_eq_nerveEdge_iff _ _).2 (hd i).1)
      (isCompositeTriangle_of_compStruct (hb i).some)).2
  · rw [ha]
    exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq N).symm

omit [O.Quasicategory] in
private theorem pushoutOfConstant {X : (KO r : SSet.{u}) _⦋0⦌}
    {x : O _⦋0⦌} (hX : X.1 = functionSpaceVertexEquiv _ _ (SSet.const x)) :
    let α := (functionSpaceVertexEquiv Δ[1] O).symm X.1
    let f := ComposableArrows.arrowEquiv (r.app (op ⦋1⦌) (SSet.yonedaEquiv α))
    ∀ i, (semiInertPushoutMap f.hom).toFun (some i) = none := by
  erw [hX, Equiv.symm_apply_apply]
  dsimp only
  erw [← SSet.yonedaEquiv_comp, SSet.const_comp]
  let N := (r.app (op ⦋0⦌) x).obj 0
  have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
  erw [hx, const_eq_yonedaEquiv_symm_edgeId, Equiv.apply_symm_apply, Edge.id_edge,
    nerve.σ₀_mk₀_eq]
  intro i
  refine (semiInertPushoutMap_toFun_eq_none_iff _ _).2 ⟨i, rfl⟩

private theorem fullyFaithful_endpoints (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι))) :
    IsFullyFaithful (lift (𝟙 O) (SSet.const v0) ≫ γO) ∧
    IsFullyFaithful (lift (𝟙 O) (SSet.const v1) ≫ γO) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj O).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory Δ[1] O
  constructor
  · refine HigherToposTheory.AccessibleLocalization.isFullyFaithful_of_comp_right
      (HigherToposTheory.isFullyFaithful_fullSubcategory_ι _) ?_
    erw [initialEndpoint_eq sSec γO hγO]
    exact (HigherToposTheory.AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences_sSec hr hPt sSec hsSec)).comp
        (HigherToposTheory.isFullyFaithful_fullSubcategory_ι _)
  · refine HigherToposTheory.AccessibleLocalization.isFullyFaithful_of_comp_right
      (HigherToposTheory.isFullyFaithful_fullSubcategory_ι _) ?_
    erw [gammaOne_diagonal sSec hsSec γO hγO]
    exact fullyFaithful_diagonal O

omit [O.Quasicategory] in
private theorem over_source_of_vertex {K L : FinitePointed.{u}} {b : K ⟶ L}
    {X Y : (KO r : SSet.{u}) _⦋0⦌} (βt : Edge X Y)
    (hβr : (SSet.yonedaEquiv.symm βt.edge ≫ e₁ r) ≫ r = nerveEdge b) :
    r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X) = ComposableArrows.mk₀ K := by
  have he := nerveEdge_δ_one_app hβr
  have hh : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm βt.edge ≫ e₁ r =
      SSet.const ((e₁ r).app (op ⦋0⦌) X) := by
    rw [← Category.assoc, βt.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  rw [δ_one_eq_const_δ_one] at hh
  exact (congrArg (r.app (op ⦋0⦌)) ((SSet.yonedaEquiv_const _).symm.trans
    ((congrArg SSet.yonedaEquiv hh.symm).trans (SSet.yonedaEquiv_const _)))).trans he

set_option maxHeartbeats 400000 in
private theorem crossEdges_of_commaSides (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r)) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (hcospan : ∀ (X : (KO r : SSet.{u}) _⦋0⦌)
    {Y Z : O _⦋0⦌}
    (βt : Edge X ((lift (𝟙 O) (SSet.const v0) ≫ γO).app (op ⦋0⦌) Y))
    (_ : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v0) ≫ γO) βt))
    (γt : Edge X ((lift (𝟙 O) (SSet.const v1) ≫ γO).app (op ⦋0⦌) Z))
    (_ : IsInitial _ (underPullbackVertex (lift (𝟙 O) (SSet.const v1) ≫ γO) γt)),
    let z := (i₀M γO).app (op ⦋0⦌) X
    ∃ (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z) (g : (Δ[1] : SSet.{u}) ⟶ O),
      let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
        rightCommaCone (P₁ γO) z
      IsLeftCofinal c ∧
      squareRightEdge σ = lift (SSet.const Y) (𝟙 _) ≫ i₁M γO ∧
      squareBottomEdge σ = lift g (SSet.const v1) ≫ i₁M γO ∧
      squareTopEdge σ ≫ rM γO = SSet.yonedaEquiv.symm βt.edge ∧
      squareLeftEdge σ ≫ rM γO = SSet.yonedaEquiv.symm γt.edge ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm βt.edge ≫ i₀M γO)
        (crossEdgeOver γO (Y, v0)).left (squareTopEdge σ) ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm γt.edge ≫ i₀M γO)
        (crossEdgeOver γO (Z, v1)).left (squareLeftEdge σ) ∧
      horn₂₂.ι₁₂ ≫ c ≫ rightCommaTarget (P₁ γO) z ≫ (fullSubcategory _ _).ι =
        lift g (SSet.const v1) ≫ i₁M γO)
    (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO)
    (hsides : ∀ (z : (M γO) _⦋0⦌)
      (c : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink (P₁ γO) z),
      IsLeftCofinal c → ∀ (N K : FinitePointed.{u}) (β : N ⟶ K), FinitePointed.IsInert β →
      let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
        rightCommaCone (P₁ γO) z
      ∀ (x y : O _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ O),
        squareLeftEdge σ ≫ πM_O γO = SSet.const x →
        squareRightEdge σ ≫ πM_O γO = SSet.const y →
        IsInertEdge r (squareTopEdge σ ≫ πM_O γO) →
        (squareTopEdge σ ≫ πM_O γO) ≫ r = nerveEdge β →
        squareBottomEdge σ = lift g (SSet.const v1) ≫ i₁M γO →
        IsInertEdge (q ≫ r) (squareTopEdge σ ≫ F) ∧
          ∀ (i : ULift.{u} (Fin N.arity)), β.toFun (some i) = none →
          ∀ (d a : (Δ[1] : SSet.{u}) ⟶ C),
            stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ (squareLeftEdge σ ≫ F) →
            IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
            IsCompositeTriangle (squareLeftEdge σ ≫ F) d a → IsInertEdge (q ≫ r) a)
    : ∀ y : (O ⊗ (Δ[1] : SSet.{u})) _⦋0⦌,
      IsEquivalenceEdge ((crossEdgeOver γO y).left ≫ F) := by
  obtain ⟨hff₀, hff₁⟩ := fullyFaithful_endpoints hr hPt sSec hsSec γO hγO
  let g₀ := lift (𝟙 O) (SSet.const v0) ≫ γO
  let g₁ := lift (𝟙 O) (SSet.const v1) ≫ γO
  have hright (Y : O _⦋0⦌) :
      (lift (SSet.const Y) (𝟙 (Δ[1] : SSet.{u})) ≫ i₁M γO) ≫ πM_O γO = SSet.const Y := by
    rw [Category.assoc, πM_O, ← Category.assoc (i₁M γO), i₁M_rM, hγ₁,
      CartesianMonoidalCategory.lift_fst]
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  rintro ⟨W, i⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases j
  · let X := g₀.app (op ⦋0⦌) W
    let x := (e₁ r).app (op ⦋0⦌) X
    let N := (r.app (op ⦋0⦌) x).obj 0
    have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
    have hβ := initialIdentity_of_fullyFaithful hff₀ W
    obtain ⟨γt, hγt, hγ⟩ := exists_initial_fiber_one sSec hsSec γO hγO X
    obtain ⟨c, g, hc, hR, hB, ht, hl, htri, _, _⟩ :=
      hcospan X (Y := W) (Edge.id X) hβ γt hγt
    let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
      rightCommaCone (P₁ γO) ((i₀M γO).app (op ⦋0⦌) X)
    have htπ : squareTopEdge σ ≫ πM_O γO = SSet.const x := by
      rw [πM_O, ← Category.assoc, ht, ← const_eq_yonedaEquiv_symm_edgeId, SSet.const_comp]
    have hlπ : squareLeftEdge σ ≫ πM_O γO = SSet.const x := by
      rw [πM_O, ← Category.assoc, hl, hγ]
    have hN : FinitePointed.IsInert (𝟙 N) := fun j ↦ ⟨some j, rfl, fun _ h ↦ h⟩
    have htop := (hsides _ c hc N N (𝟙 N) hN x W g hlπ
      (by rw [hR]; exact hright W) (by rw [htπ]; exact HigherAlgebra.Operad.isInertEdge_const _ _)
      (by rw [htπ]; exact projectionConstOver hx) hB).1
    rw [← const_eq_yonedaEquiv_symm_edgeId, SSet.const_comp] at htri
    refine cross_equivalence_of_leg htri F ?_
    exact isEquivalenceEdge_of_isCocartesianEdge_const htop.2 (x := r.app (op ⦋0⦌) x) (by
      rw [Category.assoc, ← Category.assoc F, hF, ← Category.assoc, htπ, SSet.const_comp])
  · let X := g₁.app (op ⦋0⦌) W
    have hγ := initialIdentity_of_fullyFaithful hff₁ W
    obtain ⟨Y, βt, hβt, hβ, hβr, _⟩ := exists_initial_fiber_zero hr hPt sSec hsSec γO hγO X
    obtain ⟨c, g, hc, hR, hB, ht, hl, _, htri, _⟩ :=
      hcospan X (Z := W) βt hβt (Edge.id X) hγ
    let σ := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫
      rightCommaCone (P₁ γO) ((i₀M γO).app (op ⦋0⦌) X)
    let α := (functionSpaceVertexEquiv Δ[1] O).symm X.1
    let f := ComposableArrows.arrowEquiv (r.app (op ⦋1⦌) (SSet.yonedaEquiv α))
    let x := (e₁ r).app (op ⦋0⦌) X
    have hX : X.1 = functionSpaceVertexEquiv Δ[1] O (SSet.const W) := by
      change ((g₁ ≫ (KO r).ι).app (op ⦋0⦌)) W = _
      rw [show g₁ ≫ (KO r).ι = constantDiagrams Δ[1] O from
        gammaOne_diagonal sSec hsSec γO hγO, Quasicategories.constantDiagrams_app]
      rfl
    have htπ : squareTopEdge σ ≫ πM_O γO = SSet.yonedaEquiv.symm βt.edge ≫ e₁ r := by
      rw [πM_O, ← Category.assoc, ht]
    have hlπ : squareLeftEdge σ ≫ πM_O γO = SSet.const x := by
      rw [πM_O, ← Category.assoc, hl, ← const_eq_yonedaEquiv_symm_edgeId, SSet.const_comp]
    have hproj := (hsides _ c hc _ _ (semiInertPushoutMap f.hom)
      (isInert_semiInertPushoutMap _) x Y g hlπ (by rw [hR]; exact hright Y)
      (by rw [htπ]; exact hβ) (by rw [htπ]; exact hβr) hB).2
    have hx := over_source_of_vertex βt hβr
    rw [← const_eq_yonedaEquiv_symm_edgeId, SSet.const_comp] at htri
    refine cross_equivalence_of_leg htri F ?_
    refine equivalence_of_inert_projections (N := f.right) hs _
      ?_ (fun i ↦ hproj i (pushoutOfConstant hX i))
    rw [Category.assoc, ← Category.assoc F, hF, ← Category.assoc, hlπ]
    exact projectionConstOver hx

end

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end

section

/-! ### Inertness by testing the coordinates -/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (nerveEdge simplicialUndercategoryProjection)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open LeanFormalizations.Quasicategories (IsInitial)
open scoped CategoryTheory.Prod Simplicial

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

private theorem factorThroughInitial {A B : SSet.{u}} {j : A ⟶ B}
    {x : B _⦋0⦌} {y z : A _⦋0⦌} {a : Edge x (j.app (op ⦋0⦌) y)}
    (ha : IsInitial _ (underPullbackVertex j a)) (b : Edge x (j.app (op ⦋0⦌) z)) :
    ∃ d : Edge y z, IsCompositeTriangle (SSet.yonedaEquiv.symm a.edge)
      (SSet.yonedaEquiv.symm d.edge ≫ j) (SSet.yonedaEquiv.symm b.edge) := by
  let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)
  obtain ⟨s, h₁, h₀⟩ := ha.exists_hom (underPullbackVertex j b)
  let e : Edge (underPullbackVertex j a) (underPullbackVertex j b) := ⟨s, h₁, h₀⟩
  let d : Edge y z :=
    ⟨(pullback.fst j p).app (op ⦋1⦌) s, by
       exact (e.map (pullback.fst j p)).src_eq.trans (underPullbackVertex_fst j a), by
       exact (e.map (pullback.fst j p)).tgt_eq.trans (underPullbackVertex_fst j b)⟩
  obtain ⟨σ, h₂, h₁', h₀'⟩ := exists_triangle_of_undercategoryEdge (e.map (pullback.snd j p))
  have hv {y : A _⦋0⦌} (f : Edge x (j.app (op ⦋0⦌) y)) :
      undercategoryArrow ((pullback.snd j p).app (op ⦋0⦌) (underPullbackVertex j f)) =
        SSet.yonedaEquiv.symm f.edge := by
    rw [undercategoryArrow, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
    erw [underPullbackVertex_arrow, Iso.inv_hom_id_assoc]
  refine ⟨d, σ, h₂.trans (hv a), h₀'.trans ?_, h₁'.trans (hv b)⟩
  change SSet.yonedaEquiv.symm ((pullback.snd j p).app (op ⦋1⦌) s) ≫ p =
    SSet.yonedaEquiv.symm ((pullback.fst j p).app (op ⦋1⦌) s) ≫ j
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    Category.assoc, Category.assoc, pullback.condition]

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private theorem inertByCoordinates
    (hs : IsInfinityOperad (q ≫ r))
    (H : (KO r : SSet.{u}) ⟶ C) (hH : H ≫ q = e₁ r)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hc : ∀ (X : (KO r : SSet.{u}) _⦋0⦌) (N : FinitePointed.{u}),
      r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) X) = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity), ∃ (t : Fin 2) (Y : O _⦋0⦌)
        (a : Edge X ((lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ γO).app (op ⦋0⦌) Y)),
        IsInertEdgeKO r (SSet.yonedaEquiv.symm a.edge) ∧
        SSet.yonedaEquiv.symm a.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N i))
    (ht : ∀ (t : Fin 2) {X : (KO r : SSet.{u}) _⦋0⦌} {Y : O _⦋0⦌}
      (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity))
      (a : Edge X ((lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ γO).app (op ⦋0⦌) Y)),
      IsInertEdgeKO r (SSet.yonedaEquiv.symm a.edge) →
      SSet.yonedaEquiv.symm a.edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ N i) →
      IsInertEdge (q ≫ r) (SSet.yonedaEquiv.symm a.edge ≫ H))
    (u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})) (hu : IsInertEdgeKO r u) :
    IsInertEdge (q ≫ r) (u ≫ H) := by
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective u
  let e := Edge.mk' v
  obtain ⟨M, N, f, hf, hi⟩ := hu.2.1
  have hw : H ≫ q ≫ r = e₁ r ≫ r := by rw [← Category.assoc, hH]
  have he : EdgeOver (q ≫ r) (e.map H) f := by
    rw [← symm_edge_comp_eq_nerveEdge_iff, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, hw, ← Category.assoc]
    exact hf
  have hN : r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) ((KO r : SSet.{u}).δ 0 v)) =
      ComposableArrows.mk₀ N := by
    have hv := (symm_edge_comp_eq_nerveEdge_iff (e.map (e₁ r)) f (p := r)).1 (by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact hf)
    exact hv.target
  choose t Y a ha ha' using hc _ N hN
  have hca (i) : IsCocartesianLift (q ≫ r) ((a i).map H) (FinitePointed.ρ N i) := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ?_⟩
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hw]
      exact ha' i
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (ht (t i) N i (a i) (ha i) (ha' i)).2
  choose b hb using fun i ↦ exists_compStruct e (a i)
  rw [SSet.yonedaEquiv_symm_comp]
  refine (isInertEdge_iff (e := e.map H)).2 ⟨M, N, f, hi, he,
    (isCocartesianEdge_iff_forall_ρ hs.1 hs.2.1 hi he hca
      (fun i ↦ (hb i).some.map H)).2 ?_⟩
  intro i
  have hu' : IsInertEdgeKO r (SSet.yonedaEquiv.symm (b i).edge) := by
    let σ := SSet.yonedaEquiv.symm (hb i).some.simplex
    have comp (d : (KO r : SSet.{u}) ⟶ O)
        (h : IsInertEdge r (SSet.yonedaEquiv.symm v ≫ d))
        (h' : IsInertEdge r (SSet.yonedaEquiv.symm (a i).edge ≫ d)) :
        IsInertEdge r (SSet.yonedaEquiv.symm (b i).edge ≫ d) := by
      have htri : ∀ k : Fin 3, stdSimplex.δ k ≫ σ ≫ d =
          SSet.yonedaEquiv.symm ((KO r : SSet.{u}).δ k (hb i).some.simplex) ≫ d := by
        intro k; dsimp only [σ]
        rw [← Category.assoc]
        congr 1
      have h₂ := htri 2
      have h₀ := htri 0
      have h₁ := htri 1
      rw [(hb i).some.d₂] at h₂
      rw [(hb i).some.d₀] at h₀
      rw [(hb i).some.d₁] at h₁
      rw [← h₁]
      exact isInertEdge_of_simplex _ (h₂.symm ▸ h) (h₀.symm ▸ h')
    exact ⟨comp _ hu.1 (ha i).1, comp _ hu.2 (ha i).2⟩
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  obtain ⟨j, hj⟩ := exists_comp_ρ_eq hi i
  have hbj : SSet.yonedaEquiv.symm (b i).edge ≫ e₁ r ≫ r = nerveEdge (FinitePointed.ρ M j) := by
    rw [← hj]
    exact (symm_edge_comp_eq_nerveEdge_iff (b i) _).2
      (EdgeOver.comp (hb i).some ((symm_edge_comp_eq_nerveEdge_iff e f).1
        (by rw [← Category.assoc]; exact hf))
        ((symm_edge_comp_eq_nerveEdge_iff (a i) _).1 (ha' i)))
  exact (ht (t i) M j (b i) hu' hbj).2

end HigherAlgebra.Module.OperadicModuleTildeAlgebras

end
