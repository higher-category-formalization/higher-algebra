module

public import HASpec.Ch03.S04.S02.I001

import all HigherToposTheory.Chapter2.CartesianInitialObjects
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.HFinalInvariance
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import all HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HABook.Ch03.S04.S02.I002
import all HigherAlgebra.Module.TrivialAlgebraModules
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.CocartesianLifts

import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryLocal
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.FinalObjects

import all HigherAlgebra.Module.PushforwardRestriction
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherAlgebra.Quasicategory.FullSubcategory

import all HigherAlgebra.Module.ModuleSections
import all HigherAlgebra.Quasicategory.CocartesianCone
import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Operad.InertFactorizations

import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherAlgebra.Operad.OperadMap
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherAlgebra.Module.NullArrowEvaluation

import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Module.ModuleInertEdges
import all HABook.Ch03.S02.S01.I008
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations

open CategoryTheory Limits SSet HigherToposTheory PointwiseKanExtension Opposite
open LeanFormalizations.Quasicategories
  (IsInitial rightFibrations rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers)
open HigherAlgebra.Module HigherAlgebra.Operad
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherAlgebra.Quasicategory
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceRestriction boundaryFirstVertex boundaryOneOfVertices boundaryOneOfVertices_face)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

private abbrev initialProperty (B : SSet.{u}) : ObjectProperty B.HomotopyCategory :=
  fun a ↦ IsInitial B (HomotopyCategory.objEquiv a)

private theorem trivialKanFibrations_commaInitialProjection {B : SSet.{u}} [B.Quasicategory]
    (y : B _⦋0⦌) :
    trivialKanFibrations (linkProjection (fullSubcategory B (initialProperty B)).ι
      (SSet.yonedaEquiv.symm y)) := by
  let T := fullSubcategory B (initialProperty B)
  rw [SSet.yonedaEquiv_symm_zero]
  let v := SSet.const (X := (Δ[0] : SSet.{u})) y
  let π := simplicialOvercategoryProjection v
  let ψ := pullback.snd π T.ι
  have hRF : IsRightFibration ψ :=
    (isRightFibration_iff_rightFibrations ψ).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback π T.ι)
        ((isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection v)))
  change trivialKanFibrations ψ
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers ψ
    ((isRightFibration_iff_rightFibrations _).1 hRF)
  intro t
  let a := SSet.yonedaEquiv (t ≫ T.ι)
  have ha : IsInitial B a := by
    dsimp only [a]
    rw [SSet.yonedaEquiv_comp]
    exact (mem_fullSubcategory_obj_zero _ _).1 (SSet.yonedaEquiv t).property
  have hSource : t ≫ T.ι = SSet.const a :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero a)
  let e := pullbackLeftPullbackSndIso π T.ι t ≪≫ pullback.congrHom (f₁ := π) rfl hSource
  rw [show terminal.from (pullback ψ t) = e.hom ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
    (MorphismProperty.of_isIso _ _) (rlp_terminal_from_rightMappingSpace_of_isInitial ha y)

private theorem trivialKanFibrations_commaInitialToPoint {B : SSet.{u}} [B.Quasicategory]
    {b : B _⦋0⦌} (hb : IsInitial B b) (y : B _⦋0⦌) :
    trivialKanFibrations (terminal.from (commaLink (initialProperty B) y)) := by
  let π := linkProjection (fullSubcategory B (initialProperty B)).ι (SSet.yonedaEquiv.symm y)
  rw [show terminal.from _ = π ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_commaInitialProjection y)
    (fullSubcategory_initialObjects_contractibleKan (X := B) ⟨b, hb⟩).2

private theorem isCofinal_commaInitialPoint {B : SSet.{u}} [B.Quasicategory]
    {b : B _⦋0⦌} (hb : IsInitial B b) (y : B _⦋0⦌)
    (j : (Δ[0] : SSet.{u}) ⟶ commaLink (initialProperty B) y) : IsCofinal j := by
  let c := terminal.from (commaLink (initialProperty B) y)
  have h := trivialKanFibrations_commaInitialToPoint hb y
  have hEq : categoricalEquivalences c :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ h)
  have hJ : categoricalEquivalences j := SSet.categoricalEquivalences.of_postcomp j c hEq (by
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    rw [terminal.hom_ext (j ≫ c) e.hom]
    exact categoricalEquivalences.of_isIso e.hom)
  have : (commaLink (initialProperty B) y).Quasicategory := by
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    have h' : trivialKanFibrations (c ≫ e.inv) :=
      trivialKanFibrations.comp_mem _ _ h (MorphismProperty.of_isIso _ _)
    have : InnerFibration (c ≫ e.inv) := ⟨fun _ _ i hi ↦
      (trivialKanFibrations_eq_rlp_monomorphisms.le _ h') i (innerHornInclusions_le_monomorphisms i hi)⟩
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
    exact quasicategory_of_innerFibration (c ≫ e.inv)
  exact isCofinal_of_categoricalEquivalence j hJ

private theorem exists_initialCommaPoint {B : SSet.{u}}
    {b y : B _⦋0⦌} (hb : IsInitial B b) (e : Edge b y) :
    ∃ j : (Δ[0] : SSet.{u}) ⟶ commaLink (initialProperty B) y,
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory B (initialProperty B)).ι (SSet.yonedaEquiv.symm y) =
          SSet.yonedaEquiv.symm e.edge := by
  let T := fullSubcategory B (initialProperty B)
  let v := SSet.yonedaEquiv.symm y
  let t : (Δ[0] : SSet.{u}) ⟶ (T : SSet.{u}) := SSet.const
    ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩
  let d := SSet.yonedaEquiv.symm e.edge
  let c := (simplicialJoinStdIso 0 0).hom ≫ d
  have h₀ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ c = t ≫ T.ι := by
    dsimp only [c, d, t]
    rw [← Category.assoc, simplicialJoinInl_stdSimplexZero_iso, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  have h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ c = v := by
    have he : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [RelativeNerve.iso_to_stdSimplex_eq (simplicialJoinStdIso 0 0)
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0)]
      exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
    dsimp only [c, d, v]
    rw [← Category.assoc, he, e.δ_zero_yonedaEquiv_symm]
  let k := (simplicialOvercategoryHomEquiv v Δ[0]).symm ⟨c, h₁⟩
  have hk : k ≫ simplicialOvercategoryProjection v = t ≫ T.ι := by
    rw [simplicialOvercategoryProjection_homEquiv]
    rw [Equiv.apply_symm_apply]
    exact h₀
  let j : (Δ[0] : SSet.{u}) ⟶ commaLink (initialProperty B) y := pullback.lift k t hk
  refine ⟨j, ?_⟩
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 Δ[0]) ≫
    ((simplicialOvercategoryHomEquiv v _) (pullback.fst _ _)).val = _
  rw [← simplicialOvercategoryHomEquiv_naturality,
    pullback.lift_fst]
  change (simplicialJoinStdIso 0 0).inv ≫ ((simplicialOvercategoryHomEquiv v Δ[0]) k).val = d
  rw [Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _

private theorem isRelativeLeftKanAt_initialComma_iff {B C O : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] [O.Quasicategory]
    (q : C ⟶ O) [InnerFibration q] (F : B ⟶ C)
    {b y : B _⦋0⦌} (hb : IsInitial B b) (e : Edge b y) :
    IsRelativeLeftKanExtensionAt (initialProperty B) q F y ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ F) := by
  obtain ⟨j, h⟩ := exists_initialCommaPoint hb e
  let c := inducedCommaCone (initialProperty B) F y
  let c' := simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hEdge : (simplicialJoinStdIso 0 0).inv ≫ c' = SSet.yonedaEquiv.symm e.edge ≫ F := by
    change _ ≫ _ ≫ linkEvaluation (fullSubcategory B (initialProperty B)).ι
      (SSet.yonedaEquiv.symm y) ≫ F = _
    exact ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) h)))
  exact isRelativeLeftKanExtensionAt_iff.trans
    ((isRelativeColimitDiagram_iff_relativeColimits q c).trans
      ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q
        (isCofinal_commaInitialPoint hb y j) c).trans
        ((isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge q c').trans (hEdge ▸ Iff.rfl))))

/-- Over a chosen base diagram, relative Kan extension from the initial
objects is possible if the edges out of one initial object can be lifted. -/
private theorem exists_relativeLeftKanExtension_initialObjects {B C O : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O}
    (hq : categoricalFibrations q) {b : B _⦋0⦌} (hb : IsInitial B b)
    (G : B ⟶ O) (F₀ : (fullSubcategory B (initialProperty B) : SSet.{u}) ⟶ C)
    (hF₀ : F₀ ≫ q = (fullSubcategory B (initialProperty B)).ι ≫ G)
    (hLift : ∀ {y : B _⦋0⦌} (e : Edge b y),
      ∃ f : (Δ[1] : SSet.{u}) ⟶ C, f ≫ q = SSet.yonedaEquiv.symm e.edge ≫ G ∧
        stdSimplex.δ 1 ≫ f = SSet.const
          (F₀.app (op ⦋0⦌) ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩) ∧
        IsCocartesianEdge q f) :
    ∃ F, IsPointwiseRelativeLeftKanExtension (initialProperty B) F₀ q G F := by
  let : InnerFibration q := ((quasicategoryIsofibrations_iff q).1
    (categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  apply (exists_pointwiseRelativeLeftKanExtension_iff (initialProperty B) F₀ q G hq hF₀).2
  intro y
  obtain ⟨hInit⟩ := ((SimplicialMap.isHInitial_iff_isInitial b).2 hb).isInitial_homotopyCategory
  obtain ⟨e, -⟩ : ∃ e : Edge b y, HomotopyCategory.homMk e = hInit.to (HomotopyCategory.mk y) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (hInit.to (HomotopyCategory.mk y))
  obtain ⟨j, hj⟩ := exists_initialCommaPoint hb e
  obtain ⟨f, hfBase, hfSrc, hfCo⟩ := hLift e
  let L := commaLink (initialProperty B) y
  let T := fullSubcategory B (initialProperty B)
  let z := SSet.yonedaEquiv.symm y
  let d := inducedCommaCone (initialProperty B) G y
  let c := (simplicialJoinStdIso 0 0).hom ≫ f
  have hd : simplicialJoinInl L Δ[0] ≫ d = (linkProjection T.ι z ≫ F₀) ≫ q := by
    change simplicialJoinInl L Δ[0] ≫ linkEvaluation T.ι z ≫ G = _
    rw [← Category.assoc, linkEvaluation_inl, Category.assoc, Category.assoc, hF₀]
  have hc₀ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ c =
      j ≫ linkProjection T.ι z ≫ F₀ := by
    have hproj : j ≫ linkProjection T.ι z ≫ T.ι = SSet.const b := by
      let J := simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))
      have h := congrArg ((simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (simplicialJoinStdIso 0 0).hom) ≫ ·) hj
      rw [Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_stdSimplexZero_iso,
        e.δ_one_yonedaEquiv_symm] at h
      have hh : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ J ≫ linkEvaluation T.ι z =
          SSet.yonedaEquiv.symm b := h
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl] at hh
      exact hh.trans (SSet.yonedaEquiv_symm_zero b)
    have hProj' : j ≫ linkProjection T.ι z =
        SSet.const (Y := (T : SSet.{u})) ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩ := by
      apply (cancel_mono T.ι).1
      rw [Category.assoc, hproj, SSet.const_comp]
      rfl
    dsimp only [c]
    rw [← Category.assoc, simplicialJoinInl_stdSimplexZero_iso, hfSrc, ← Category.assoc, hProj',
      SSet.const_comp]
  have hc₁ : c ≫ q = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d := by
    change ((simplicialJoinStdIso 0 0).hom ≫ f) ≫ q = _ ≫ linkEvaluation T.ι z ≫ G
    rw [Category.assoc, hfBase, ← Category.assoc, ← hj]
    simp only [T, z, Category.assoc, Iso.hom_inv_id_assoc]
  let : Mono j := by
    constructor
    intro A g g' _
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (extendRelativeCone (isCofinal_commaInitialPoint hb y j) q
    (linkProjection T.ι z ≫ F₀) d hd c hc₀ hc₁
    ((isRelativeColimitDiagram_iff_isCocartesianEdge q f).2 hfCo)).imp
      fun _ h ↦ ⟨h.1, h.2.1, (isRelativeColimitDiagram_iff_relativeColimits q _).2 h.2.2⟩

/-- In the semi-inert source fiber, the equivalence-arrow restriction admits
a relative left Kan extension once the prescribed semi-inert lifts are available. -/
private theorem exists_leftKanExtension_equivalenceArrowFiber {O C : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory] {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    [InnerFibration (e₀ r)] {q : C ⟶ O} (hq : categoricalFibrations q)
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (x : O _⦋0⦌)
    (hLift : ∀ (z : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) z) y),
      IsSemiInertEdge r e → ∃ (z' : C _⦋0⦌) (d : Edge z z'), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) :
    let σ := SSet.const (X := (Δ[0] : SSet.{u})) x
    let K := equivalenceArrowSubcategory r
    let E := pullback σ (e₀ r)
    let G := pullback.snd σ (e₀ r) ≫ e₁ r
    let E₁ := pullback σ (K.ι ≫ e₀ r)
    let i := sourceChange K.ι (e₀ r) σ
    let P : ObjectProperty E.HomotopyCategory := fun y ↦ IsEquivalenceEdge
      ((functionSpaceVertexEquiv Δ[1] O).symm
        ((pullback.snd σ (e₀ r) ≫ (KO r).ι).app (op ⦋0⦌) (HomotopyCategory.objEquiv y)))
    ∀ f : E₁ ⟶ C, f ≫ q = i ≫ G →
      ∃ F : E ⟶ C, i ≫ F = f ∧ F ≫ q = G ∧ ∀ y, IsRelativeLeftKanExtensionAt P q F y := by
  intro σ K E G E₁ i P f hf
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
  have : InnerFibration (pullback.fst σ (e₀ r)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_innerFibrations _)⟩
  let : E.Quasicategory := quasicategory_of_innerFibration (pullback.fst σ (e₀ r))
  obtain ⟨b, hb, hbδ, hI⟩ := exists_initial_semiInertSourceFiber δ hδ hδ₀ x
  have hP : P = initialProperty E := by
    funext w
    exact propext (hI (HomotopyCategory.objEquiv w)).symm
  let Q : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun w ↦
    IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
  let k : (fullSubcategory E P : SSet.{u}) ≅ E₁ := selectedPullbackIso (p := e₀ r) Q σ
  have hk : k.hom ≫ i = selectedIn P := selectedPullbackIso_inclusion (p := e₀ r) Q σ
  have hReindex {P₁ P₂ : ObjectProperty E.HomotopyCategory} (he : P₁ = P₂) :
      ∃ w : (fullSubcategory E P₁ : SSet.{u}) ≅ (fullSubcategory E P₂ : SSet.{u}),
        w.hom ≫ selectedIn P₂ = selectedIn P₁ := by
    subst P₂
    exact ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨w, hw⟩ := hReindex hP.symm
  let k₀ := w ≪≫ k
  have hk₀ : k₀.hom ≫ i = selectedIn (initialProperty E) := by
    change (w.hom ≫ k.hom) ≫ i = _
    rw [Category.assoc, hk, hw]
  let f₀ := k₀.hom ≫ f
  have hf₀ : f₀ ≫ q = selectedIn (initialProperty E) ≫ G := by
    rw [Category.assoc, hf, ← Category.assoc, hk₀]
  obtain ⟨F, hF⟩ := exists_relativeLeftKanExtension_initialObjects hq hb G f₀ hf₀ (by
    intro y e
    let vI : (fullSubcategory E (initialProperty E) : SSet.{u}) _⦋0⦌ :=
      ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩
    let z := f₀.app (op ⦋0⦌) vI
    let a := SSet.yonedaEquiv.symm e.edge ≫ pullback.snd σ (e₀ r)
    have ha₀ : a ≫ e₀ r = SSet.const x := by
      rw [Category.assoc, ← pullback.condition]
      exact SSet.comp_const _ _
    have haLeft : stdSimplex.δ 1 ≫ a = SSet.const x ≫ δ := by
      rw [← Category.assoc, e.δ_one_yonedaEquiv_symm]
      exact hbδ
    have hae : SemiInertEdgeMap r (a ≫ e₁ r) :=
      (semiInertEdgeMap_e₁_of_diagonalSource δ hδ a ha₀ haLeft).1
    have hz : q.app (op ⦋0⦌) z = G.app (op ⦋0⦌) b :=
      ConcreteCategory.congr_hom (congr_app hf₀ (op ⦋0⦌)) vI
    let e' := (e.map G).ofEq hz.symm rfl
    have he' : SSet.yonedaEquiv.symm e'.edge = a ≫ e₁ r := by
      change SSet.yonedaEquiv.symm (G.app (op ⦋1⦌) e.edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    obtain ⟨z', d, hd, hc⟩ := hLift z e'
      ((semiInertEdgeMap_iff_isSemiInertEdge e').1 (he'.symm ▸ hae))
    refine ⟨SSet.yonedaEquiv.symm d.edge, ?_, ?_, hc⟩
    · rw [SSet.yonedaEquiv_symm_comp, hd, he', Category.assoc]
    · exact d.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  refine ⟨F, ?_, hF.base_eq, fun y ↦ ?_⟩
  · apply (cancel_epi k₀.hom).1
    rw [← Category.assoc, hk₀]
    exact hF.prefix_eq
  · rw [hP]
    exact isRelativeLeftKanExtensionAt_iff.2 (hF.pointwise y)

private theorem sendsEdgesToCocartesian_of_initialLeftKan {B C O : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {b : B _⦋0⦌} (hb : IsInitial B b)
    (F : B ⟶ C) (hF : ∀ y, IsRelativeLeftKanExtensionAt (initialProperty B) q F y)
    (e : (Δ[1] : SSet.{u}) ⟶ B) : IsCocartesianEdge q (e ≫ F) := by
  let d := Edge.mk' (SSet.yonedaEquiv e)
  obtain ⟨hI⟩ := ((SimplicialMap.isHInitial_iff_isInitial b).2 hb).isInitial_homotopyCategory
  let x := B.δ 1 (SSet.yonedaEquiv e)
  obtain ⟨g, -⟩ : ∃ g : Edge b x, HomotopyCategory.homMk g = hI.to (HomotopyCategory.mk x) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (hI.to (HomotopyCategory.mk x))
  obtain ⟨u, ⟨hu⟩⟩ := exists_compStruct g d
  have h₀ := (isRelativeLeftKanAt_initialComma_iff q F hb g).1 (hF _)
  have h₁ := (isRelativeLeftKanAt_initialComma_iff q F hb u).1 (hF _)
  rw [SSet.yonedaEquiv_symm_comp] at h₀ h₁
  have h := (isCocartesianEdge_iff_of_compStruct (hu.map F) h₀).2 h₁
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
  change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ F) at h
  rwa [Equiv.symm_apply_apply] at h

/-- The dimension-one application of HTT 4.3.2.12 compares a relative left
Kan extension with any extension having the same restriction over the base. -/
private theorem exists_relativeKanComparison {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) {p : D ⟶ E} (hp : categoricalFibrations p)
    {G : B ⟶ E} {F' F : B ⟶ D} (hF' : F' ≫ p = G) (hF : F ≫ p = G)
    (hKan : ∀ x, IsRelativeLeftKanExtensionAt P p F' x)
    (hRestr : (fullSubcategory B P).ι ≫ F' = (fullSubcategory B P).ι ≫ F) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ B ⟶ D,
      H ≫ p = snd Δ[1] B ≫ G ∧
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ H = F') ∧
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ H = F) ∧
      (Δ[1] ◁ (fullSubcategory B P).ι) ≫ H = snd Δ[1] _ ≫ (fullSubcategory B P).ι ≫ F' := by
  let i := (fullSubcategory B P).ι
  let w := strictSectionVertexEquiv p G
  let a := w.symm ⟨F', hF'⟩
  let b := w.symm ⟨F, hF⟩
  let R := sectionSpaceRestriction i p G
  let f := boundaryOneOfVertices a b
  let g := SSet.const (X := (Δ[1] : SSet.{u})) (R.app (op ⦋0⦌) a)
  have hab : R.app (op ⦋0⦌) a = R.app (op ⦋0⦌) b := by
    apply (strictSectionVertexEquiv p (i ≫ G)).injective
    apply Subtype.ext
    rw [strictSectionVertexEquiv_restriction, strictSectionVertexEquiv_restriction]
    change i ≫ (w a).val = i ≫ (w b).val
    rw [show (w a).val = F' from congrArg Subtype.val (w.apply_symm_apply _),
      show (w b).val = F from congrArg Subtype.val (w.apply_symm_apply _)]
    exact hRestr
  have hface (k : Fin 2) : (boundary.ι k : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) ≫ f =
      if k = 0 then SSet.yonedaEquiv.symm b else SSet.yonedaEquiv.symm a := by
    simpa only [Equiv.apply_symm_apply] using boundaryOneOfVertices_face (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) k
  have sq : CommSq f (boundary 1).ι R g := ⟨by
    apply boundary.hom_ext
    intro k
    rw [← Category.assoc, hface, ← Category.assoc, boundary.ι_ι]
    fin_cases k
    · dsimp only [g]
      rw [ite_eq_left (by decide), SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const, hab]
    · dsimp only [g]
      rw [ite_eq_right (by decide), SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const]⟩
  have hKan' : IsPointwiseRelativeLeftKanExtension P (i ≫ F') p G F' :=
    (isPointwiseRelativeLeftKanExtension_iff_forall rfl hF').2 hKan
  have hFirst : boundaryFamilyFirstVertex 0 (sectionSpaceParameterFamily p G f) = F' := by
    rw [boundaryFamilyFirstVertex_eq, ← strictSectionVertexEquiv_parameter]
    have ha : f.app (op ⦋0⦌) (boundaryFirstVertex 0) = a := by
      have hh := congrArg SSet.yonedaEquiv (hface 1)
      rw [ite_eq_right (by decide), Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at hh
      exact hh
    rw [ha]
    exact congrArg Subtype.val (w.apply_symm_apply _)
  have hLift := hasLift_sectionSpaceRestriction P 0 p G hp sq (hFirst.symm ▸ hKan')
  obtain ⟨l⟩ := hLift.exists_lift
  let H := sectionSpaceParameterFamily p G l.l
  have hLface (k : Fin 2) : stdSimplex.δ k ≫ l.l =
      if k = 0 then SSet.yonedaEquiv.symm b else SSet.yonedaEquiv.symm a := by
    rw [← boundary.ι_ι, Category.assoc, l.fac_left, hface]
  have hx (k : Fin 2) : l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
      if k = 0 then a else b := by
    fin_cases k
    · have hh := congrArg SSet.yonedaEquiv (hLface 1)
      rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
        ite_eq_right (by decide), Equiv.apply_symm_apply] at hh
    · have hh := congrArg SSet.yonedaEquiv (hLface 0)
      rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
        ite_eq_left rfl, Equiv.apply_symm_apply] at hh
  refine ⟨H, sectionSpaceParameterFamily_base p G l.l, ?_, ?_, ?_⟩
  · rw [← strictSectionVertexEquiv_parameter, hx, ite_eq_left rfl]
    exact congrArg Subtype.val (w.apply_symm_apply _)
  · rw [← strictSectionVertexEquiv_parameter, hx, ite_eq_right (by decide)]
    exact congrArg Subtype.val (w.apply_symm_apply _)
  · rw [← sectionSpaceParameterFamily_restriction, l.fac_right]
    have hconst : g = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm (R.app (op ⦋0⦌) a) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst, sectionSpaceParameterFamily_parameter]
    have hpoint := strictSectionVertexEquiv_parameter p (i ≫ G)
      (SSet.yonedaEquiv.symm (R.app (op ⦋0⦌) a))
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply,
      strictSectionVertexEquiv_restriction] at hpoint
    have hs : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ▷ (fullSubcategory B P : SSet.{u})) =
        snd Δ[1] _ ≫ lift (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hs, Category.assoc, ← hpoint]
    change _ ≫ i ≫ (w a).val = _
    rw [show (w a).val = F' from congrArg Subtype.val (w.apply_symm_apply _)]

private theorem evaluate_congr {X S T A Y : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (ev : pullback π p ⟶ Y) {f g : T ⟶ A}
    (hf : f ≫ π = σ) (hg : g ≫ π = σ) (h : f = g) :
    evaluate p ev f hf = evaluate p ev g hg := by
  subst h
  rfl

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_restrictionData {X S Y Z : SSet.{u}}
    (p : X ⟶ S) (P : ObjectProperty X.HomotopyCategory) (q : Y ⟶ Z) :
    ∃ R : RestrictionData p P q, ∀ (T : SSet.{u}) (s : T ⟶ S),
      Function.Bijective (evaluatePair (selectedIn P) p q R.evB₀ R.evBZ R.evB_comm s) := by
  let δ := selectedIn P
  let p₀ := δ ≫ p
  obtain ⟨A, πA, evA, hA⟩ := exists_unrestrictedPushforward (Y := Y) p
  obtain ⟨W, πW, evW, hW⟩ := exists_unrestrictedPushforward (Y := Y) p₀
  obtain ⟨V, πV, evV, hV⟩ := exists_unrestrictedPushforward (Y := Z) p
  obtain ⟨U, πU, evU, hU⟩ := exists_unrestrictedPushforward (Y := Z) p₀
  change (∀ T s, Function.Bijective (fun f : {f : T ⟶ A // f ≫ πA = s} ↦
    evaluate p evA f.val f.property)) at hA
  change (∀ T s, Function.Bijective (fun f : {f : T ⟶ W // f ≫ πW = s} ↦
    evaluate p₀ evW f.val f.property)) at hW
  change (∀ T s, Function.Bijective (fun f : {f : T ⟶ V // f ≫ πV = s} ↦
    evaluate p evV f.val f.property)) at hV
  change (∀ T s, Function.Bijective (fun f : {f : T ⟶ U // f ≫ πU = s} ↦
    evaluate p₀ evU f.val f.property)) at hU
  obtain ⟨⟨g, hg⟩, hge⟩ := (hU W πW).2 (evW ≫ q)
  obtain ⟨⟨k, hk⟩, hke⟩ := (hU V πV).2 (sourceChange δ p πV ≫ evV)
  change evaluate p₀ evU g hg = evW ≫ q at hge
  change evaluate p₀ evU k hk = sourceChange δ p πV ≫ evV at hke
  let B := pullback g k
  let πB : B ⟶ S := pullback.fst g k ≫ πW
  have hπ : pullback.snd g k ≫ πV = πB := by
    rw [← hk, ← Category.assoc, ← pullback.condition, Category.assoc, hg]
  let evB₀ := evaluate p₀ evW (pullback.fst g k) rfl
  let evBZ := evaluate p evV (pullback.snd g k) hπ
  have hB : evB₀ ≫ q = sourceChange δ p πB ≫ evBZ := by
    refine (evaluate_postcomp p₀ g hg q evW evU hge (pullback.fst g k) rfl).symm.trans ?_
    refine Eq.trans ?_ (evaluate_restrict δ p k hk evV evU hke (pullback.snd g k) hπ)
    exact evaluate_congr p₀ evU _ _ pullback.condition
  have hEval (T : SSet.{u}) (s : T ⟶ S) (m : T ⟶ B) (hm : m ≫ πB = s) :
      evaluate p₀ evB₀ m hm = evaluate p₀ evW (m ≫ pullback.fst g k) ((Category.assoc _ _ _).trans hm) ∧
      evaluate p evBZ m hm = evaluate p evV (m ≫ pullback.snd g k)
        ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hπ).trans hm)) := by
    constructor
    · subst s
      exact (evaluate_shape p₀ evW (pullback.fst g k) rfl m).symm
    · subst s
      exact (evaluate_shape p evV (pullback.snd g k) hπ m).symm
  have hBp (T : SSet.{u}) (s : T ⟶ S) :
      Function.Bijective (evaluatePair δ p q evB₀ evBZ hB s) := by
    constructor
    · intro m n hmn
      have h₀ := congrArg (fun x ↦ x.val.1) hmn
      have h₁ := congrArg (fun x ↦ x.val.2) hmn
      change evaluate p₀ evB₀ m.val m.property = evaluate p₀ evB₀ n.val n.property at h₀
      change evaluate p evBZ m.val m.property = evaluate p evBZ n.val n.property at h₁
      rw [(hEval T s m.val m.property).1, (hEval T s n.val n.property).1] at h₀
      rw [(hEval T s m.val m.property).2, (hEval T s n.val n.property).2] at h₁
      apply Subtype.ext
      apply pullback.hom_ext
      · let mW : {u : T ⟶ W // u ≫ πW = s} := ⟨m.val ≫ pullback.fst g k,
          (Category.assoc _ _ _).trans m.property⟩
        let nW : {u : T ⟶ W // u ≫ πW = s} := ⟨n.val ≫ pullback.fst g k,
          (Category.assoc _ _ _).trans n.property⟩
        exact congrArg Subtype.val ((hW T s).1 (a₁ := mW) (a₂ := nW) h₀)
      · let mV : {u : T ⟶ V // u ≫ πV = s} := ⟨m.val ≫ pullback.snd g k,
          (Category.assoc _ _ _).trans ((congrArg (m.val ≫ ·) hπ).trans m.property)⟩
        let nV : {u : T ⟶ V // u ≫ πV = s} := ⟨n.val ≫ pullback.snd g k,
          (Category.assoc _ _ _).trans ((congrArg (n.val ≫ ·) hπ).trans n.property)⟩
        exact congrArg Subtype.val ((hV T s).1 (a₁ := mV) (a₂ := nV) h₁)
    · rintro ⟨⟨F, G⟩, hFG⟩
      obtain ⟨⟨u, hu⟩, hFu⟩ := (hW T s).2 F
      obtain ⟨⟨v, hv⟩, hGv⟩ := (hV T s).2 G
      change evaluate p₀ evW u hu = F at hFu
      change evaluate p evV v hv = G at hGv
      have huv : u ≫ g = v ≫ k := by
        apply congrArg Subtype.val ((hU T s).1 (a₁ := ⟨u ≫ g, by rw [Category.assoc, hg, hu]⟩)
          (a₂ := ⟨v ≫ k, by rw [Category.assoc, hk, hv]⟩) ?_)
        change evaluate p₀ evU (u ≫ g) _ = evaluate p₀ evU (v ≫ k) _
        rw [evaluate_postcomp p₀ g hg q evW evU hge u hu,
          evaluate_restrict δ p k hk evV evU hke v hv, hFu, hGv]
        exact hFG
      let m := pullback.lift u v huv
      have hm : m ≫ πB = s := by rw [← Category.assoc, pullback.lift_fst, hu]
      refine ⟨⟨m, hm⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact ((hEval T s m hm).1).trans <|
          (evaluate_congr p₀ evW _ hu (pullback.lift_fst u v huv)).trans hFu
      · exact ((hEval T s m hm).2).trans <|
          (evaluate_congr p evV _ hv (pullback.lift_snd u v huv)).trans hGv
  have hφev : (sourceChange δ p πA ≫ evA) ≫ q =
      sourceChange δ p πA ≫ evA ≫ q := Category.assoc _ _ _
  obtain ⟨⟨φ, hφπ⟩, hφ⟩ := (hBp A πA).2 ⟨⟨sourceChange δ p πA ≫ evA, evA ≫ q⟩, hφev⟩
  refine ⟨⟨A, πA, evA, hA, B, πB, evB₀, evBZ, hB, fun T s ↦ (hBp T s).1,
    φ, hφπ, ?_, ?_⟩, hBp⟩
  · exact congrArg (fun x ↦ x.val.1) hφ
  · exact congrArg (fun x ↦ x.val.2) hφ

private theorem evaluate_comp_parameter {X S T U A Y : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (ev : pullback π p ⟶ Y) (f : T ⟶ A) (hf : f ≫ π = σ)
    (v : U ⟶ T) {τ : U ⟶ S} (hv : v ≫ σ = τ) :
    evaluate p ev (v ≫ f) (by rw [Category.assoc, hf, hv]) =
      shapeChange p v hv ≫ evaluate p ev f hf :=
  (congrArg (· ≫ ev) (shapeChange_comp p v f hv hf).symm).trans (Category.assoc _ _ _)

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_representedRestrictionPullback {X S Y M N : SSet.{u}}
    {p : X ⟶ S} {P : ObjectProperty X.HomotopyCategory} {q : Y ⟶ S}
    (R : RestrictionData p P q)
    (hB : ∀ (T : SSet.{u}) (s : T ⟶ S), Function.Bijective
      (evaluatePair (selectedIn P) p q R.evB₀ R.evBZ R.evB_comm s))
    (b : X ⟶ S) {πM : M ⟶ S} {πN : N ⟶ S}
    {evM : pullback πM p ⟶ Y} {evN : pullback πN (selectedIn P ≫ p) ⟶ Y}
    {hevM : evM ≫ q = pullback.snd πM p ≫ b}
    {hevN : evN ≫ q = pullback.snd πN (selectedIn P ≫ p) ≫ selectedIn P ≫ b}
    (hM : IsPushforward X p b q M πM evM hevM)
    (hN : IsPushforward _ (selectedIn P ≫ p) (selectedIn P ≫ b) q N πN evN hevN) :
    ∃ (j : M ⟶ R.A) (hj : j ≫ R.πA = πM) (k : N ⟶ R.B) (hk : k ≫ R.πB = πN)
      (f : M ⟶ N) (hf : f ≫ πN = πM),
      evaluate p R.evA j hj = evM ∧
      evaluate (selectedIn P ≫ p) R.evB₀ k hk = evN ∧
      evaluate p R.evBZ k hk = pullback.snd πN p ≫ b ∧
      evaluate (selectedIn P ≫ p) evN f hf = sourceChange (selectedIn P) p πM ≫ evM ∧
      IsPullback j f R.φ k := by
  let δ := selectedIn P
  let p₀ := δ ≫ p
  obtain ⟨⟨j, hj⟩, hjev⟩ := (R.representsA M πM).2 evM
  change evaluate p R.evA j hj = evM at hjev
  have hw : evN ≫ q = sourceChange δ p πN ≫ pullback.snd πN p ≫ b := by
    rw [← Category.assoc, sourceChange_snd]
    exact hevN
  obtain ⟨⟨k, hk⟩, hkev⟩ := (hB N πN).2 ⟨⟨evN, pullback.snd πN p ≫ b⟩, hw⟩
  have hk₀ : evaluate p₀ R.evB₀ k hk = evN := congrArg (fun x ↦ x.val.1) hkev
  have hk₁ : evaluate p R.evBZ k hk = pullback.snd πN p ≫ b := congrArg (fun x ↦ x.val.2) hkev
  have hM₀ : (sourceChange δ p πM ≫ evM) ≫ q = pullback.snd πM p₀ ≫ δ ≫ b := by
    rw [Category.assoc, hevM, ← Category.assoc, sourceChange_snd, Category.assoc]
  obtain ⟨f, hf, hfev⟩ := HigherAlgebra.Module.exists_transpose_eq hN πM
    (sourceChange δ p πM ≫ evM) hM₀
  change evaluate p₀ evN f hf = sourceChange δ p πM ≫ evM at hfev
  have hs : j ≫ R.φ = f ≫ k := by
    apply congrArg Subtype.val ((hB M πM).1
      (a₁ := ⟨j ≫ R.φ, by rw [Category.assoc, R.φ_base, hj]⟩)
      (a₂ := ⟨f ≫ k, by rw [Category.assoc, hk, hf]⟩) ?_)
    apply Subtype.ext
    apply Prod.ext
    · change evaluate p₀ R.evB₀ (j ≫ R.φ) _ = evaluate p₀ R.evB₀ (f ≫ k) _
      rw [evaluate_restrict δ p R.φ R.φ_base R.evA R.evB₀ R.φ_source j hj,
        hjev, evaluate_comp_parameter p₀ R.evB₀ k hk f hf, hk₀, ← hfev]
    · change evaluate p R.evBZ (j ≫ R.φ) _ = evaluate p R.evBZ (f ≫ k) _
      rw [evaluate_postcomp p R.φ R.φ_base q R.evA R.evBZ R.φ_target j hj,
        hjev, hevM, evaluate_comp_parameter p R.evBZ k hk f hf, hk₁, shapeChange_snd_assoc]
  refine ⟨j, hj, k, hk, f, hf, hjev, hk₀, hk₁, hfev, ⟨⟨hs⟩, ⟨?_⟩⟩⟩
  have hP (t : PullbackCone R.φ k) : t.fst ≫ R.πA = t.snd ≫ πN := by
    rw [← R.φ_base, ← hk, ← Category.assoc, t.condition, Category.assoc]
  have hCompat (t : PullbackCone R.φ k) :
      evaluate p₀ evN t.snd rfl = sourceChange δ p (t.snd ≫ πN) ≫
        evaluate p R.evA t.fst (hP t) ∧
      evaluate p R.evA t.fst (hP t) ≫ q = pullback.snd (t.snd ≫ πN) p ≫ b := by
    let x := t.snd ≫ πN
    have hh : (t.fst ≫ R.φ) ≫ R.πB = x := by rw [Category.assoc, R.φ_base, hP]
    have hh' : (t.snd ≫ k) ≫ R.πB = x := by rw [Category.assoc, hk]
    have H {K W : SSet.{u}} (a : K ⟶ S) (e : pullback R.πB a ⟶ W) :
        evaluate a e (t.fst ≫ R.φ) hh = evaluate a e (t.snd ≫ k) hh' := by
      exact evaluate_congr a e hh hh' t.condition
    constructor
    · have hh₀ := H p₀ R.evB₀
      rw [evaluate_restrict δ p R.φ R.φ_base R.evA R.evB₀ R.φ_source t.fst (hP t),
        evaluate_shape p₀ R.evB₀ k hk t.snd, hk₀] at hh₀
      exact hh₀.symm
    · have hh₁ := H p R.evBZ
      rw [evaluate_postcomp p R.φ R.φ_base q R.evA R.evBZ R.φ_target t.fst (hP t),
        evaluate_shape p R.evBZ k hk t.snd, hk₁, shapeChange_snd_assoc] at hh₁
      exact hh₁
  have hLift (t : PullbackCone R.φ k) : ∃ (l : t.pt ⟶ M) (hl : l ≫ πM = t.snd ≫ πN),
      l ≫ j = t.fst ∧ l ≫ f = t.snd := by
    obtain ⟨l, hl, hlev⟩ := HigherAlgebra.Module.exists_transpose_eq hM _
      (evaluate p R.evA t.fst (hP t)) (hCompat t).2
    change evaluate p evM l hl = evaluate p R.evA t.fst (hP t) at hlev
    refine ⟨l, hl, ?_, ?_⟩
    · apply congrArg Subtype.val ((R.representsA _ _).1
        (a₁ := ⟨l ≫ j, by rw [Category.assoc, hj, hl]⟩)
        (a₂ := ⟨t.fst, hP t⟩) ?_)
      change evaluate p R.evA (l ≫ j) _ = evaluate p R.evA t.fst _
      have he := evaluate_comp_parameter p R.evA j hj l hl
      rw [hjev] at he
      exact he.trans hlev
    · have hlN : (l ≫ f) ≫ πN = t.snd ≫ πN := by rw [Category.assoc, hf, hl]
      apply HigherAlgebra.Module.eq_of_transpose_eq hN hlN (rfl : t.snd ≫ πN = t.snd ≫ πN)
      change evaluate p₀ evN (l ≫ f) hlN = evaluate p₀ evN t.snd rfl
      rw [evaluate_restrict δ p f hf evM evN hfev l hl, hlev]
      exact (hCompat t).1.symm
  choose l hl hl₀ hl₁ using hLift
  refine PullbackCone.IsLimit.mk hs l hl₀ hl₁ (fun t m hm₀ hm₁ ↦ ?_)
  have hm : m ≫ πM = t.snd ≫ πN := by rw [← hj, ← Category.assoc, hm₀, hP]
  apply HigherAlgebra.Module.eq_of_transpose_eq hM hm (hl t)
  change evaluate p evM m hm = evaluate p evM (l t) (hl t)
  have ha : (l t) ≫ j = t.fst := hl₀ t
  calc
    _ = evaluate p R.evA (m ≫ j) _ := by rw [evaluate_comp_parameter p R.evA j hj m hm, hjev]
    _ = evaluate p R.evA (l t ≫ j) _ :=
      evaluate_congr p R.evA _ _ (hm₀.trans ha.symm)
    _ = _ := by rw [evaluate_comp_parameter p R.evA j hj (l t) (hl t), hjev]

private theorem representedKanVertex_map {X S M A C : SSet.{u}}
    (p : X ⟶ S) (P : ObjectProperty X.HomotopyCategory) (q : C ⟶ S)
    {πA : A ⟶ S} {πM : M ⟶ S} {evA : pullback πA p ⟶ C} {evM : pullback πM p ⟶ C}
    (j : M ⟶ A) (hj : j ≫ πA = πM) (hev : evaluate p evA j hj = evM) (v : M _⦋0⦌) :
    representedKanVertex p P q πA evA (j.app (op ⦋0⦌) v) ↔
      representedKanVertex p P q πM evM v := by
  let s : (Δ[0] : SSet.{u}) ⟶ M := SSet.yonedaEquiv.symm v
  have hv : SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) v) = s ≫ j :=
    (SSet.yonedaEquiv_symm_comp v j).symm
  have hBase : (s ≫ j) ≫ πA = s ≫ πM := by rw [Category.assoc, hj]
  let V (a : (Δ[0] : SSet.{u}) ⟶ A) : Prop :=
    ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (a ≫ πA) p)) q
      (evaluate p evA a rfl) x
  change V (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) v)) ↔ _
  rw [hv]
  have compareBase {a b : (Δ[0] : SSet.{u}) ⟶ S} (e : a = b)
      (h : (s ≫ j) ≫ πA = a) :
      (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd a p)) q
        (evaluate p evA (s ≫ j) h) x) ↔
      (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd b p)) q
        (evaluate p evA (s ≫ j) (h.trans e)) x) := by
    subst b
    rfl
  refine (compareBase hBase rfl).trans ?_
  have h := evaluate_shape p evA j hj s
  rw [hev] at h
  have h' : evaluate p evA (s ≫ j) (rfl.trans hBase) = evaluate p evM s rfl := h
  rw [h']
  rfl

private theorem trivialKanFibrations_representedRestriction {X S Y : SSet.{u}}
    [S.Quasicategory] {p : X ⟶ S} {P : ObjectProperty X.HomotopyCategory} {q : Y ⟶ S}
    (R : RestrictionData p P q)
    (hB : ∀ (T : SSet.{u}) (s : T ⟶ S), Function.Bijective
      (evaluatePair (selectedIn P) p q R.evB₀ R.evBZ R.evB_comm s))
    (hp : InnerFibration p) (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (hq : SimplicialMap.IsCategoricalFibration q)
    (hpres : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e → IsCocartesianEdge p (e ≫ selectedIn P))
    {M N : SSet.{u}} {j : M ⟶ R.A} {k : N ⟶ R.B} {f : M ⟶ N}
    (hpb : IsPullback j f R.φ k)
    (hV : ∀ n : N _⦋0⦌, ∃ m : M _⦋0⦌,
      representedKanVertex p P q R.πA R.evA (j.app (op ⦋0⦌) m) ∧
      f.app (op ⦋0⦌) m = n) :
    trivialKanFibrations ((R.A₀.preimage j).ι ≫ f) := by
  obtain ⟨φ₀, hφ₀, ht⟩ := relativeLeftKanPushforwardTrivialFibration
    X S Y S p P q hp hp₀ hq hpres R.A R.πA R.evA R.representsA R.B R.πB R.evB₀ R.evBZ
    R.evB_comm hB R.φ R.φ_base R.φ_source R.φ_target
  have hRange : Subcomplex.range k ≤ R.B₀ := range_le_fullSubcategory_of_vertices _ _ (fun n ↦ by
    obtain ⟨m, hm, hmn⟩ := hV n
    refine ⟨j.app _ m, hm, ?_⟩
    change (j ≫ R.φ).app _ m = k.app _ n
    rw [hpb.w]
    exact congrArg (k.app _) hmn)
  let k₀ := R.B₀.lift k hRange
  exact HigherAlgebra.Module.trivialKanFibrations_pullbackPreimageRestriction hpb R.A₀ R.B₀
    φ₀ hφ₀ ht k₀ (Subcomplex.lift_ι _ _)

open HigherAlgebra
open HigherAlgebra.FinitePointed (ρ)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda)
open HomotopyCategory (homMk homMk_comp_homMk)

private theorem restriction_evaluateSection
    {X S C M N : SSet.{u}} {p : X ⟶ S} (P : ObjectProperty X.HomotopyCategory)
    {πM : M ⟶ S} {πN : N ⟶ S}
    {evM : pullback πM p ⟶ C} {evN : pullback πN (selectedIn P ≫ p) ⟶ C}
    (f : M ⟶ N) (hf : f ≫ πN = πM)
    (hfev : evaluate (selectedIn P ≫ p) evN f hf = sourceChange (selectedIn P) p πM ≫ evM)
    (d : S ⟶ (fullSubcategory X P : SSet.{u})) (hd : d ≫ (selectedIn P ≫ p) = 𝟙 S)
    (δ : S ⟶ X) (hδ : δ ≫ p = 𝟙 S) (hdiag : d ≫ selectedIn P = δ) :
    f ≫ HigherAlgebra.Module.evaluatePushforwardSection d hd evN =
      HigherAlgebra.Module.evaluatePushforwardSection δ hδ evM := by
  let p₀ := selectedIn P ≫ p
  let a := pullback.lift (𝟙 M) (πM ≫ d) (by
    rw [Category.id_comp, Category.assoc, hd, Category.comp_id])
  have h₁ : a ≫ shapeChange p₀ f hf =
      f ≫ pullback.lift (𝟙 N) (πN ≫ d) (by
        rw [Category.id_comp, Category.assoc, hd, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, shapeChange_fst, ← Category.assoc a, pullback.lift_fst,
        Category.id_comp, Category.assoc f, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, shapeChange_snd, pullback.lift_snd,
        Category.assoc f, pullback.lift_snd, ← Category.assoc f, hf]
  have h₂ : a ≫ sourceChange (selectedIn P) p πM =
      pullback.lift (𝟙 M) (πM ≫ δ) (by
        rw [Category.id_comp, Category.assoc, hδ, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, sourceChange_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, sourceChange_snd, ← Category.assoc a, pullback.lift_snd,
        pullback.lift_snd, Category.assoc, hdiag]
  unfold HigherAlgebra.Module.evaluatePushforwardSection
  rw [← Category.assoc f, ← h₁, Category.assoc]
  change a ≫ evaluate p₀ evN f hf = _
  rw [hfev, ← Category.assoc, h₂]

private theorem exists_vertex_over_restriction
    {X S C M N : SSet.{u}} {p : X ⟶ S} (P : ObjectProperty X.HomotopyCategory)
    (b : X ⟶ S) (q : C ⟶ S)
    {πM : M ⟶ S} {πN : N ⟶ S}
    {evM : pullback πM p ⟶ C} {evN : pullback πN (selectedIn P ≫ p) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM p ≫ b}
    {hevN : evN ≫ q = pullback.snd πN (selectedIn P ≫ p) ≫ selectedIn P ≫ b}
    (hM : IsPushforward X p b q M πM evM hevM)
    (hN : IsPushforward _ (selectedIn P ≫ p) (selectedIn P ≫ b) q N πN evN hevN)
    (f : M ⟶ N) (hf : f ≫ πN = πM)
    (hfev : evaluate (selectedIn P ≫ p) evN f hf = sourceChange (selectedIn P) p πM ≫ evM)
    (hext : ∀ (s : (Δ[0] : SSet.{u}) ⟶ S) (F₀ : pullback s (selectedIn P ≫ p) ⟶ C),
      F₀ ≫ q = pullback.snd s (selectedIn P ≫ p) ≫ selectedIn P ≫ b →
      ∃ F : pullback s p ⟶ C, sourceChange (selectedIn P) p s ≫ F = F₀ ∧
        F ≫ q = pullback.snd s p ≫ b ∧
        ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s p)) q F x)
    (n : N _⦋0⦌) :
    ∃ m : M _⦋0⦌, representedKanVertex p P q πM evM m ∧ f.app (op ⦋0⦌) m = n := by
  let p₀ := selectedIn P ≫ p
  let δ := selectedIn P
  let v := SSet.yonedaEquiv.symm n
  let s := v ≫ πN
  let F₀ := evaluate p₀ evN v rfl
  have hF₀ : F₀ ≫ q = pullback.snd s p₀ ≫ δ ≫ b := by
    rw [Category.assoc, hevN, shapeChange_snd_assoc]
  obtain ⟨F, hF₁, hF₂, hKan⟩ := hext s F₀ hF₀
  obtain ⟨u, hu, hF⟩ := HigherAlgebra.Module.exists_transpose_eq hM s F hF₂
  have hFu : evaluate p evM u hu = F := hF
  let m := SSet.yonedaEquiv u
  have hm : SSet.yonedaEquiv.symm m = u := Equiv.symm_apply_apply _ _
  have huf : u ≫ f = v := by
    have huf' : (u ≫ f) ≫ πN = s := by rw [Category.assoc, hf, hu]
    apply HigherAlgebra.Module.eq_of_transpose_eq hN huf' (rfl : v ≫ πN = s)
    change evaluate p₀ evN (u ≫ f) huf' = F₀
    rw [evaluate_restrict δ p f hf evM evN hfev u hu, hFu, hF₁]
  refine ⟨m, ?_, ?_⟩
  · let V (w : (Δ[0] : SSet.{u}) ⟶ M) : Prop :=
      ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (w ≫ πM) p)) q
        (evaluate p evM w rfl) x
    change V (SSet.yonedaEquiv.symm m)
    rw [hm]
    have compareBase {a b' : (Δ[0] : SSet.{u}) ⟶ S} (e : a = b') (h : u ≫ πM = a) :
        (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd a p)) q
          (evaluate p evM u h) x) ↔
        ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd b' p)) q
          (evaluate p evM u (h.trans e)) x := by
      subst b'
      rfl
    apply (compareBase hu rfl).2
    rw [hFu]
    exact hKan
  · change f.app (op ⦋0⦌) (SSet.yonedaEquiv u) = n
    rw [← SSet.yonedaEquiv_comp, huf]
    exact Equiv.apply_symm_apply _ _

private theorem exists_moduleDiagramRestriction
    {O C M : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration (e₀ r)]
    {q : C ⟶ O} (hq : SimplicialMap.IsCategoricalFibration q) (hqc : categoricalFibrations q)
    {πM : M ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q M πM evM hevM)
    (diag : O ⟶ (KO r : SSet.{u})) (hdiag : diag ≫ (KO r).ι = curry (snd Δ[1] O))
    (hdiag₀ : diag ≫ e₀ r = 𝟙 O)
    (hlift : ∀ (z : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) z) y),
      IsSemiInertEdge r e → ∃ (z' : C _⦋0⦌) (d : Edge z z'), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) :
    let K := equivalenceArrowSubcategory r
    let P : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun w ↦
      IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
    let D := fullSubcategory M (fun v ↦ representedKanVertex (e₀ r) P q πM evM (HomotopyCategory.objEquiv v))
    ∃ (Y : SSet.{u}) (π : Y ⟶ O) (ev : pullback π (K.ι ≫ e₀ r) ⟶ C)
        (δ : O ⟶ (K : SSet.{u})) (hδ : δ ≫ (K.ι ≫ e₀ r) = 𝟙 O)
        (f : M ⟶ Y),
      categoricalEquivalences (evaluatePushforwardSection δ hδ ev) ∧
      trivialKanFibrations (D.ι ≫ f) ∧
      f ≫ evaluatePushforwardSection δ hδ ev = evaluatePushforwardSection diag hdiag₀ evM := by
  intro K P D
  let p := e₀ r
  let b := e₁ r
  let a := K.ι ≫ p
  obtain ⟨Y, π, ev, hev, δ, hδ, hδdiag, hY, hYe⟩ := exists_equivalenceArrowPushforward r hqc diag hdiag
  obtain ⟨R, hR⟩ := exists_restrictionData p P q
  obtain ⟨j, hj, k, hk, f, hf, hjev, hk₀, hk₁, hfev, hpb⟩ :=
    exists_representedRestrictionPullback R hR b hM hY
  have hp₀ : IsCocartesianFibration a :=
    (isLeftFibration_of_fibration (fibration_of_trivialKanFibrations (trivialKanFibrations_equivalenceArrowSource r))).isCocartesianFibration
  have hpres := isCocartesianEdge_equivalenceArrowInclusion (r := r)
  have ext (s : (Δ[0] : SSet.{u}) ⟶ O) (F₀ : pullback s a ⟶ C)
      (hF₀ : F₀ ≫ q = pullback.snd s a ≫ K.ι ≫ b) :
      ∃ F : pullback s p ⟶ C, sourceChange K.ι p s ≫ F = F₀ ∧
        F ≫ q = pullback.snd s p ≫ b ∧
        ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s p)) q F x := by
    have hs : SSet.const (X := (Δ[0] : SSet.{u})) (SSet.yonedaEquiv s) = s := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let x := SSet.yonedaEquiv s
    change SSet.const (X := (Δ[0] : SSet.{u})) x = s at hs
    have hF₀' : F₀ ≫ q = sourceChange K.ι p s ≫ pullback.snd s p ≫ b := by
      rw [← Category.assoc, sourceChange_snd, Category.assoc]
      exact hF₀
    let V (w : (Δ[0] : SSet.{u}) ⟶ O) : Prop :=
      ∀ f₀ : pullback w a ⟶ C, f₀ ≫ q = sourceChange K.ι p w ≫ pullback.snd w p ≫ b →
        ∃ F : pullback w p ⟶ C, sourceChange K.ι p w ≫ F = f₀ ∧
          F ≫ q = pullback.snd w p ≫ b ∧
          ∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd w p)) q F y
    have hV : V (SSet.const x) := by
      intro g hg
      exact exists_leftKanExtension_equivalenceArrowFiber hqc diag hdiag hdiag₀ x hlift g hg
    exact (hs ▸ hV) F₀ hF₀'
  have hSur (n : Y _⦋0⦌) : ∃ m : M _⦋0⦌,
      representedKanVertex p P q R.πA R.evA (j.app (op ⦋0⦌) m) ∧ f.app (op ⦋0⦌) m = n := by
    obtain ⟨m, hm, hmn⟩ := exists_vertex_over_restriction P b q hM hY f hf hfev ext n
    exact ⟨m, (representedKanVertex_map p P q j hj hjev m).2 hm, hmn⟩
  have ht := trivialKanFibrations_representedRestriction R hR ‹InnerFibration p› hp₀ hq (fun e _ ↦ hpres e) hpb hSur
  have hD : R.A₀.preimage j = D := by
    ext n v
    rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    constructor
    · intro h b₀
      exact (representedKanVertex_map p P q j hj hjev _).1 (by
        change representedKanVertex p P q R.πA R.evA (j.app _ (M.map b₀.op v))
        rw [NatTrans.naturality_apply j]
        exact h b₀)
    · intro h b₀
      change representedKanVertex p P q R.πA R.evA (R.A.map b₀.op (j.app _ v))
      rw [← NatTrans.naturality_apply j]
      exact (representedKanVertex_map p P q j hj hjev _).2 (h b₀)
  refine ⟨Y, π, ev, δ, hδ, f, hYe, hD ▸ ht, ?_⟩
  exact restriction_evaluateSection P f hf hfev δ hδ diag hdiag₀ hδdiag

/-- An equivalence at the source of a naturality square over a fixed base
propagates across coCartesian horizontal edges. -/
private theorem isIso_homEdge_target_of_cocartesian
    {B C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {F' F : B ⟶ C}
    (H : SSet.Homotopy F' F) (G : B ⟶ O) (hH : H.h ≫ q = fst B Δ[1] ≫ G)
    {x y : B _⦋0⦌} (e : Edge x y)
    (hx : IsIso (homMk (homEdge H x)))
    (h₀ : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ F'))
    (h₁ : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ F)) :
    IsIso (homMk (homEdge H y)) := by
  rw [SSet.yonedaEquiv_symm_comp] at h₀ h₁
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (e.map F') (homEdge H y)
  obtain ⟨σ⟩ : Nonempty (Edge.CompStruct (homEdge H x) (e.map F) g) :=
    nonempty_compStruct_iff.2 ((homEdge_naturality H e).symm.trans (homMk_comp_homMk τ))
  let : IsIso (homMk (homEdge H x)) := hx
  have hg := (isCocartesianEdge_iff_of_compStruct (p := q) σ
    (isCocartesianEdge_of_isIso_homMk q (homEdge H x))).1 h₁
  apply HigherAlgebra.isIso_homMk_of_comp_eq_const (q := q) (homEdge H y)
    ((isCocartesianEdge_iff_of_compStruct (p := q) τ h₀).2 hg)
  rw [homEdge_yoneda, Category.assoc, hH, ← Category.assoc, lift_fst, SSet.const_comp]

/-- The Segal mapping-space condition detects equivalences by the components
on unary inert projections. -/
private theorem isIso_homEdge_of_unaryProjections
    {B C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ HigherAlgebra.FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {F' F : B ⟶ C} (H : SSet.Homotopy F' F)
    (G : B ⟶ HigherAlgebra.FinitePointed.nerve.{u})
    (hF : F ≫ p = G) (hF' : F' ≫ p = G) (hH : H.h ≫ p = fst B Δ[1] ≫ G)
    {y : B _⦋0⦌} {N : FinitePointed.{u}}
    (hy : G.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (z : ULift.{u} (Fin N.arity) → B _⦋0⦌) (d : ∀ j, Edge y (z j))
    (h₀ : ∀ j, EdgeOver G (d j) (ρ N j))
    (h₁ : ∀ j, IsCocartesianEdge p (SSet.yonedaEquiv.symm (d j).edge ≫ F'))
    (h₂ : ∀ j, IsCocartesianEdge p (SSet.yonedaEquiv.symm (d j).edge ≫ F))
    (hz : ∀ j, IsIso (homMk (homEdge H (z j)))) :
    IsIso (homMk (homEdge H y)) := by
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let w := homEdge H y
  let b (j : ULift.{u} (Fin N.arity)) := homEdge H (z j)
  let e (j : ULift.{u} (Fin N.arity)) := (d j).map F
  let e' (j : ULift.{u} (Fin N.arity)) := (d j).map F'
  have vertexF : p.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N :=
    (ConcreteCategory.congr_hom (congr_app hF _) y).trans hy
  have vertexF' : p.app (op ⦋0⦌) (F'.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N :=
    (ConcreteCategory.congr_hom (congr_app hF' _) y).trans hy
  have hVert (x : B _⦋0⦌) (M : FinitePointed.{u})
      (hx : G.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
      EdgeOver p (homEdge H x) (𝟙 M) := by
    change p.app (op ⦋1⦌) (homEdge H x).edge = ComposableArrows.mk₁ (𝟙 M)
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, hH,
      ← Category.assoc, lift_fst, SSet.const_comp, hx]
    let m : HigherAlgebra.FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ M
    change SSet.const m = _
    have hm : SSet.yonedaEquiv.symm (Edge.id m).edge = SSet.const m := by
      refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [← hm]
    apply congrArg SSet.yonedaEquiv.symm
    have hid : EdgeOver (𝟙 HigherAlgebra.FinitePointed.nerve.{u}) (Edge.id m) (𝟙 M) :=
      EdgeOver.id rfl
    exact hid
  have hw : EdgeOver p w (𝟙 N) := hVert y N hy
  have he (j : ULift.{u} (Fin N.arity)) : EdgeOver p (e j) (ρ N j) := by
    change (F ≫ p).app (op ⦋1⦌) (d j).edge = ComposableArrows.mk₁ (ρ N j)
    rw [hF]
    exact h₀ j
  have he' (j : ULift.{u} (Fin N.arity)) : EdgeOver p (e' j) (ρ N j) := by
    change (F' ≫ p).app (op ⦋1⦌) (d j).edge = ComposableArrows.mk₁ (ρ N j)
    rw [hF']
    exact h₀ j
  choose c τ using fun j ↦ exists_compStruct (e' j) (b j)
  have ht (j : ULift.{u} (Fin N.arity)) : Edge.CompStruct w (e j) (c j) :=
    (nonempty_compStruct_iff.2 ((homEdge_naturality H (d j)).symm.trans
      (homMk_comp_homMk (τ j).some))).some
  have hc (j : ULift.{u} (Fin N.arity)) : IsCocartesianLift p (c j) (ρ N j) := by
    have hj := (h₀ j).target
    have hbj : EdgeOver p (b j) (𝟙 (HigherAlgebra.FinitePointed.obj 1)) :=
      hVert (z j) _ hj
    have : IsIso (homMk (b j)) := hz j
    refine ⟨?_, ?_⟩
    · rw [← Category.comp_id (ρ N j)]
      exact (he' j).comp (τ j).some hbj
    · have hC : IsCocartesianEdge p (SSet.yonedaEquiv.symm (e' j).edge) := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        exact h₁ j
      exact (isCocartesianEdge_iff_of_compStruct (τ j).some hC).1
        (isCocartesianEdge_of_isIso_homMk p (b j))
  have hE (j : ULift.{u} (Fin N.arity)) : IsCocartesianLift p (e j) (ρ N j) := by
    refine ⟨he j, ?_⟩
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact h₂ j
  exact isIso_of_mappingSpaceProducts hw ht he
    (fun a ha ↦ hp.2.1 N N (𝟙 N) a _ ha vertexF _ e hE)
    (fun a ha ↦ hp.2.1 N N (𝟙 N) a _ ha vertexF' _ c hc)

private theorem exists_iso_fullSubcategory_pullback
    {A B : SSet.{u}} (P : ObjectProperty A.HomotopyCategory)
    (Q : ObjectProperty B.HomotopyCategory) (R : ObjectProperty A.HomotopyCategory)
    (g : (fullSubcategory A P : SSet.{u}) ⟶ B)
    (hR : ∀ v : A _⦋0⦌, R (HomotopyCategory.mk v) ↔
      ∃ w : (fullSubcategory A P : SSet.{u}) _⦋0⦌, w.val = v ∧
        Q (HomotopyCategory.mk (g.app (op ⦋0⦌) w))) :
    let i := (fullSubcategory A P).ι
    let j := (fullSubcategory B Q).ι
    let D := fullSubcategory A R
    ∃ I : pullback g j ≅ (D : SSet.{u}), I.hom ≫ D.ι = pullback.fst g j ≫ i := by
  intro i j D
  let T := fullSubcategory A P
  let E := fullSubcategory B Q
  have h₁ : Subcomplex.range D.ι ≤ T := range_le_fullSubcategory_of_vertices _ _ (fun v ↦ by
    obtain ⟨w, hw, -⟩ := (hR v.val).1 ((mem_fullSubcategory_obj_zero _ _).1 v.property)
    change P (HomotopyCategory.mk v.val)
    have hpw : P (HomotopyCategory.mk w.val) := (mem_fullSubcategory_obj_zero _ _).1 w.property
    exact (congrArg (fun z : A _⦋0⦌ ↦ P (HomotopyCategory.mk z)) hw) ▸ hpw)
  let u := T.lift D.ι h₁
  have hu : u ≫ i = D.ι := Subcomplex.lift_ι _ _
  have h₂ : Subcomplex.range (u ≫ g) ≤ E := range_le_fullSubcategory_of_vertices _ _ (fun v ↦ by
    obtain ⟨w, hw, hQ⟩ := (hR v.val).1 ((mem_fullSubcategory_obj_zero _ _).1 v.property)
    have hvw : u.app (op ⦋0⦌) v = w := Subtype.ext hw.symm
    change Q (HomotopyCategory.mk (g.app (op ⦋0⦌) (u.app (op ⦋0⦌) v)))
    rw [hvw]
    exact hQ)
  let v := E.lift (u ≫ g) h₂
  have hv : v ≫ j = u ≫ g := Subcomplex.lift_ι _ _
  let k := pullback.lift u v hv.symm
  let f := pullback.fst g j ≫ i
  have hk : k ≫ f = D.ι := by rw [← Category.assoc, pullback.lift_fst, hu]
  have hRange : Subcomplex.range f ≤ D := range_le_fullSubcategory_of_vertices _ _ (fun z ↦ by
    let w := (pullback.fst g j).app (op ⦋0⦌) z
    let b := (pullback.snd g j).app (op ⦋0⦌) z
    have hz : g.app (op ⦋0⦌) w = b.val :=
      ConcreteCategory.congr_hom (congr_app (pullback.condition (f := g) (g := j)) _) z
    exact (hR (f.app (op ⦋0⦌) z)).2 ⟨w, rfl, hz.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 b.property⟩)
  let l := D.lift f hRange
  have hl : l ≫ D.ι = f := Subcomplex.lift_ι _ _
  refine ⟨⟨l, k, ?_, ?_⟩, hl⟩
  · have : Mono f := mono_comp _ _
    apply (cancel_mono f).1
    rw [Category.assoc, hk, hl, Category.id_comp]
  · apply (cancel_mono D.ι).1
    rw [Category.assoc, hl, hk, Category.id_comp]

private theorem categoricalEquivalences_diagonalModules
    {O C M Alg A : SSet.{u}} [O.Quasicategory] [C.Quasicategory] [Alg.Quasicategory] [A.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration (e₀ r)]
    {q : C ⟶ O} (hq : SimplicialMap.IsCategoricalFibration q) (hqc : categoricalFibrations q)
    {πM : M ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q M πM evM hevM)
    (diag : O ⟶ (KO r : SSet.{u})) (hdiag : diag ≫ (KO r).ι = curry (snd Δ[1] O))
    (hdiag₀ : diag ≫ e₀ r = 𝟙 O)
    (hlift : ∀ (z : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) z) y),
      IsSemiInertEdge r e → ∃ (z' : C _⦋0⦌) (d : Edge z z'), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    (P : ObjectProperty M.HomotopyCategory) (θ : (fullSubcategory M P : SSet.{u}) ⟶ A)
    (hθ : categoricalFibrations θ) (φ : Alg ⊗ O ⟶ A) (hφ : categoricalEquivalences φ)
    (a : Alg _⦋0⦌) (ha : IsInitial Alg a) :
    let T := fullSubcategory Alg (fun x ↦ IsInitial Alg (HomotopyCategory.objEquiv x))
    let Q := essentialImageProperty ((T.ι ▷ O) ≫ φ)
    let PK : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun w ↦
      IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
    let R : ObjectProperty M.HomotopyCategory := fun v ↦
      representedKanVertex (e₀ r) PK q πM evM (HomotopyCategory.objEquiv v)
    (∀ v : M _⦋0⦌, R (HomotopyCategory.mk v) ↔
      ∃ w : (fullSubcategory M P : SSet.{u}) _⦋0⦌, w.val = v ∧
        Q (HomotopyCategory.mk (θ.app (op ⦋0⦌) w))) →
    let ψ := pullback.snd θ φ
    categoricalEquivalences (pullback.fst (ψ ≫ fst Alg O) (SSet.const (X := Δ[0]) a) ≫
      pullback.fst θ φ ≫ (fullSubcategory M P).ι ≫ evaluatePushforwardSection diag hdiag₀ evM) := by
  intro T Q PK R hR ψ
  let D := fullSubcategory M R
  let X' := pullback θ (fullSubcategory A Q).ι
  obtain ⟨κ, hκ, hκπ⟩ :=
    exists_categoricalEquivalences_fixedInitialBaseChange a ha φ hφ θ hθ
  obtain ⟨I, hI⟩ := exists_iso_fullSubcategory_pullback P Q R θ hR
  obtain ⟨Y, π, ev, δ, hδ, f, hY, hf, hEval⟩ :=
    exists_moduleDiagramRestriction hq hqc hM diag hdiag hdiag₀ hlift
  have hDf : categoricalEquivalences (D.ι ≫ f) :=
    categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)
  have hComp : categoricalEquivalences ((κ ≫ I.hom) ≫ (D.ι ≫ f) ≫ evaluatePushforwardSection δ hδ ev) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.comp_mem _ _ hκ (categoricalEquivalences.of_isIso I.hom))
      (categoricalEquivalences.comp_mem _ _ hDf hY)
  have hx : κ ≫ I.hom ≫ D.ι = pullback.fst (ψ ≫ fst Alg O) (SSet.const (X := Δ[0]) a) ≫
      pullback.fst θ φ ≫ (fullSubcategory M P).ι := by
    rw [hI, ← Category.assoc κ, hκπ, Category.assoc]
  have hc : (κ ≫ I.hom) ≫ (D.ι ≫ f) ≫ evaluatePushforwardSection δ hδ ev =
      pullback.fst (ψ ≫ fst Alg O) (SSet.const (X := Δ[0]) a) ≫ pullback.fst θ φ ≫
        (fullSubcategory M P).ι ≫ evaluatePushforwardSection diag hdiag₀ evM := by
    rw [Category.assoc D.ι, hEval, ← Category.assoc _ D.ι, Category.assoc κ, hx]
    rw [Category.assoc, Category.assoc]
  exact hc ▸ hComp


open HigherAlgebra.Quasicategory (EdgeOver)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories (IsPointed exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open scoped CategoryTheory.Prod

set_option maxHeartbeats 850000 in
private theorem initialAlgebra_of_cocartesian
    {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (hq : IsOperadFibration (q ≫ r) r q) :
    let W := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory W (fun a ↦ IsOperadMap r (q ≫ r) (V (HomotopyCategory.objEquiv a)).left)
    (∀ a : (Alg : SSet.{u}) _⦋0⦌,
      (∀ y, IsRelativeLeftKanExtensionAt
        (fun x : O.HomotopyCategory ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
          ComposableArrows.mk₀ (FinitePointed.obj 0)) q (V a.val).left y) →
      IsInitial (Alg : SSet.{u}) a) →
    ∀ (F : O ⟶ C) (_ : F ≫ q = 𝟙 O),
      (∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsCocartesianEdge q (e ≫ F)) →
      ∃ a : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) a ∧ (V a.val).left = F := by
  intro W V Alg hinit F hF hSections
  let a := V.symm (Over.homMk F hF)
  have hEv : (V a).left = F := congrArg Over.Hom.left (V.apply_symm_apply _)
  have hOp : IsOperadMap r (q ≫ r) (V a).left := by
    rw [hEv]
    refine ⟨by rw [← Category.assoc, hF, Category.id_comp], fun d hd ↦ ?_⟩
    exact (hq.isInertEdge_iff (d ≫ F)).2 ⟨hSections d, by rwa [Category.assoc, hF, Category.comp_id]⟩
  let a' : (Alg : SSet.{u}) _⦋0⦌ := ⟨a, (mem_fullSubcategory_obj_zero _ _).2 hOp⟩
  refine ⟨a', hinit _ ?_, hEv⟩
  let P₀ : ObjectProperty O.HomotopyCategory := fun x ↦
    r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = ComposableArrows.mk₀ (FinitePointed.obj 0)
  have hP : P₀ = initialProperty O := funext (fun x ↦
    propext (isInitial_iff_over_zero hr hPt (HomotopyCategory.objEquiv x)).symm)
  obtain ⟨z, hz⟩ := hPt
  intro y
  obtain ⟨e, he₁, he₀⟩ := hz.1.exists_hom y
  let d : Edge z y := Edge.mk e he₁ he₀
  change IsRelativeLeftKanExtensionAt P₀ q (V a).left y
  rw [hP, hEv]
  apply (isRelativeLeftKanAt_initialComma_iff q F hz.1 d).2
  exact hSections (SSet.yonedaEquiv.symm e)

set_option maxHeartbeats 650000 in
/-- A transformation over the base between initial algebras has equivalence components. -/
private theorem isIso_homEdge_of_initialAlgebra
    {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {r : O ⟶ FinitePointed.nerve.{u}} :
    let W := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory W (fun a ↦ IsOperadMap r (q ≫ r) (V (HomotopyCategory.objEquiv a)).left)
    ∀ (a₀ a₁ : (Alg : SSet.{u}) _⦋0⦌),
      IsInitial (Alg : SSet.{u}) a₀ → IsInitial (Alg : SSet.{u}) a₁ →
      ∀ (H : SSet.Homotopy (V a₀.val).left (V a₁.val).left),
        H.h ≫ q = fst O Δ[1] → ∀ x, IsIso (HomotopyCategory.homMk (homEdge H x)) := by
  intro W V Alg a₀ a₁ h₀ h₁ H hH x
  let : (Over.mk q).left.Quasicategory := inferInstanceAs C.Quasicategory
  let : W.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 O)
  let : (Alg : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let E := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q)
  let α := (E (Δ[1] : SSet.{u})).symm ⟨H.h, hH.trans (Category.comp_id _).symm⟩
  have hα : (E _ α).val = H.h := congrArg Subtype.val ((E _).apply_symm_apply _)
  have hEnd (k : Fin 2) (a : (Alg : SSet.{u}) _⦋0⦌)
      (hk : lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm (1 - k))) ≫ H.h = (V a.val).left) :
      stdSimplex.δ k ≫ α = SSet.yonedaEquiv.symm a.val := by
    apply (E _).injective
    apply Subtype.ext
    rw [overMappingSpaceHomEquiv_naturality]
    change (O ◁ stdSimplex.δ k) ≫ (E _ α).val = _
    have hPt : (E Δ[0] (SSet.yonedaEquiv.symm a.val)).val = fst O Δ[0] ≫ (V a.val).left := by
      have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk (𝟙 O)) (Over.mk q) (V a.val)
      rwa [Equiv.symm_apply_apply] at h
    rw [hα, hPt, ← hk, ← Category.assoc]
    apply congrArg (· ≫ H.h)
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
      have hd : (stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 - k)) := by
        fin_cases k
        · exact stdSimplex.δ_zero_eq_const
        · exact stdSimplex.δ_one_eq_const
      rw [hd, SSet.comp_const]
  have hα₀ : stdSimplex.δ 1 ≫ α = SSet.yonedaEquiv.symm a₀.val := hEnd 1 a₀ H.h₀
  have hα₁ : stdSimplex.δ 0 ≫ α = SSet.yonedaEquiv.symm a₁.val := hEnd 0 a₁ H.h₁
  have hV₀ : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a₀.val := by
    have h := congrArg SSet.yonedaEquiv hα₀
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
  have hV₁ : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = a₁.val := by
    have h := congrArg SSet.yonedaEquiv hα₁
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
  have hR : Subcomplex.range α ≤ Alg := range_le_fullSubcategory_of_vertices _ _ (fun z ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · exact hV₀.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 a₀.property
    · exact hV₁.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 a₁.property)
  let γ := Alg.lift α hR
  have hγ : γ ≫ Alg.ι = α := Subcomplex.lift_ι _ _
  have hγ₀ : stdSimplex.δ 1 ≫ γ = SSet.yonedaEquiv.symm a₀ := by
    apply (cancel_mono Alg.ι).1
    rw [Category.assoc, hγ, hα₀, SSet.yonedaEquiv_symm_comp]
    rfl
  have hγ₁ : stdSimplex.δ 0 ≫ γ = SSet.yonedaEquiv.symm a₁ := by
    apply (cancel_mono Alg.ι).1
    rw [Category.assoc, hγ, hα₁, SSet.yonedaEquiv_symm_comp]
    rfl
  let d : Edge a₀ a₁ := Edge.mk (SSet.yonedaEquiv γ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₁, Equiv.apply_symm_apply])
  obtain ⟨hi₀⟩ := ((SimplicialMap.isHInitial_iff_isInitial a₀).2 h₀).isInitial_homotopyCategory
  obtain ⟨hi₁⟩ := ((SimplicialMap.isHInitial_iff_isInitial a₁).2 h₁).isInitial_homotopyCategory
  have hIso : IsIso (HomotopyCategory.homMk d) :=
    ⟨hi₁.to _, hi₀.hom_ext _ _, hi₁.hom_ext _ _⟩
  let evAlg := (E (Alg : SSet.{u}) Alg.ι).val
  let ev : (Alg : SSet.{u}) ⟶ C := lift (SSet.const x) (𝟙 _) ≫ evAlg
  have hv : γ ≫ ev = SSet.yonedaEquiv.symm (homEdge H x).edge := by
    rw [homEdge_yoneda, ← hα, ← hγ, overMappingSpaceHomEquiv_naturality]
    change γ ≫ ev = lift (SSet.const x) (𝟙 Δ[1]) ≫ (O ◁ γ) ≫ evAlg
    rw [← Category.assoc]
    change γ ≫ lift (SSet.const x) (𝟙 _) ≫ evAlg = _
    rw [← Category.assoc γ, ← Category.assoc (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})))]
    apply congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ O ⊗ (Alg : SSet.{u}) ↦ f ≫ evAlg)
    apply CartesianMonoidalCategory.hom_ext
    · change _ = (lift (SSet.const x) (𝟙 Δ[1]) ≫ O ◁ γ) ≫ fst O (Alg : SSet.{u})
      rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
    · change _ = (lift (SSet.const x) (𝟙 Δ[1]) ≫ O ◁ γ) ≫ snd O (Alg : SSet.{u})
      rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd, ← Category.assoc]
      have hL : lift (SSet.const (X := (Δ[1] : SSet.{u})) (show O _⦋0⦌ from x)) (𝟙 Δ[1]) ≫
          snd O Δ[1] = 𝟙 Δ[1] := lift_snd _ _
      exact ((congrArg (· ≫ γ) hL).trans (Category.id_comp γ)).symm
  have hd : (d.map ev).edge = (homEdge H x).edge := SSet.yonedaEquiv.symm.injective (by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv γ) ≫ ev = _
    rw [Equiv.symm_apply_apply]
    exact hv)
  have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm (d.map ev).edge) :=
    (isEquivalenceEdge_edge_iff _).2 (by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      let : IsIso (HomotopyCategory.homMk d) := hIso
      exact ((mapHomotopyCategory ev).mapIso (asIso (HomotopyCategory.homMk d))).isIso_hom)
  exact (isEquivalenceEdge_edge_iff (homEdge H x)).1 (hd ▸ hE)

/-- The equivalence components of a natural transformation can be checked on
an essentially surjective family. -/
private theorem isIso_homEdge_of_essSurj
    {A B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (j : A ⟶ B) [Functor.EssSurj (mapHomotopyCategory j)]
    {F' F : B ⟶ C} (H : SSet.Homotopy F' F)
    (h : ∀ a, IsIso (homMk (homEdge H (j.app (op ⦋0⦌) a)))) (b : B _⦋0⦌) :
    IsIso (homMk (homEdge H b)) := by
  obtain ⟨v, ⟨e⟩⟩ := (inferInstance : (mapHomotopyCategory j).EssSurj).mem_essImage (HomotopyCategory.mk b)
  let a := HomotopyCategory.objEquiv v
  let e' : HomotopyCategory.mk (j.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk b := e
  obtain ⟨d, hd⟩ : ∃ d : Edge (j.app (op ⦋0⦌) a) b, homMk d = e'.hom :=
    exists_edge_of_homotopyCategory_hom e'.hom
  let : IsIso (homMk d) := hd.symm ▸ inferInstanceAs (IsIso e'.hom)
  let : IsIso (homMk (d.map F')) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, hd]
    exact ((mapHomotopyCategory F').mapIso e').isIso_hom
  let : IsIso (homMk (d.map F)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, hd]
    exact ((mapHomotopyCategory F).mapIso e').isIso_hom
  let : IsIso (homMk (homEdge H (j.app (op ⦋0⦌) a))) := h a
  have hSquare := homEdge_naturality H d
  have hInv : homMk (homEdge H b) =
      inv (homMk (d.map F')) ≫ homMk (homEdge H (j.app (op ⦋0⦌) a)) ≫ homMk (d.map F) := by
    rw [← hSquare, IsIso.inv_hom_id_assoc]
  rw [hInv]
  infer_instance

/-- The identity component of a comparison that is constant on a full subcategory. -/
private theorem isIso_homEdge_of_constantRestriction
    {B C : SSet.{u}} [C.Quasicategory] {F' F : B ⟶ C} (H : SSet.Homotopy F' F)
    {K : SSet.{u}} (i : K ⟶ B) (hi : (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = fst K Δ[1] ≫ i ≫ F')
    (a : K _⦋0⦌) :
    IsIso (homMk (homEdge H (i.app (op ⦋0⦌) a))) := by
  have he : SSet.yonedaEquiv.symm (homEdge H (i.app (op ⦋0⦌) a)).edge =
      SSet.const ((i ≫ F').app (op ⦋0⦌) a) := by
    rw [← homEdge_homotopyPrecomp i, homEdge_yoneda]
    change lift (SSet.const a) (𝟙 Δ[1]) ≫ (i ▷ Δ[1]) ≫ H.h = _
    rw [hi, ← Category.assoc, lift_fst, ← SSet.const_comp]
  have hId : SSet.yonedaEquiv.symm (Edge.id ((i ≫ F').app (op ⦋0⦌) a)).edge =
      SSet.const ((i ≫ F').app (op ⦋0⦌) a) := by
    refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  apply (isEquivalenceEdge_edge_iff _).1
  rw [he, ← hId]
  exact (isEquivalenceEdge_edge_iff _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)

private theorem relativeLeftKan_of_componentEquivalence
    {B C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    (P : ObjectProperty B.HomotopyCategory) {F' F : B ⟶ C} (H : SSet.Homotopy F' F)
    (hIso : ∀ x, IsIso (homMk (homEdge H x)))
    (hKan : ∀ x, IsRelativeLeftKanExtensionAt P q F' x) :
    ∀ x, IsRelativeLeftKanExtensionAt P q F x := by
  let : IsIso (homMk ((functorSimplicialSetEdgeEquiv F' F).symm H)) :=
    SliceClassification.isIso_homMk_of_homEdge H hIso
  let e := asIso (homMk ((functorSimplicialSetEdgeEquiv F' F).symm H))
  exact (isPointwiseRelativeLeftKanExtension_iff_forall rfl rfl).1
    ((isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso P q e).1
      ((isPointwiseRelativeLeftKanExtension_iff_forall rfl rfl).2 hKan))

set_option maxHeartbeats 900000 in
private theorem relativeLeftKan_iff_moduleFiber
    {E E₀ O C : SSet.{u}} [E.Quasicategory] [E₀.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] (hq : categoricalFibrations q)
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (hC : IsInfinityOperad (q ≫ r)) (hop : IsOperadFibration (q ≫ r) r q)
    (G : E ⟶ O) (i₀ : E₀ ⟶ E) (j₀ : O ⟶ E₀) (hj₀ : (j₀ ≫ i₀) ≫ G = 𝟙 O)
    (hj : (mapHomotopyCategory j₀).EssSurj)
    (P : ObjectProperty E.HomotopyCategory) (hP : P = initialProperty E)
    (v : E _⦋0⦌) (hv : IsInitial E v)
    (hExt : ∀ F₀ : (fullSubcategory E P : SSet.{u}) ⟶ C,
      F₀ ≫ q = (selectedIn P) ≫ G →
      ∃ F' : E ⟶ C, selectedIn P ≫ F' = F₀ ∧ F' ≫ q = G ∧
        ∀ y, IsRelativeLeftKanExtensionAt P q F' y)
    (hUnary : ∀ y : E _⦋0⦌, (G ≫ r).app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (∃ z : E₀ _⦋0⦌, i₀.app (op ⦋0⦌) z = y) ∨
      ∃ d : Edge v y, IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ G))
    (hProjs : ∀ (y : E _⦋0⦌) (N : FinitePointed.{u}) (j : ULift.{u} (Fin N.arity)),
      (G ≫ r).app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
      ∃ (z : E _⦋0⦌) (d : Edge y z), EdgeOver (G ≫ r) d (ρ N j) ∧
        IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ G)) :
    let W := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory W (fun a ↦ IsOperadMap r (q ≫ r) (V (HomotopyCategory.objEquiv a)).left)
    (∀ a : (Alg : SSet.{u}) _⦋0⦌,
      (∀ y, IsRelativeLeftKanExtensionAt
        (fun x : O.HomotopyCategory ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
          ComposableArrows.mk₀ (FinitePointed.obj 0)) q (V a.val).left y) →
      IsInitial (Alg : SSet.{u}) a) →
    ∀ (F : E ⟶ C) (_ : F ≫ q = G),
    ((∀ d : (Δ[1] : SSet.{u}) ⟶ E, IsInertEdge r (d ≫ G) → IsInertEdge (q ≫ r) (d ≫ F)) ∧
       ∃ a : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) a ∧ (V a.val).left = (j₀ ≫ i₀) ≫ F) ↔
      ∀ y, IsRelativeLeftKanExtensionAt P q F y := by
  intro W V Alg hInit F hF
  have fromKan (F' : E ⟶ C) (hF' : F' ≫ q = G)
      (hKan : ∀ y, IsRelativeLeftKanExtensionAt P q F' y) :
      (∀ d : (Δ[1] : SSet.{u}) ⟶ E, IsInertEdge r (d ≫ G) → IsInertEdge (q ≫ r) (d ≫ F')) ∧
      ∃ a : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) a ∧ (V a.val).left = (j₀ ≫ i₀) ≫ F' := by
    have hKan' : ∀ y, IsRelativeLeftKanExtensionAt (initialProperty E) q F' y := hP ▸ hKan
    have hAll := sendsEdgesToCocartesian_of_initialLeftKan hv F' hKan'
    refine ⟨fun d hd ↦ (hop.isInertEdge_iff _).2 ⟨hAll d, by rwa [Category.assoc, hF']⟩, ?_⟩
    apply initialAlgebra_of_cocartesian hr hPt hop hInit ((j₀ ≫ i₀) ≫ F')
    · rw [Category.assoc, hF', hj₀]
    · intro d
      rw [← Category.assoc]
      exact hAll _
  refine ⟨?_, fromKan F hF⟩
  rintro ⟨hFi, a, ha, hAa⟩
  obtain ⟨F', hRestr, hF', hKan⟩ := hExt (selectedIn P ≫ F) (by rw [Category.assoc, hF])
  obtain ⟨hF'i, a', ha', hAa'⟩ := fromKan F' hF' hKan
  obtain ⟨H', hH', hEnd₀, hEnd₁, hConst⟩ := exists_relativeKanComparison P hq hF' hF hKan hRestr
  have hSwap (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 E) (SSet.const v) ≫ (β_ E (Δ[1] : SSet.{u})).hom =
        lift (SSet.const v) (𝟙 E) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
  let H : SSet.Homotopy F' F :=
    { h := (β_ E (Δ[1] : SSet.{u})).hom ≫ H'
      h₀ := by
        change lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ ≫ H' = _
        rw [← Category.assoc, hSwap, hEnd₀]
        rfl
      h₁ := by
        change lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ ≫ H' = _
        rw [← Category.assoc, hSwap, hEnd₁]
        rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := E)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hH : H.h ≫ q = fst E Δ[1] ≫ G := by
    change ((β_ E (Δ[1] : SSet.{u})).hom ≫ H') ≫ q = _
    rw [Category.assoc, hH', ← Category.assoc, braiding_hom_snd]
  have hConst' : (selectedIn P ▷ (Δ[1] : SSet.{u})) ≫ H.h =
      fst _ Δ[1] ≫ selectedIn P ≫ F' := by
    change (selectedIn P ▷ (Δ[1] : SSet.{u})) ≫ (β_ E Δ[1]).hom ≫ H' = _
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, hConst, ← Category.assoc,
      braiding_hom_snd]
  have hvP : P (HomotopyCategory.mk v) := by
    rw [hP]
    exact hv
  let v' : (fullSubcategory E P : SSet.{u}) _⦋0⦌ :=
    ⟨v, (mem_fullSubcategory_obj_zero _ _).2 hvP⟩
  have hvIso : IsIso (homMk (homEdge H v)) := isIso_homEdge_of_constantRestriction H (selectedIn P) hConst' v'
  have hNullOn (x : O _⦋0⦌) :
      IsIso (homMk (homEdge H ((j₀ ≫ i₀).app (op ⦋0⦌) x))) := by
    have hasIso {A₀ A₁ : O ⟶ C}
        (u₀ : (V a'.val).left = A₀) (u₁ : (V a.val).left = A₁)
        (J : SSet.Homotopy A₀ A₁) (hJ : J.h ≫ q = fst O Δ[1]) :
        IsIso (homMk (homEdge J x)) := by
      subst A₀ A₁
      exact isIso_homEdge_of_initialAlgebra a' a ha' ha J hJ x
    rw [← homEdge_homotopyPrecomp (j₀ ≫ i₀) H x]
    apply hasIso hAa' hAa
    change ((j₀ ≫ i₀) ▷ (Δ[1] : SSet.{u})) ≫ H.h ≫ q = _
    rw [hH, ← Category.assoc, whiskerRight_fst, Category.assoc, hj₀, Category.comp_id]
  have hNull (z : E₀ _⦋0⦌) : IsIso (homMk (homEdge H (i₀.app (op ⦋0⦌) z))) := by
    let : (mapHomotopyCategory j₀).EssSurj := hj
    rw [← homEdge_homotopyPrecomp i₀]
    apply isIso_homEdge_of_essSurj j₀
    intro x
    rw [homEdge_homotopyPrecomp]
    exact hNullOn x
  have hUnaryIso (y : E _⦋0⦌) (hy : (G ≫ r).app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      IsIso (homMk (homEdge H y)) := by
    rcases hUnary y hy with ⟨z, rfl⟩ | ⟨d, hd⟩
    · exact hNull z
    · exact isIso_homEdge_target_of_cocartesian H G hH d hvIso
        ((hop.isInertEdge_iff _).1 (hF'i _ hd)).1 ((hop.isInertEdge_iff _).1 (hFi _ hd)).1
  have hIso (y : E _⦋0⦌) : IsIso (homMk (homEdge H y)) := by
    obtain ⟨N, hN⟩ := nerveEquiv.symm.surjective ((G ≫ r).app (op ⦋0⦌) y)
    choose z d hed hi using fun j ↦ hProjs y N j hN.symm
    apply isIso_homEdge_of_unaryProjections hC H (G ≫ r) (by rw [← Category.assoc, hF])
      (by rw [← Category.assoc, hF']) (by rw [← Category.assoc, hH, Category.assoc]) hN.symm z d hed
    · exact fun j ↦ (hF'i _ (hi j)).2
    · exact fun j ↦ (hFi _ (hi j)).2
    · exact fun j ↦ hUnaryIso _ (hed j).target
  exact relativeLeftKan_of_componentEquivalence P H hIso hKan

private theorem nullOrInert_unarySourceFiber
    {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration (e₀ r)]
    (hClass : ∀ {a b : O _⦋0⦌} (e : Edge a b), IsSemiInertEdge r e →
      r.app (op ⦋0⦌) b = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsNullEdge r (SSet.yonedaEquiv.symm e.edge) ∨ IsInertEdge r (SSet.yonedaEquiv.symm e.edge))
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd Δ[1] O)) (x : O _⦋0⦌) :
    let s := SSet.const (X := (Δ[0] : SSet.{u})) x
    let E := pullback s (e₀ r)
    let G := pullback.snd s (e₀ r) ≫ e₁ r
    let E₀ := pullback s ((nullArrows r).ι ≫ e₀ r)
    let i₀ := sourceChange (nullArrows r).ι (e₀ r) s
    ∀ v : E _⦋0⦌, IsInitial E v → SSet.yonedaEquiv.symm v ≫ pullback.snd s (e₀ r) = s ≫ δ →
      ∀ y : E _⦋0⦌, (G ≫ r).app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        (∃ z : E₀ _⦋0⦌, i₀.app (op ⦋0⦌) z = y) ∨
        ∃ d : Edge v y, IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ G) := by
  intro s E G E₀ i₀ v hv hvδ y hy
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
  let : InnerFibration (pullback.fst s (e₀ r)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_innerFibrations _)⟩
  let : E.Quasicategory := quasicategory_of_innerFibration (pullback.fst s (e₀ r))
  let u := (pullback.snd s (e₀ r)).app (op ⦋0⦌) y
  let w := (KO r).ι.app (op ⦋0⦌) u
  let e := evaluatedEdge w
  have he := evaluatedEdge_yoneda w
  have hu := (mem_fullSubcategory_obj_zero _ _).1 u.property
  change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm w) at hu
  have hSemi : IsSemiInertEdge r e := (semiInertEdgeMap_iff_isSemiInertEdge e).1 (he.symm ▸ hu)
  have hY : r.app (op ⦋0⦌) ((LeanFormalizations.Quasicategories.arrowEndpoint O 1).app (op ⦋0⦌) w) =
      ComposableArrows.mk₀ (FinitePointed.obj 1) := hy
  rcases hClass e hSemi hY with hNull | hInert
  · left
    let Q : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun v' ↦
      IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v').val)
    let P := pullbackProperty Q (pullback.snd s (e₀ r))
    have hY : P (HomotopyCategory.mk y) := by
      change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm w)
      rwa [← he]
    let y' : (fullSubcategory E P : SSet.{u}) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hY⟩
    let I := selectedPullbackIso (p := e₀ r) Q s
    have hI := selectedPullbackIso_inclusion (p := e₀ r) Q s
    exact ⟨I.hom.app (op ⦋0⦌) y', ConcreteCategory.congr_hom (congr_app hI _) y'⟩
  · right
    obtain ⟨hv'⟩ := ((SimplicialMap.isHInitial_iff_isInitial v).2 hv).isInitial_homotopyCategory
    obtain ⟨d, -⟩ : ∃ d : Edge v y, homMk d = hv'.to (HomotopyCategory.mk y) :=
      exists_edge_of_homotopyCategory_hom (hv'.to (HomotopyCategory.mk y))
    let a := SSet.yonedaEquiv.symm d.edge ≫ pullback.snd s (e₀ r)
    have ha : a ≫ e₀ r = SSet.const x := by
      rw [Category.assoc, ← pullback.condition]
      exact SSet.comp_const _ _
    have ha₁ : stdSimplex.δ 1 ≫ a = SSet.const x ≫ δ := by
      rw [← Category.assoc, d.δ_one_yonedaEquiv_symm]
      exact hvδ
    have ha₀ : (a ≫ (KO r).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
      have hh : (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm d.edge) ≫
          (pullback.snd s (e₀ r) ≫ (KO r).ι) = SSet.const y ≫
            (pullback.snd s (e₀ r) ≫ (KO r).ι) :=
        congrArg (· ≫ (pullback.snd s (e₀ r) ≫ (KO r).ι))
          (d.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      rw [Category.assoc, ← Category.assoc _ (pullback.snd s (e₀ r)), stdSimplex.δ_zero_eq_const,
        SSet.const_comp, SSet.const_comp] at hh
      have hv := congrArg SSet.yonedaEquiv hh
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
    have hi := (semiInertEdgeMap_e₁_of_diagonalSource δ hδ a ha ha₁).2
    rw [ha₀, ← he] at hi
    refine ⟨d, ?_⟩
    change IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ pullback.snd s (e₀ r) ≫ e₁ r)
    rw [← Category.assoc]
    exact hi hInert

private noncomputable abbrev nullFiberTargetSection {K O : SSet.{u}} {a : K ⟶ O}
    (t : O ⊗ O ⟶ K) (hta : t ≫ a = fst O O) (s : (Δ[0] : SSet.{u}) ⟶ O) :
    O ⟶ pullback s a :=
  pullback.lift (stdSimplex.isTerminalObj₀.from O)
    (lift (stdSimplex.isTerminalObj₀.from O ≫ s) (𝟙 O) ≫ t) (by
      rw [Category.assoc, hta, lift_fst])

private theorem nullFiberTargetSection_target {K O : SSet.{u}} {a b : K ⟶ O}
    (t : O ⊗ O ⟶ K) (hta : t ≫ a = fst O O) (htb : t ≫ b = snd O O)
    (s : (Δ[0] : SSet.{u}) ⟶ O) :
    nullFiberTargetSection t hta s ≫ pullback.snd s a ≫ b = 𝟙 O := by
  rw [← Category.assoc, pullback.lift_snd, Category.assoc, htb, lift_snd]

private theorem categoricalEquivalences_nullFiberTargetSection {K O : SSet.{u}} {a b : K ⟶ O}
    (t : O ⊗ O ⟶ K) (hta : t ≫ a = fst O O) (htb : t ≫ b = snd O O)
    (hp : trivialKanFibrations (lift a b)) (s : (Δ[0] : SSet.{u}) ⟶ O) :
    categoricalEquivalences (nullFiberTargetSection t hta s) := by
  have h := trivialKanFibrations_fiberTarget hp s
  apply categoricalEquivalences.of_postcomp _ (pullback.snd s a ≫ b)
    (categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ h))
  rw [nullFiberTargetSection_target t hta htb s]
  exact categoricalEquivalences.id_mem _

private theorem evaluate_nullRestriction
    {K₀ K O C M A U T : SSet.{u}} {p : K ⟶ O} (n : K₀ ⟶ K)
    {πM : M ⟶ O} {πA : A ⟶ O} {evM : pullback πM p ⟶ C}
    {evA : pullback πA (n ≫ p) ⟶ C}
    {i : U ⟶ M} {θ : U ⟶ A} (hθ : θ ≫ πA = i ≫ πM)
    (hEv : evaluate (n ≫ p) evA θ hθ =
      sourceChange n p (i ≫ πM) ≫ evaluate p evM i rfl)
    (v : T ⟶ U) {s : T ⟶ O} (hvi : (v ≫ i) ≫ πM = s)
    (hvθ : (v ≫ θ) ≫ πA = s) :
    evaluate (n ≫ p) evA (v ≫ θ) hvθ =
      sourceChange n p s ≫ evaluate p evM (v ≫ i) hvi := by
  have hv : v ≫ (i ≫ πM) = s := (Category.assoc _ _ _).symm.trans hvi
  rw [evaluate_comp_parameter (n ≫ p) evA θ hθ v hv, hEv, ← Category.assoc,
    ← sourceChange_natural n p v hv, Category.assoc, ← evaluate_comp_parameter p evM i rfl v hv]

private theorem sourceChange_evaluation_eq_pullbackMap
    {K₀ K O C M U : SSet.{u}} {p : K ⟶ O} (n : K₀ ⟶ K)
    {πM : M ⟶ O} (evM : pullback πM p ⟶ C) (i : U ⟶ M) :
    sourceChange n p (i ≫ πM) ≫ evaluate p evM i rfl =
      pullback.map (i ≫ πM) (n ≫ p) πM p i n (𝟙 O)
        (Category.comp_id _) (by rw [Category.comp_id]) ≫ evM := by
  rw [← Category.assoc]
  apply congrArg (· ≫ evM)
  apply pullback.hom_ext
  · rw [Category.assoc, shapeChange_fst, ← Category.assoc, sourceChange_fst, pullback.lift_fst]
  · rw [Category.assoc, shapeChange_snd, sourceChange_snd, pullback.lift_snd]

set_option maxHeartbeats 900000 in
private theorem moduleVertex_initialNullSection_iff
    {O C K K₀ M N : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {p b : K ⟶ O} (n : K₀ ⟶ K)
    {πM : M ⟶ O} {πN : N ⟶ O}
    (evM : pullback πM p ⟶ C) (evN : pullback πN (n ≫ p) ⟶ C)
    (t : O ⊗ O ⟶ K₀) (hta : t ≫ (n ≫ p) = fst O O) :
    let W := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory W (fun a ↦ IsOperadMap r (q ≫ r) (V (HomotopyCategory.objEquiv a)).left)
    let P : ObjectProperty M.HomotopyCategory := fun v ↦
      FiberPreservesInert r q K p b M πM evM (HomotopyCategory.objEquiv v)
    let D := fullSubcategory M P
    ∀ (Q : N.Subcomplex) (θ : (D : SSet.{u}) ⟶ (Q : SSet.{u}))
      (hθ : (θ ≫ Q.ι) ≫ πN = D.ι ≫ πM),
      evaluate (n ≫ p) evN (θ ≫ Q.ι) hθ =
        sourceChange n p (D.ι ≫ πM) ≫ evaluate p evM D.ι rfl →
      ∀ (g : (Q : SSet.{u}) ⟶ (Alg : SSet.{u})),
      (∀ (u : (Q : SSet.{u}) _⦋0⦌) (s : (Δ[0] : SSet.{u}) ⟶ O)
        (hs : (SSet.yonedaEquiv.symm u ≫ Q.ι) ≫ πN = s),
          (V (g.app (op ⦋0⦌) u).val).left =
            nullFiberTargetSection t hta s ≫ evaluate (n ≫ p) evN (SSet.yonedaEquiv.symm u ≫ Q.ι) hs) →
      ∀ v : M _⦋0⦌,
        let a := SSet.yonedaEquiv.symm v
        let s := a ≫ πM
        let F := evaluate p evM a rfl
        let G := pullback.snd s p ≫ b
        ((∀ e : (Δ[1] : SSet.{u}) ⟶ pullback s p,
          IsInertEdge r (e ≫ G) → IsInertEdge (q ≫ r) (e ≫ F)) ∧
          ∃ u : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) u ∧
            (V u.val).left = (nullFiberTargetSection t hta s ≫ sourceChange n p s) ≫ F) ↔
          ∃ w : (D : SSet.{u}) _⦋0⦌, w.val = v ∧
            IsInitial (Alg : SSet.{u}) (g.app (op ⦋0⦌) (θ.app (op ⦋0⦌) w)) := by
  intro W V Alg P D Q θ hθ hEv g hg v a s F G
  have hEdges : FiberPreservesInert r q K p b M πM evM v ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback s p,
        IsInertEdge r (e ≫ G) → IsInertEdge (q ≫ r) (e ≫ F) := by
    change (∀ e : (Δ[1] : SSet.{u}) ⟶ pullback s p,
      IsInertEdge r (e ≫ pullback.snd s p ≫ p) →
      IsInertEdge r (e ≫ G) → IsInertEdge (q ≫ r) (e ≫ F)) ↔ _
    refine ⟨fun h e he ↦ h e ?_ he, fun h e _ he ↦ h e he⟩
    have hs : s = SSet.const (SSet.yonedaEquiv s) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have he₀ : e ≫ pullback.fst s p ≫ s = SSet.const (SSet.yonedaEquiv s) :=
      (congrArg (fun τ ↦ e ≫ pullback.fst s p ≫ τ) hs).trans (by rw [SSet.comp_const, SSet.comp_const])
    rw [← pullback.condition, he₀]
    exact isInertEdge_const r _
  have hEval (w : (D : SSet.{u}) _⦋0⦌) (hw : w.val = v) :
      (V (g.app (op ⦋0⦌) (θ.app (op ⦋0⦌) w)).val).left =
        (nullFiberTargetSection t hta s ≫ sourceChange n p s) ≫ F := by
    let w₀ := SSet.yonedaEquiv.symm w
    let u := θ.app (op ⦋0⦌) w
    have hw₀ : w₀ ≫ D.ι = a := by
      change SSet.yonedaEquiv.symm w ≫ D.ι = SSet.yonedaEquiv.symm v
      rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm hw
    have hu₀ : SSet.yonedaEquiv.symm u ≫ Q.ι = w₀ ≫ (θ ≫ Q.ι) := by
      rw [← Category.assoc]
      exact congrArg (· ≫ Q.ι) (SSet.yonedaEquiv_symm_comp w θ).symm
    have hwπ : (w₀ ≫ D.ι) ≫ πM = s := congrArg (· ≫ πM) hw₀
    have huπ : (w₀ ≫ (θ ≫ Q.ι)) ≫ πN = s := by
      rw [Category.assoc, hθ, ← Category.assoc, hwπ]
    have hqπ : (SSet.yonedaEquiv.symm u ≫ Q.ι) ≫ πN = s :=
      (congrArg (· ≫ πN) hu₀).trans huπ
    rw [hg u s hqπ]
    have hFamily := evaluate_nullRestriction n hθ hEv w₀ hwπ huπ
    rw [evaluate_congr (n ≫ p) evN hqπ huπ hu₀, hFamily,
      evaluate_congr p evM hwπ (rfl : a ≫ πM = s) hw₀, ← Category.assoc]
  constructor
  · rintro ⟨hi, u, hu, hU⟩
    let w : (D : SSet.{u}) _⦋0⦌ := ⟨v, (mem_fullSubcategory_obj_zero _ _).2 (hEdges.2 hi)⟩
    refine ⟨w, rfl, ?_⟩
    have hEq : g.app (op ⦋0⦌) (θ.app (op ⦋0⦌) w) = u := by
      apply Subtype.ext
      apply V.injective
      apply Over.OverMorphism.ext
      exact (hEval w rfl).trans hU.symm
    rw [hEq]
    exact hu
  · rintro ⟨w, hw, hW⟩
    have hpw : FiberPreservesInert r q K p b M πM evM w.val := (mem_fullSubcategory_obj_zero _ _).1 w.property
    exact ⟨hEdges.1 ((congrArg (FiberPreservesInert r q K p b M πM evM) hw) ▸ hpw),
      g.app (op ⦋0⦌) (θ.app (op ⦋0⦌) w), hW, hEval w hw⟩

set_option maxHeartbeats 900000 in
private theorem moduleFiber_relativeLeftKan_iff
    {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration (e₀ r)]
    {q : C ⟶ O} [InnerFibration q] (hq : categoricalFibrations q)
    (hr : IsInfinityOperad r) (hPt : IsPointed O)
    (hC : IsInfinityOperad (q ≫ r)) (hop : IsOperadFibration (q ≫ r) r q)
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd Δ[1] O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O)
    (hlift : ∀ (z : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) z) y),
      IsSemiInertEdge r e → ∃ (z' : C _⦋0⦌) (d : Edge z z'), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    (t : O ⊗ O ⟶ (nullArrows r : SSet.{u}))
    (hta : t ≫ (nullArrows r).ι ≫ e₀ r = fst O O)
    (htb : t ≫ (nullArrows r).ι ≫ e₁ r = snd O O) :
    let W := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory W (fun a ↦ IsOperadMap r (q ≫ r) (V (HomotopyCategory.objEquiv a)).left)
    (∀ a : (Alg : SSet.{u}) _⦋0⦌,
      (∀ y, IsRelativeLeftKanExtensionAt
        (fun x : O.HomotopyCategory ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
          ComposableArrows.mk₀ (FinitePointed.obj 0)) q (V a.val).left y) →
      IsInitial (Alg : SSet.{u}) a) →
    ∀ (s : (Δ[0] : SSet.{u}) ⟶ O),
      let E := pullback s (e₀ r)
      let G := pullback.snd s (e₀ r) ≫ e₁ r
      let θ₀ := sourceChange (nullArrows r).ι (e₀ r) s
      let j := nullFiberTargetSection t hta s
      let P : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun w ↦
        IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
      let Pₛ := pullbackProperty P (pullback.snd s (e₀ r))
      ∀ (F : E ⟶ C) (_ : F ≫ q = G),
        ((∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsInertEdge r (e ≫ G) → IsInertEdge (q ≫ r) (e ≫ F)) ∧
          ∃ a : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) a ∧ (V a.val).left = (j ≫ θ₀) ≫ F) ↔
        ∀ y, IsRelativeLeftKanExtensionAt Pₛ q F y := by
  intro W V Alg hInit
  let p := e₀ r
  let b := e₁ r
  let n := (nullArrows r).ι
  let P : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun w ↦
    IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
  let S (s : (Δ[0] : SSet.{u}) ⟶ O) : Prop :=
    let E := pullback s p
    let G := pullback.snd s p ≫ b
    let θ₀ := sourceChange n p s
    let j := nullFiberTargetSection t hta s
    let Pₛ := pullbackProperty P (pullback.snd s p)
    ∀ (F : E ⟶ C) (_ : F ≫ q = G),
       ((∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsInertEdge r (e ≫ G) → IsInertEdge (q ≫ r) (e ≫ F)) ∧
         ∃ a : (Alg : SSet.{u}) _⦋0⦌, IsInitial (Alg : SSet.{u}) a ∧ (V a.val).left = (j ≫ θ₀) ≫ F) ↔
       ∀ y, IsRelativeLeftKanExtensionAt Pₛ q F y
  change ∀ s, S s
  have hS (x : O _⦋0⦌) : S (SSet.const x) := by
    let s := SSet.const (X := (Δ[0] : SSet.{u})) x
    let E := pullback s p
    let G := pullback.snd s p ≫ b
    let E₀ := pullback s (n ≫ p)
    let i₀ := sourceChange n p s
    let j := nullFiberTargetSection t hta s
    let Pₛ := pullbackProperty P (pullback.snd s p)
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
    let : InnerFibration (pullback.fst s p) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_innerFibrations _)⟩
    let : E.Quasicategory := quasicategory_of_innerFibration (pullback.fst s p)
    have hN : categoricalFibrations (n ≫ p) := (isCartesianFibration_nullArrows_source hr).categoricalFibrations
    let : InnerFibration (n ≫ p) := ((quasicategoryIsofibrations_iff (n ≫ p)).1
      (categoricalFibrations_le_quasicategoryIsofibrations _ hN)).1
    let : InnerFibration (pullback.fst s (n ≫ p)) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_innerFibrations _)⟩
    let : E₀.Quasicategory := quasicategory_of_innerFibration (pullback.fst s (n ≫ p))
    have hj₀ : (j ≫ i₀) ≫ G = 𝟙 O := by
      change (j ≫ i₀) ≫ pullback.snd s p ≫ b = _
      rw [Category.assoc, ← Category.assoc i₀, sourceChange_snd, Category.assoc]
      exact nullFiberTargetSection_target t hta htb s
    have hj : categoricalEquivalences j := categoricalEquivalences_nullFiberTargetSection
      t hta htb (trivialKanFibrations_nullArrowEvaluation hr hPt) s
    let : (mapHomotopyCategory j).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hj
    have hj' : (mapHomotopyCategory j).EssSurj := inferInstance
    obtain ⟨v, hv, hvδ, hvI⟩ := exists_initial_semiInertSourceFiber δ hδ hδ₀ x
    have hP : Pₛ = initialProperty E := by
      funext y
      exact propext (hvI (HomotopyCategory.objEquiv y)).symm
    have hExt (F₀ : (fullSubcategory E Pₛ : SSet.{u}) ⟶ C)
        (hF₀ : F₀ ≫ q = selectedIn Pₛ ≫ G) :
        ∃ F' : E ⟶ C, selectedIn Pₛ ≫ F' = F₀ ∧ F' ≫ q = G ∧
          ∀ y, IsRelativeLeftKanExtensionAt Pₛ q F' y := by
      let I := selectedPullbackIso (p := p) P s
      let i := sourceChange (selectedIn P) p s
      have hI : I.hom ≫ i = selectedIn Pₛ := selectedPullbackIso_inclusion (p := p) P s
      have hF₀' : (I.inv ≫ F₀) ≫ q = i ≫ G := by
        rw [Category.assoc, hF₀, ← hI, Category.assoc I.hom, Iso.inv_hom_id_assoc]
      obtain ⟨F', hpre, hbase, hKan⟩ :=
        exists_leftKanExtension_equivalenceArrowFiber hq δ hδ hδ₀ x hlift (I.inv ≫ F₀) hF₀'
      refine ⟨F', ?_, hbase, hKan⟩
      have hpre' : i ≫ F' = I.inv ≫ F₀ := hpre
      rw [← hI, Category.assoc, hpre', Iso.hom_inv_id_assoc]
    exact relativeLeftKan_iff_moduleFiber hq hr hPt hC hop G i₀ j hj₀ hj' Pₛ hP v hv
      hExt (nullOrInert_unarySourceFiber (fun e he hy ↦ isNullEdge_or_isInertEdge_of_semiInertUnary e he hy)
        δ hδ x v hv hvδ) (exists_inertTargetProjection_sourceFiber hr x) hInit
  intro s
  have hs : SSet.const (X := (Δ[0] : SSet.{u})) (SSet.yonedaEquiv s) = s := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact hs ▸ hS (SSet.yonedaEquiv s)

set_option maxHeartbeats 650000 in
/-- For a diagonal square, the factorization can be chosen over a triangle whose
source is the given edge pulled back along the first degeneracy. -/
private theorem exists_factor_diagonal_inertEdgeKO
    {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd Δ[1] O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (hδ₁ : δ ≫ e₁ r = 𝟙 O)
    (f : (Δ[1] : SSet.{u}) ⟶ O) (hf : IsInertEdge r f) :
    ∃ (τ : (Δ[2] : SSet.{u}) ⟶ (KO r : SSet.{u})) (b : (Δ[2] : SSet.{u}) ⟶ Δ[1]),
      τ ≫ e₀ r = b ≫ f ∧
      stdSimplex.δ 2 ≫ b = SSet.const v0 ∧
      stdSimplex.δ 0 ≫ b = 𝟙 Δ[1] ∧
      stdSimplex.δ 1 ≫ b = 𝟙 Δ[1] ∧
      stdSimplex.δ 1 ≫ τ = f ≫ δ ∧
      stdSimplex.δ 2 ≫ τ ≫ e₁ r = f ∧
      stdSimplex.δ 0 ≫ τ ≫ e₁ r = SSet.const (edgeTarget f) := by
  let u := f ≫ δ
  have he₀ : u ≫ e₀ r = f := by rw [Category.assoc, hδ₀, Category.comp_id]
  have he₁ : u ≫ e₁ r = f := by rw [Category.assoc, hδ₁, Category.comp_id]
  obtain ⟨σ, hσ, hσ₂, hσT, -, -⟩ := exists_factor_inertEdgeKO u
    ⟨he₀.symm ▸ hf, he₁.symm ▸ hf⟩
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f)
  have hx : stdSimplex.δ 1 ≫ f = SSet.const x :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have ha₀ : (stdSimplex.δ 2 ≫ σ) ≫ e₀ r = SSet.const x := by
    rw [Category.assoc, hσ₂, he₀]
  have haL : stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ = SSet.const x ≫ δ := by
    have h : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
      (stdSimplex.δ_comp_δ (i := 1) (j := 1) (by decide)).symm
    rw [← Category.assoc, ← h, Category.assoc, hσ, ← Category.assoc, hx]
  have hSemi : SemiInertEdgeMap r f := by
    have h := (semiInertEdgeMap_e₁_of_diagonalSource δ hδ (stdSimplex.δ 2 ≫ σ) ha₀ haL).1
    rwa [Category.assoc, hσT, he₁] at h
  let H := factorSquareMap.{u} ≫ snd Δ[1] Δ[1] ≫ f
  let k := curry H
  have atVertex (j : Fin 3) :
      (functionSpaceVertexEquiv Δ[1] O).symm (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
  have hSlice₀ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
      factorSquareMap = lift (𝟙 Δ[1]) (SSet.const v0) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext
      intro i
      change factorCoord (stdSimplex.asOrderHom v i) 0 = 0
      generalize stdSimplex.asOrderHom v i = n
      fin_cases n <;> decide
  have hSlice₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫
      factorSquareMap = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext
      intro i
      change factorCoord (stdSimplex.asOrderHom v i) 1 = stdSimplex.asOrderHom v i
      generalize stdSimplex.asOrderHom v i = n
      fin_cases n <;> decide
  have hSlice₂ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫
      factorSquareMap = lift (𝟙 Δ[1]) (SSet.const v1) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext
      intro i
      change factorCoord (stdSimplex.asOrderHom v i) 2 = 1
      generalize stdSimplex.asOrderHom v i = n
      fin_cases n <;> decide
  have hConst (y : O _⦋0⦌) : SemiInertEdgeMap r (SSet.const (X := (Δ[1] : SSet.{u})) y) := by
    have hi := isInertEdge_const r y
    refine ⟨?_, fun σ hσ h₀ _ ↦ isInertEdge_of_simplex σ (hσ.symm ▸ hi) h₀⟩
    obtain ⟨M, N, f', hf', hin⟩ := hi.1
    exact ⟨M, N, f', hf', fun i a b ha hb ↦ (hin i).unique ha hb⟩
  have hk : Subcomplex.range k ≤ KO r := range_le_fullSubcategory_of_vertices _ _ (fun z ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (k.app (op ⦋0⦌) _))
    rw [atVertex]
    fin_cases i
    · change SemiInertEdgeMap r (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
        factorSquareMap ≫ snd Δ[1] Δ[1] ≫ f)
      rw [← Category.assoc, hSlice₀, lift_snd_assoc, SSet.const_comp]
      exact hConst _
    · change SemiInertEdgeMap r (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫
        factorSquareMap ≫ snd Δ[1] Δ[1] ≫ f)
      rw [← Category.assoc, hSlice₁, lift_snd_assoc, Category.id_comp]
      exact hSemi
    · change SemiInertEdgeMap r (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫
        factorSquareMap ≫ snd Δ[1] Δ[1] ≫ f)
      rw [← Category.assoc, hSlice₂, lift_snd_assoc, SSet.const_comp]
      exact hConst _)
  let τ := Subcomplex.lift k hk
  let b := lift (SSet.const v0) (𝟙 (Δ[2] : SSet.{u})) ≫ factorSquareMap ≫ snd Δ[1] Δ[1]
  have hτ : τ ≫ (KO r).ι = k := Subcomplex.lift_ι _ _
  have hb (j : Fin 3) :
      stdSimplex.δ j ≫ b =
        lift (SSet.const v0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ j) ≫
          factorSquareMap ≫ snd Δ[1] Δ[1] := by
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have hb₂ : stdSimplex.δ 2 ≫ b = SSet.const v0 := by
    rw [hb, ← Category.assoc, factorSquareMap_δ2_v0, lift_snd]
  have hb₀ : stdSimplex.δ 0 ≫ b = 𝟙 Δ[1] := by
    rw [hb, ← Category.assoc, factorSquareMap_δ0_v0, lift_snd]
  have hb₁ : stdSimplex.δ 1 ≫ b = 𝟙 Δ[1] := by
    rw [hb]
    have h : lift (SSet.const v0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ (1 : Fin 3)) =
        lift (SSet.const v0) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ (1 : Fin 3)) := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [h, Category.assoc, ← Category.assoc (Δ[1] ◁ stdSimplex.δ (1 : Fin 3)),
      factorSquareMap_δ1, Category.id_comp, lift_snd]
  refine ⟨τ, b, ?_, hb₂, hb₀, hb₁, ?_, ?_, ?_⟩
  · change (τ ≫ (KO r).ι) ≫ evalAtVertex v0 O = b ≫ f
    rw [hτ, comp_evalAtVertex, uncurry_curry]
    simp only [b, H, Category.assoc]
  · apply (cancel_mono (KO r).ι).1
    rw [Category.assoc, hτ, Category.assoc, hδ, ← curry_natural_left, ← curry_natural_left]
    congr 1
    dsimp only [H]
    rw [← Category.assoc _ factorSquareMap, factorSquareMap_δ1, Category.id_comp,
      whiskerLeft_snd]
  · change (stdSimplex.δ 2 ≫ τ ≫ (KO r).ι) ≫ evalAtVertex v1 O = _
    rw [hτ, comp_evalAtVertex, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have h : lift (SSet.const v1) (𝟙 (Δ[1] : SSet.{u})) ≫ (Δ[1] ◁ stdSimplex.δ 2) =
        lift (SSet.const v1) (stdSimplex.δ (2 : Fin 3)) := by rw [lift_whiskerLeft, Category.id_comp]
    rw [h, factorSquareMap_δ2_v1, lift_snd_assoc, Category.id_comp]
  · change (stdSimplex.δ 0 ≫ τ ≫ (KO r).ι) ≫ evalAtVertex v1 O = _
    rw [hτ, comp_evalAtVertex, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have h : lift (SSet.const v1) (𝟙 (Δ[1] : SSet.{u})) ≫ (Δ[1] ◁ stdSimplex.δ 0) =
        lift (SSet.const v1) (stdSimplex.δ (0 : Fin 3)) := by rw [lift_whiskerLeft, Category.id_comp]
    rw [h, factorSquareMap_δ0_v1, lift_snd_assoc, SSet.const_comp]

set_option maxHeartbeats 650000 in
private theorem isInertEdge_diagonalEvaluation
    {O C M : SSet.{u}} [O.Quasicategory] [C.Quasicategory] {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    {q : C ⟶ O} {π : M ⟶ O} (ev : pullback π (e₀ r) ⟶ C)
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd Δ[1] O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (hδ₁ : δ ≫ e₁ r = 𝟙 O)
    (d : (Δ[1] : SSet.{u}) ⟶ (ModTilde r q π ev : SSet.{u}))
    (hd : InertEdgeModTilde r q π ev d) :
    IsInertEdge (q ≫ r) (d ≫ (ModTilde r q π ev).ι ≫ evaluatePushforwardSection δ hδ₀ ev) := by
  let D := ModTilde r q π ev
  let f := d ≫ D.ι ≫ π
  obtain ⟨τ, b, hτ₀, hb₂, hb₀, hb₁, hτ, hτ₂, hτT⟩ :=
    exists_factor_diagonal_inertEdgeKO δ hδ hδ₀ hδ₁ f hd.1
  let U : (Δ[2] : SSet.{u}) ⟶ pullback π (e₀ r) :=
    pullback.lift (b ≫ d ≫ D.ι) τ (by rw [hτ₀, Category.assoc, Category.assoc d])
  have hMain : stdSimplex.δ 1 ≫ U =
      (d ≫ D.ι) ≫ HigherAlgebra.Module.sectionOfBaseChange δ hδ₀ π := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (stdSimplex.δ 1),
        hb₁, Category.id_comp, Category.assoc (d ≫ D.ι), pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, hτ, Category.assoc (d ≫ D.ι), pullback.lift_snd]
      exact Category.assoc _ _ _
  have hUpper : IsInertEdge (q ≫ r) ((stdSimplex.δ 2 ≫ U) ≫ ev) := by
    let w := d.app (op ⦋0⦌) v0
    let a : (Δ[0] : SSet.{u}) ⟶ M := SSet.yonedaEquiv.symm w.val
    let s := a ≫ π
    have hw : SSet.const (X := (Δ[1] : SSet.{u})) v0 ≫ d ≫ D.ι = SSet.const w.val := by
      rw [SSet.const_comp]
      rfl
    have hs : (stdSimplex.δ 2 ≫ τ) ≫ e₀ r = SSet.const (SSet.yonedaEquiv s) := by
      rw [Category.assoc, hτ₀, ← Category.assoc, hb₂, SSet.const_comp]
      dsimp only [s, a]
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hs' : s = SSet.const (X := (Δ[0] : SSet.{u})) (SSet.yonedaEquiv s) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let ef : (Δ[1] : SSet.{u}) ⟶ pullback s (e₀ r) :=
      pullback.lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ 2 ≫ τ) (by
        exact (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ O ↦ stdSimplex.isTerminalObj₀.from Δ[1] ≫ t) hs').trans
          ((SSet.comp_const _ _).trans hs.symm))
    have heq : ef ≫ shapeChange (e₀ r) a rfl = stdSimplex.δ 2 ≫ U := by
      apply pullback.hom_ext
      · rw [Category.assoc, shapeChange_fst, ← Category.assoc ef, pullback.lift_fst]
        change stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm w.val = _
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, Category.assoc, pullback.lift_fst,
          ← Category.assoc (stdSimplex.δ 2), hb₂, hw]
      · rw [Category.assoc, shapeChange_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd]
    have hP : FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) M π ev w.val :=
      (mem_fullSubcategory_obj_zero _ _).1 w.property
    have he₀ : IsInertEdge r (ef ≫ pullback.snd s (e₀ r) ≫ e₀ r) := by
      rw [← Category.assoc, pullback.lift_snd, hs]
      exact isInertEdge_const r _
    have he₁ : IsInertEdge r (ef ≫ pullback.snd s (e₀ r) ≫ e₁ r) := by
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, hτ₂]
      exact hd.1
    rw [← heq, Category.assoc]
    exact hP ef he₀ he₁
  have hLower : IsInertEdge (q ≫ r) ((stdSimplex.δ 0 ≫ U) ≫ ev) := by
    have hL₀ : (stdSimplex.δ 0 ≫ τ) ≫ e₀ r = f := by
      rw [Category.assoc, hτ₀, ← Category.assoc, hb₀, Category.id_comp]
    have hL₁ : IsEquivalenceEdge ((stdSimplex.δ 0 ≫ τ) ≫ e₁ r) := by
      rw [Category.assoc, hτT]
      exact isEquivalenceEdge_const _
    have hL := hd.2 (stdSimplex.δ 0 ≫ τ) hL₀ hL₁
    have hl : stdSimplex.δ 0 ≫ U = pullback.lift (d ≫ D.ι) (stdSimplex.δ 0 ≫ τ)
        ((Category.assoc _ _ _).trans hL₀.symm) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
          ← Category.assoc (stdSimplex.δ 0), hb₀, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [hl]
    exact hL
  have h := isInertEdge_of_simplex (U ≫ ev)
    (by rwa [← Category.assoc]) (by rwa [← Category.assoc])
  rw [← Category.assoc, hMain] at h
  simpa only [evaluatePushforwardSection, Category.assoc] using h

open HigherAlgebra.Operad.OrderedBinary
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherToposTheory.ColimitCompletion (edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.RelativeHomotopyBoundary (areHomotopic_of_comp_isIso_left)
open LeanFormalizations.Quasicategories (IsZero)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- HA 3.4.2.3 for the unit objects supplied by a trivial algebra. Only pointedness
of the base and the unit property of the section are needed beyond the operad
fibration hypotheses. -/
private theorem liftSemiInert {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hO : IsInfinityOperad r) (hC : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hPtd : IsPointed O)
    {AMap : O ⟶ C} (hAMap : AMap ≫ q = 𝟙 O) :
    let s := q ≫ r
    let add (M N : FinitePointed.{u}) : FinitePointed.{u} := FinitePointed.obj (M.arity + N.arity)
    let pr₁ (M N : FinitePointed.{u}) : add M N ⟶ M :=
      ⟨fun x ↦ match x with
        | none => none
        | some ⟨⟨i, _⟩⟩ => if h : i < M.arity then some ⟨⟨i, h⟩⟩ else none, rfl⟩
    let pr₂ (M N : FinitePointed.{u}) : add M N ⟶ N :=
      ⟨fun x ↦ match x with
        | none => none
        | some ⟨⟨i, hi⟩⟩ => if h : M.arity ≤ i then some ⟨⟨i - M.arity, Nat.sub_lt_left_of_lt_add h hi⟩⟩ else none, rfl⟩
    let Cact := StrictConcatenation.actSub s
    let Oact := StrictConcatenation.actSub r
    let qAct : (Cact : SSet.{u}) ⟶ (Oact : SSet.{u}) :=
      SSet.Subcomplex.lift (Cact.ι ≫ q) (by
        rintro d _ ⟨t, rfl⟩ e
        obtain ⟨M, N, f, hf, hact⟩ := t.2 e
        refine ⟨M, N, f, ?_, hact⟩
        calc SSet.yonedaEquiv.symm (O.map e.op (q.app d t.1)) ≫ r
            = SSet.yonedaEquiv.symm (C.map e.op t.1) ≫ s := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply, ← NatTrans.naturality_apply]
              rfl
          _ = nerveEdge f := hf)
    let c₁ : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve :=
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
    let C₁ : SSet.{u} := pullback s c₁
    let unaryToActive {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
        pullback p c₁ ⟶ (StrictConcatenation.actSub p : SSet.{u}) :=
      SSet.Subcomplex.lift (pullback.fst p c₁) (by
        rintro d _ ⟨t, rfl⟩ e
        refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, rfl⟩
        apply SSet.yonedaEquiv.injective
        have ht : (pullback.fst p c₁ ≫ p).app d t = (pullback.snd p c₁ ≫ c₁).app d t :=
          congrArg (fun f : pullback p c₁ ⟶ FinitePointed.nerve ↦ f.app d t) pullback.condition
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          show SSet.yonedaEquiv (nerveEdge (𝟙 (FinitePointed.obj 1))) =
            ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1)) from Equiv.apply_symm_apply _ _]
        have h1 : p.app (op ⦋1⦌) (X.map e.op ((pullback.fst p c₁).app d t)) =
            c₁.app (op ⦋1⦌) ((Δ[0] : SSet.{u}).map e.op ((pullback.snd p c₁).app d t)) := by
          rw [NatTrans.naturality_apply p, NatTrans.naturality_apply c₁]
          exact congrArg (FinitePointed.nerve.map e.op) ht
        change p.app (op ⦋1⦌) (X.map e.op ((pullback.fst p c₁).app d t)) = _
        rw [h1]
        change FinitePointed.nerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (ComposableArrows.mk₀ (FinitePointed.obj 1)) = _
        have hDeg : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext k
          let a : Fin 1 := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k
          let b : Fin 1 := (SimplexCategory.σ (0 : Fin 1)).toOrderHom k
          exact congrArg Fin.val (Subsingleton.elim a b)
        rw [hDeg]
        exact nerve.σ₀_mk₀_eq (FinitePointed.obj 1))
    let iC₁ : C₁ ⟶ (Cact : SSet.{u}) := unaryToActive s
    let isWeakOperadicColimit (g : LeanFormalizations.Quasicategories.simplicialJoin
        (Δ[0] : SSet.{u}) Δ[0] ⟶ (Cact : SSet.{u})) : Prop :=
      trivialKanFibrations (ActiveFiberComparison.restrictedComparison
        (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0]) g qAct iC₁)
    let isConcat (f : (Δ[1] : SSet.{u}) ⟶ C) (D : C _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      let M₀ : FinitePointed.{u} := (s.app (op ⦋0⦌) (edgeSource f)).obj 0
      let M₁ : FinitePointed.{u} := (s.app (op ⦋0⦌) (edgeTarget f)).obj 0
      let N : FinitePointed.{u} := (s.app (op ⦋0⦌) D).obj 0
      ∃ H₁ H₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        ι₀ ≫ H₁ = g ∧ ι₁ ≫ H₁ = f ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₁) ≫ s =
          nerveEdge (pr₁ M₀ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₁) ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₁) ≫ s =
          nerveEdge (pr₁ M₁ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₁) ∧
        ι₀ ≫ H₂ = g ∧ ι₁ ≫ H₂ = SSet.const D ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₂) ≫ s =
          nerveEdge (pr₂ M₀ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H₂) ∧
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₂) ≫ s =
          nerveEdge (pr₂ M₁ N) ∧
        IsCocartesianEdge s (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H₂)
    let isOperadicColimit (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      (∃ (M N : FinitePointed.{u}) (k : M ⟶ N), f ≫ s = nerveEdge k ∧ k.toFun ⁻¹' {none} = {none}) ∧
      ∀ (D : C _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ C), isConcat f D g →
        ∃ gAct : (Δ[1] : SSet.{u}) ⟶ (Cact : SSet.{u}),
          gAct ≫ Cact.ι = g ∧
            isWeakOperadicColimit ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ gAct)
    let overZero (x : C _⦋0⦌) : Prop :=
      s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)
    let overOne (x : C _⦋0⦌) : Prop :=
      s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)
    let exhibitsXUnit (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      overZero (edgeSource f) ∧ overOne (edgeTarget f) ∧ isOperadicColimit f
    let exhibitsUnitObject (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      overZero (edgeSource f) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = f →
        IsInertEdge s (stdSimplex.δ 0 ≫ σ) → overOne (edgeTarget (stdSimplex.δ 0 ≫ σ)) →
          exhibitsXUnit (stdSimplex.δ 1 ≫ σ)
    (∀ (z : O _⦋0⦌), IsZero O z → ∀ (X : O _⦋0⦌) (u : (Δ[1] : SSet.{u}) ⟶ O),
      stdSimplex.δ 1 ≫ u = SSet.const z → stdSimplex.δ 0 ≫ u = SSet.const X →
        exhibitsUnitObject (u ≫ AMap)) →
    ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y),
      IsSemiInertEdge r e →
      ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
  intro s add pr₁ pr₂ Cact Oact qAct c₁ C₁ unaryToActive iC₁ isWeakOperadicColimit isConcat
    isOperadicColimit overZero overOne exhibitsXUnit exhibitsUnitObject hTriv x y e he
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hAMapApp {n : SimplexCategoryᵒᵖ} (t : O.obj n) :
      q.app n (AMap.app n t) = t :=
    ConcreteCategory.congr_hom (congr_app hAMap n) t
  have hUnits := HABook.operadicUnitObject O C r q hO hC hq
  have unitLift (x : C _⦋0⦌) {y : O _⦋0⦌} (a : Edge (q.app (op ⦋0⦌) x) y)
      (ha : EdgeOver r a pointedArrowHom) :
      ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = a.edge ∧
        exhibitsXUnit (SSet.yonedaEquiv.symm d.edge) := by
    let aMap := a.map AMap
    have haMap : q.app (op ⦋1⦌) aMap.edge = a.edge := hAMapApp a.edge
    have haY : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) := ha.target
    have hX : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) := ha.source
    have hX' : (q ≫ r).app (op ⦋0⦌) (AMap.app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) =
        ComposableArrows.mk₀ (FinitePointed.obj 0) := by
      change r.app (op ⦋0⦌) (q.app (op ⦋0⦌) (AMap.app (op ⦋0⦌) _)) = _
      rw [hAMapApp]
      exact ha.source
    obtain ⟨p₀, hp₀, hpTriv⟩ := arityZero_restriction hO hC hq.2
    let X₀ := arityZero (q ≫ r)
    let x₀ : (X₀ : SSet.{u}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hX⟩
    let x₁ : (X₀ : SSet.{u}) _⦋0⦌ :=
      ⟨AMap.app (op ⦋0⦌) (q.app (op ⦋0⦌) x), (mem_fullSubcategory_obj_zero _ _).2 hX'⟩
    have hpApp (n : SimplexCategoryᵒᵖ) (t : (X₀ : SSet.{u}).obj n) :
        (p₀.app n t).val = q.app n t.val := by
      change (p₀ ≫ (arityZero r).ι).app n t = (X₀.ι ≫ q).app n t
      exact ConcreteCategory.congr_hom (congr_app hp₀ n) t
    have hx01 : p₀.app (op ⦋0⦌) x₀ = p₀.app (op ⦋0⦌) x₁ := by
      apply Subtype.ext
      rw [hpApp, hpApp]
      exact (hAMapApp _).symm
    let id₀ := (Edge.id (p₀.app (op ⦋0⦌) x₀)).ofEq rfl hx01
    obtain ⟨g₀, hg₀⟩ := exists_edge_lift_of_trivialKanFibrations hpTriv x₀ x₁ id₀
    let g := g₀.map X₀.ι
    have hg : q.app (op ⦋1⦌) g.edge = (Edge.id (q.app (op ⦋0⦌) x)).edge := by
      change q.app (op ⦋1⦌) g₀.edge.val = _
      rw [← hpApp, hg₀]
      change ((Edge.id (p₀.app (op ⦋0⦌) x₀)).map (arityZero r).ι).edge = _
      rw [Edge.map_id]
      exact congrArg (fun u : O _⦋0⦌ ↦ (Edge.id u).edge) (hpApp _ x₀)
    let a' := a.ofEq rfl (hAMapApp y).symm
    have τ : Edge.CompStruct (g.map q) (aMap.map q) a' :=
      Edge.CompStruct.mk (Edge.CompStruct.idComp a).simplex
        ((Edge.CompStruct.idComp a).d₂.trans hg.symm)
        ((Edge.CompStruct.idComp a).d₀.trans haMap.symm)
        (Edge.CompStruct.idComp a).d₁
    obtain ⟨d, ⟨σ⟩, hd⟩ := exists_compStruct_map_eq q g aMap τ
    have hgIso : IsIso (homMk g) := arityZero_edge_isIso hC hX hX' g
    have hHom := areHomotopic_of_comp_isIso_left σ hgIso
    have hUnit : exhibitsUnitObject (SSet.yonedaEquiv.symm aMap.edge) := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact hTriv _ ((arityZero_isZero hO hPtd _).1 ha.source) _
        (SSet.yonedaEquiv.symm a.edge)
        (a.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
        (a.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    have hdUnit := ((hUnits.2 _ _ hHom).2).2 hUnit
    refine ⟨_, d, hd, (hUnits.1 _ ?_).1 hdUnit⟩
    change (q ≫ r).app (op ⦋0⦌) (edgeTarget (SSet.yonedaEquiv.symm d.edge)) = _
    rw [edgeTarget_yonedaEquiv_symm]
    change r.app (op ⦋0⦌) (q.app (op ⦋0⦌) (AMap.app (op ⦋0⦌) y)) = _
    rw [hAMapApp]
    exact haY
  have hConcat : ConcatenatesUnaryUnitEdges r q exhibitsXUnit := by
    unfold ConcatenatesUnaryUnitEdges
    intro n a F hF hOne hBlocks
    let O₁ : SSet.{u} := pullback r c₁
    let iO₁ : O₁ ⟶ (Oact : SSet.{u}) := unaryToActive r
    let qOne : C₁ ⟶ O₁ := pullback.lift (pullback.fst s c₁ ≫ q) (pullback.snd s c₁)
      (by rw [Category.assoc]; exact pullback.condition)
    have hm : qOne ≫ iO₁ = iC₁ ≫ qAct := by
      apply (cancel_mono Oact.ι).1
      have wO : iO₁ ≫ Oact.ι = pullback.fst r c₁ := SSet.Subcomplex.lift_ι _ _
      have wC : iC₁ ≫ Cact.ι = pullback.fst s c₁ := SSet.Subcomplex.lift_ι _ _
      have wp : qAct ≫ Oact.ι = Cact.ι ≫ q := SSet.Subcomplex.lift_ι _ _
      rw [Category.assoc, wO, pullback.lift_fst, Category.assoc, wp, ← Category.assoc, wC]
    let K := fun _ : Fin n ↦ (Δ[0] : SSet.{u})
    let d := fun i ↦ (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ a i
    have hvertex : (HigherToposTheory.simplicialJoinStdIso 0 0).hom.app (op ⦋0⦌)
        (simplicialRightConeVertex (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 1 := by
      have h : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ 0 := by
        change HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _ = _
        rw [RelativeNerve.iso_to_stdSimplex_eq (HigherToposTheory.simplicialJoinStdIso 0 0)
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0)]
        exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
      have he := congrArg SSet.yonedaEquiv h
      have hδ : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1 := by
        rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app (Δ[0] : SSet.{u}))
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom).symm.trans (he.trans hδ)
    have h1 (i : Fin n) :
        ((d i ≫ Cact.ι) ≫ (q ≫ r)).app (op ⦋0⦌) (simplicialRightConeVertex (K i)) =
          ComposableArrows.mk₀ (FinitePointed.obj 1) := by
      change s.app (op ⦋0⦌) ((a i ≫ Cact.ι).app (op ⦋0⦌)
        ((HigherToposTheory.simplicialJoinStdIso 0 0).hom.app (op ⦋0⦌) _)) = _
      rw [hvertex]
      exact hOne i
    have hw : ∀ i, IsWeaklyContractible (K i) :=
      fun _ ↦ HigherToposTheory.isWeaklyContractible_stdSimplex ⦋0⦌
    have provider := HABook.operadicColimitContractibleRelative O C r q hO hC hq n K d (by
      intro i
      rcases hBlocks i with hEq | hUnit
      · let iso : simplicialRightCone (Δ[0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
          HigherToposTheory.simplicialJoinStdIso 0 0
        have he :
            IsEquivalenceEdge (iso.inv ≫
              simplicialRightConeFunctor.map (𝟙 (Δ[0] : SSet.{u})) ≫ d i ≫ Cact.ι) := by
          dsimp only [d]
          rw [simplicialRightConeFunctor.map_id, Category.id_comp, Category.assoc iso.hom,
            Iso.inv_hom_id_assoc]
          exact hEq
        exact HABook.operadicColimitPointCone O C r q hO hC hq Δ[0] (Iso.refl _) (d i) he
      · obtain ⟨G, hStrict⟩ := StrictConcatenation.exists_isConcat hC 2
        refine ⟨G, (indexedConcat_exact 2 s G).2 hStrict, fun c ↦ ?_⟩
        let e := a i
        let g := lift e (SSet.const c) ≫ pairToFinTwo (Cact : SSet.{u}) ≫ G
        have hge : e ≫ Pi.lift (fun j : Fin 2 ↦ if j = 0 then 𝟙 _ else SSet.const c) ≫ G = g := by
          have h := lift_const_pairToFinTwo (Cact : SSet.{u}) c
          calc
            _ = e ≫ (lift (𝟙 _) (SSet.const c) ≫ pairToFinTwo (Cact : SSet.{u})) ≫ G :=
              congrArg (fun v : (Cact : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin 2 ↦ (Cact : SSet.{u}) ↦
                e ≫ v ≫ G) h.symm
            _ = g := by
              rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
                Category.comp_id, SSet.comp_const]
              rfl
        have hWitness : isConcat (e ≫ Cact.ι) c.val (g ≫ Cact.ι) := by
          obtain ⟨H₁, h₁₀, h₁₁, hp₁⟩ := binaryUnitProjection s hStrict e c 0
          obtain ⟨H₂, h₂₀, h₂₁, hp₂⟩ := binaryUnitProjection s hStrict e c 1
          let M (j : Fin 2) := (s.app (op ⦋0⦌) ((e ≫ Cact.ι).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm j))).obj 0
          let N := (s.app (op ⦋0⦌) c.val).obj 0
          have hpr₁ (j : Fin 2) : binProj1 (M j) N = pr₁ (M j) N := by
            refine (binProj_value_left (M j) N).trans ?_
            apply Pointed.Hom.ext
            funext x
            rcases x with _ | ⟨⟨i, hi⟩⟩ <;> rfl
          have hpr₂ (j : Fin 2) : binProj2 (M j) N = pr₂ (M j) N := by
            refine (binProj_value_right (M j) N).trans ?_
            apply Pointed.Hom.ext
            funext x
            rcases x with _ | ⟨⟨i, hi⟩⟩ <;> rfl
          have left (j : Fin 2) := (hp₁ j).1.trans (congrArg nerveEdge (hpr₁ j))
          have right (j : Fin 2) := (hp₂ j).1.trans (congrArg nerveEdge (hpr₂ j))
          exact ⟨H₁, H₂, h₁₀, h₁₁, left 0, (hp₁ 0).2, left 1, (hp₁ 1).2,
            h₂₀, h₂₁, right 0, (hp₂ 0).2, right 1, (hp₂ 1).2⟩
        obtain ⟨g', hg', hh⟩ := (hUnit.2.2.2 c.val (g ≫ Cact.ι) hWitness)
        have hgg : g' = g := (cancel_mono Cact.ι).1 hg'
        rw [hgg] at hh
        have hgd : d i ≫ Pi.lift (fun j : Fin 2 ↦ if j = 0 then 𝟙 _ else SSet.const c) ≫ G =
            (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ g := by
          dsimp only [d]
          rw [Category.assoc, hge]
        have hweak := unitWeakComparison qAct iC₁ iO₁ qOne hm g hh
        rw [← hgd] at hweak
        exact hweak) h1 hw
    exact (isCocartesianEdge_pointConcatenation_iff q a (F ≫ Cact.ι)).2
      (provider.2 F ((indexedConcat_exact n s F).2 hF))
  exact exists_cocartesianLift_semiInert hO hC hq unitLift hConcat x e he

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra 3.4.2.1. Diagonal evaluation identifies modules over a trivial algebra with
objects of the total operad, with their inert edges. -/
public theorem operadicModulesOverTrivialAlgebra : HASpec.operadicModulesOverTrivialAlgebra.{u} := by
  unfold HASpec.operadicModulesOverTrivialAlgebra
  intro inert active semiInert isNull ρ add pr₁ pr₂ isInfinityOperad inertEdge activeEdge semiInertEdge
    nullEdge isOperadMap isOperadFibration isFlatFibration actSub O C instO instC r q s v0 v1
    ArrO KO K0O e₀ e₁ e0Null e1Null O₁ isCoherent Cact Oact qAct c₁ C₁ iC₁
    isWeakOperadicColimit isConcat isOperadicColimit overZero overOne exhibitsXUnit exhibitsUnitObject
    isTrivial isPushforward fiberPreservesInert FunOver mapOver Alg evAlg hO hCoh hC hq
    MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev φAlg hφπ hφev
    diagO hdiag hdiag0 δMMod ModOC ψ δ A hTriv ModA qA δA
  have hO' : IsInfinityOperad r := hO
  have hC' : IsInfinityOperad (q ≫ r) := hC
  have hq' : IsOperadFibration (q ≫ r) r q := hq
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq'.2
  have hcat {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalFibration f) :
      categoricalFibrations f := by
    intro K L i hi
    let : Mono i := hi.1
    exact hf i ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences i).2 hi.2)
  have hqc : categoricalFibrations q := hcat hq'.2
  have hFlat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hCoh.2.2.2 σ)
  have he₀ : categoricalFibrations e₀ := hcat hCoh.2.2.1
  have hPtd : IsPointed O := hCoh.1
  have hMap : mapOver A.val ≫ q = 𝟙 O :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) A.val)
  obtain ⟨z, hz⟩ := hCoh.1
  have hU : ∀ X : O _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      edgeTarget (f ≫ q) = X ∧ exhibitsUnitObject f := by
    intro X
    obtain ⟨hz₀⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
    obtain ⟨e, -⟩ : ∃ e : Edge z X, HomotopyCategory.homMk e = hz₀.to (HomotopyCategory.mk X) :=
      exists_edge_of_homotopyCategory_hom (hz₀.to (HomotopyCategory.mk X))
    refine ⟨SSet.yonedaEquiv.symm e.edge ≫ mapOver A.val, ?_, ?_⟩
    · rw [Category.assoc, hMap, Category.comp_id, edgeTarget_yonedaEquiv_symm]
    · exact hTriv z hz X _ (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
        (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  have hAInit : IsInitial (Alg : SSet.{u}) A :=
    (((HABook.trivialAlgebraInitial O C r q hO hC hq hPtd hU).2 A).out 3 1).1 hTriv
  have hN := isCartesianFibration_nullArrows_source hO'
  have hAlg := categoricalFibrations_of_isPushforward hN.categoricalFibrations
    (isFlat_of_isCartesianFibration hN) hqc (show IsPushforward _ _ _ q _ _ _ hevA from hA)
  let : InnerFibration πA := ((quasicategoryIsofibrations_iff πA).1
    (categoricalFibrations_le_quasicategoryIsofibrations πA hAlg)).1
  let : AAlg.Quasicategory := quasicategory_of_innerFibration πA
  let : (pAlg : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : FunOver.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 O)
  let : (Alg : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hθ : categoricalFibrations θ :=
    categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA) hO' he₀ hFlat hqc hM hA pAlg θ hθπ hθev
  have hPair := trivialKanFibrations_nullArrowEvaluation hO' hPtd
  have hφ : categoricalEquivalences φAlg :=
    categoricalEquivalences_nullArrowAlgebraComparison (r := r) (hev := hevA) hPair hN.categoricalFibrations hA
      φAlg hφπ hφev
  let : InnerFibration (OperadicModuleTildeAlgebras.e₀ r) :=
    SimplicialMap.IsCategoricalFibration.innerFibration hCoh.2.2.1
  have hlift := liftSemiInert hO' hC' hq' hPtd hMap hTriv
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations hPair
  have hta : t ≫ e0Null = fst O O := by
    have h := congrArg (· ≫ fst O O) ht
    rwa [Category.assoc, lift_fst, Category.id_comp] at h
  have htb : t ≫ e1Null = snd O O := by
    have h := congrArg (· ≫ snd O O) ht
    rwa [Category.assoc, lift_snd, Category.id_comp] at h
  obtain ⟨g, hgφ, hgev⟩ := exists_algebraByNullSection (r := r) hevA t hta htb
  have hg : φAlg ≫ g = fst (Alg : SSet.{u}) O := hgφ φAlg hφπ hφev
  have hGV (w : (pAlg : SSet.{u}) _⦋0⦌) (τ : (Δ[0] : SSet.{u}) ⟶ O)
      (hτ : (SSet.yonedaEquiv.symm w ≫ pAlg.ι) ≫ πA = τ) :
      mapOver (g.app (op ⦋0⦌) w).val = nullFiberTargetSection t hta τ ≫
        evaluate e0Null evA (SSet.yonedaEquiv.symm w ≫ pAlg.ι) hτ := by
    subst τ
    obtain ⟨j, -, hj, hje⟩ := hgev w
    have hJ : j = nullFiberTargetSection t hta ((SSet.yonedaEquiv.symm w ≫ pAlg.ι) ≫ πA) := by
      apply pullback.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · let τ₀ := (SSet.yonedaEquiv.symm w ≫ pAlg.ι) ≫ πA
        have hrhs : nullFiberTargetSection t hta τ₀ ≫ pullback.snd τ₀ e0Null =
            lift (stdSimplex.isTerminalObj₀.from O ≫ τ₀) (𝟙 O) ≫ t := pullback.lift_snd _ _ _
        exact hj.trans hrhs.symm
    rw [hJ] at hje
    exact hje
  have hθπ' : (θ ≫ pAlg.ι) ≫ πA = ModTilde.ι ≫ πM :=
    (Category.assoc _ _ _).trans hθπ
  have hθev' : evaluate e0Null evA (θ ≫ pAlg.ι) hθπ' =
      sourceChange K0O.ι e₀ (ModTilde.ι ≫ πM) ≫ evaluate e₀ evM ModTilde.ι rfl :=
    hθev.trans (sourceChange_evaluation_eq_pullbackMap K0O.ι evM ModTilde.ι).symm
  have hInit (a : (Alg : SSet.{u}) _⦋0⦌)
      (h : ∀ y, IsRelativeLeftKanExtensionAt
        (fun x : O.HomotopyCategory ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
          ComposableArrows.mk₀ (FinitePointed.obj 0)) q (mapOver a.val) y) :
      IsInitial (Alg : SSet.{u}) a :=
    (((HABook.trivialAlgebraInitial O C r q hO hC hq hPtd hU).2 a).out 2 1).1 h
  let T := fullSubcategory (Alg : SSet.{u}) (fun a ↦ IsInitial (Alg : SSet.{u}) (HomotopyCategory.objEquiv a))
  let Q := essentialImageProperty ((T.ι ▷ O) ≫ φAlg)
  let PK : ObjectProperty (KO : SSet.{u}).HomotopyCategory := fun w ↦
    IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv w).val)
  let PM : ObjectProperty MMod.HomotopyCategory := fun v ↦
    fiberPreservesInert (KO : SSet.{u}) e₀ e₁ MMod πM evM (HomotopyCategory.objEquiv v)
  have hR (v : MMod _⦋0⦌) :
      representedKanVertex e₀ PK q πM evM v ↔
        ∃ w : (ModTilde : SSet.{u}) _⦋0⦌, w.val = v ∧ Q (HomotopyCategory.mk (θ.app (op ⦋0⦌) w)) := by
    let vw := SSet.yonedaEquiv.symm v
    let σ := vw ≫ πM
    let F := evaluate e₀ evM vw rfl
    have hF : F ≫ q = pullback.snd σ e₀ ≫ e₁ := by
      change (shapeChange e₀ vw rfl ≫ evM) ≫ q = _
      rw [Category.assoc, hevM, shapeChange_snd_assoc]
    have hK := moduleFiber_relativeLeftKan_iff hqc hO' hPtd hC' hq' diagO hdiag hdiag0
      hlift t hta htb hInit σ F hF
    refine hK.symm.trans ((moduleVertex_initialNullSection_iff K0O.ι evM evA t hta pAlg θ hθπ' hθev' g hGV v).trans ?_)
    constructor
    · rintro ⟨w, hw, hi⟩
      exact ⟨w, hw, (mem_initialObjectImage_iff φAlg hφ g hg _).2 hi⟩
    · rintro ⟨w, hw, hi⟩
      exact ⟨w, hw, (mem_initialObjectImage_iff φAlg hφ g hg _).1 hi⟩
  have hEquiv : categoricalEquivalences δA := by
    exact categoricalEquivalences_diagonalModules (hevM := hevM) hq'.2 hqc hM diagO hdiag hdiag0
      hlift PM θ hθ φAlg hφ A hAInit hR
  let incModA : ModA ⟶ ModOC := pullback.fst _ _
  let j : ModOC ⟶ (ModTilde : SSet.{u}) := pullback.fst θ φAlg
  let l : O ⟶ (Alg : SSet.{u}) ⊗ O := lift (SSet.const A) (𝟙 O)
  let sA : O ⟶ (pAlg : SSet.{u}) := l ≫ φAlg
  let Amap : O ⟶ C := lift (𝟙 O) (SSet.const A) ≫ evAlg
  have hsA : sA ≫ pAlg.ι ≫ πA = 𝟙 O := by
    rw [show sA = l ≫ φAlg from rfl, Category.assoc, hφπ]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hsection : incModA ≫ ψ = qA ≫ l := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact (pullback.condition (f := ψ ≫ fst (Alg : SSet.{u}) O)
        (g := (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u})) )).trans (SSet.comp_const _ _)
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have hP : IsPullback incModA qA ψ l := by
    let toFiber (c : PullbackCone ψ l) : c.pt ⟶ ModA :=
      pullback.lift c.fst (stdSimplex.isTerminalObj₀.from _) (by
        rw [← Category.assoc, c.condition, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        simp only [SSet.comp_const])
    refine IsPullback.of_isLimit' ⟨hsection⟩
      (PullbackCone.IsLimit.mk hsection toFiber (fun _ ↦ pullback.lift_fst _ _ _) ?_ ?_)
    · intro c
      have h := c.condition =≫ snd (Alg : SSet.{u}) O
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id] at h
      change toFiber c ≫ pullback.fst _ _ ≫ ψ ≫ snd (Alg : SSet.{u}) O = c.snd
      rw [← Category.assoc, pullback.lift_fst]
      exact h
    · intro c m hm _
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact hm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have sq : IsPullback (incModA ≫ j) qA θ sA :=
    hP.paste_horiz (IsPullback.of_hasPullback θ φAlg)
  let U := pullback (𝟙 O) e0Null
  let m : U ⟶ pullback (snd (Alg : SSet.{u}) O) e0Null :=
    pullback.map (𝟙 O) e0Null (snd (Alg : SSet.{u}) O) e0Null l (𝟙 _) (𝟙 O)
      (by rw [Category.comp_id, CartesianMonoidalCategory.lift_snd])
      (by rw [Category.comp_id, Category.id_comp])
  have hm₁ : m ≫ pullback.fst (snd (Alg : SSet.{u}) O) e0Null =
      pullback.fst (𝟙 O) e0Null ≫ l := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd (snd (Alg : SSet.{u}) O) e0Null =
      pullback.snd (𝟙 O) e0Null := by
    dsimp only [m, pullback.map]
    rw [pullback.lift_snd, Category.comp_id]
  let mφ := pullback.map (snd (Alg : SSet.{u}) O) e0Null πA e0Null
    (φAlg ≫ pAlg.ι) (𝟙 _) (𝟙 O) (by rw [Category.comp_id, Category.assoc, hφπ])
    (by rw [Category.comp_id, Category.id_comp])
  have hmap : pullback.map (𝟙 O) e0Null πA e0Null (sA ≫ pAlg.ι) (𝟙 _) (𝟙 O)
      (by rw [Category.comp_id, Category.assoc, hsA]) (by rw [Category.comp_id, Category.id_comp]) =
      m ≫ mφ := by
    apply pullback.hom_ext
    · simp only [mφ, sA, pullback.map, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc m, hm₁, Category.assoc]
    · simp only [mφ, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
      exact hm₂.symm
  let jA := lift (pullback.snd (snd (Alg : SSet.{u}) O) e0Null ≫ e1Null)
    (pullback.fst (snd (Alg : SSet.{u}) O) e0Null ≫ fst (Alg : SSet.{u}) O)
  have hpair : m ≫ jA =
      pullback.snd (𝟙 O) e0Null ≫ e1Null ≫ lift (𝟙 O) (SSet.const A) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [jA, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      rw [← Category.assoc m, hm₂]
    · simp only [jA, Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc m, hm₁, Category.assoc, show l ≫ fst (Alg : SSet.{u}) O =
        SSet.const A from CartesianMonoidalCategory.lift_fst _ _]
      simp only [SSet.comp_const]
  have hsev : pullback.map (𝟙 O) e0Null πA e0Null (sA ≫ pAlg.ι) (𝟙 _) (𝟙 O)
        (by rw [Category.comp_id, Category.assoc, hsA]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
      pullback.snd (𝟙 O) e0Null ≫ e1Null ≫ Amap :=
    (congrArg (· ≫ evA) hmap).trans ((Category.assoc m mφ evA).trans
      ((congrArg (m ≫ ·) hφev).trans ((Category.assoc m jA evAlg).symm.trans
        ((congrArg (· ≫ evAlg) hpair).trans (by simp only [Amap, Category.assoc])))))
  have hfixed := HigherAlgebra.Module.fixedAlgebra_inert_edges hO' he₀ hFlat hq' hC'.1
    (hevM := hevM) (hevA := hevA) hM hA θ hθπ hθev Amap sA hsA hsev sq
  have hδ₁ : diagO ≫ e₁ = 𝟙 O := by
    change diagO ≫ KO.ι ≫ evalAtVertex v1 O = 𝟙 O
    rw [← Category.assoc, hdiag, comp_evalAtVertex, uncurry_curry, lift_snd]
  have hiA : (incModA ≫ j) ≫ ModTilde.ι ≫ πM = qA := by
    rw [← hθπ, ← Category.assoc, sq.w, Category.assoc, hsA, Category.comp_id]
  have hδM : δMMod ≫ q = πM :=
    evaluatePushforwardSection_over diagO hdiag0 hδ₁ hevM
  have hδA : δA ≫ q = qA := by
    change (incModA ≫ j ≫ ModTilde.ι ≫ δMMod) ≫ q = qA
    rw [Category.assoc, Category.assoc, Category.assoc, hδM, ← Category.assoc incModA]
    exact hiA
  refine ⟨⟨?_, fun d hd ↦ ?_⟩, hEquiv⟩
  · change δA ≫ q ≫ r = qA ≫ r
    rw [← Category.assoc, hδA]
  · have hI := (hfixed.2 d).1 hd
    have h := isInertEdge_diagonalEvaluation evM diagO hdiag hdiag0 hδ₁ (d ≫ incModA ≫ j) hI
    change IsInertEdge (q ≫ r)
      (d ≫ incModA ≫ j ≫ (OperadicModuleTildeAlgebras.ModTilde r q πM evM).ι ≫
        evaluatePushforwardSection diagO hdiag0 evM)
    exact h

end HABook
