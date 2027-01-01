module

public import HASpec.Ch04.S07.S03.I003
import all HABook.Ch04.S07.S03.I001
import all HABook.Ch04.S07.S03.I002
import all HABook.Ch04.S07.S03.I013
import all HigherAlgebra.BarrBeck.EndomorphismMonad
import all HigherAlgebra.BarrBeck.SimplicialMonoidAction
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter2.FiberFinalSubcomplex
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter5.FactorizationHelpers
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all LeanFormalizations.Quasicategories.SimplicialSquareGluing
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import HigherToposTheory.Chapter6.UniversalArrows
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import HigherAlgebra.Limits.NerveSquares
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import all HigherAlgebra.BarrBeck.EnrichedStringFibration
import all HigherToposTheory.Chapter6.EssentialImageClosure
import all HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter4.OrdinaryNerveCones
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import HigherAlgebra.Limits.PosetConePoints
import all HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherAlgebra.Quasicategory.FiberEquivalences
import all HABook.Ch02.S03.S03.I023
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import all HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.MapsOverRestrictionFibers
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverPrecompositionFibers
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverTrivialFibrations
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import all HigherAlgebra.Quasicategory.MapsOverPrecompositionFibers
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import all HABook.Ch04.S02.S01.I007
import all HigherAlgebra.Operad.MonoidalEnvelope
import all HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FreeResolution
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherToposTheory.Chapter4.WeakExponentialLimit
import HigherAlgebra.Nerve.ReflectionRetraction
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Quasicategory.SectionRestriction
import all HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter6.SpacesHomotopyGroupsZero
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# HA 4.7.3.3

The existence clause requires a vertex of the left-module fiber over a monad,
whose image in the category of all left modules satisfies the classifying
condition of Definition 4.7.3.2. The recognition clause uses the same image.
Given its specified value at the module color, the remaining condition is
universality of the action extracted at the binary module operation.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (comp_lift fst lift snd)
open HigherAlgebra (FinitePointed)
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction cutTrue deltaObj inclPo0Fiber
  jPoFiber cutLMList inclTrue finRangeIco finRangeIco_singleton assoc_list_eq_singleton_of_inert inertPreimage_eq
  fixedTargetArrowEq fixedTargetArrowId
  fixedTargetArrowToId_source fixedTargetArrowToId_tgt isFinal_fixedTargetArrowFiber_iff
  isFinal_fixedTargetArrowId)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (adjacentIci adjacentIoi adjacentIntervals
  adjacentIntervals_projection diagonal diagonalChart diagonalChart_hom diagonal_of_proper
  isIso_adjacentIci isIso_adjacentIoi isPushout_nerveUpperSets cuts cutsApart_tail cutTrue_tail_iff
  leftAnodyne_cuts)
open HigherAlgebra.Quasicategory (exists_leftCone_extension isRelativeLimitDiagram_iff_of_leftAnodyneExtensions)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open HASpec.BarrBeck
open LeanFormalizations.Quasicategories (IsFinal nerveSubsetInclusion)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private abbrev moduleVertex {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌) : (LModFun C D : SSet.{u}) _⦋0⦌ :=
  (pullback.fst (restrictFun C D)
    (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
      (op ⦋0⦌) Gbar

private theorem isEndomorphismMonad_iff_classifying {C D : SSet.{u}} [C.Quasicategory]
    (G : D ⟶ C) {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
    (hG : (forgetFun C D).app (op ⦋0⦌) (moduleVertex Gbar) =
      SSet.functionSpaceVertexEquiv D C G) :
    IsEndomorphismMonad G (moduleVertex Gbar) ↔
      isClassifyingEndomorphism (actionPair (moduleVertex Gbar)).1
        (actionPair (moduleVertex Gbar)).2
        ((forgetFun C D).app (op ⦋0⦌) (moduleVertex Gbar)) (actionEdge (moduleVertex Gbar)) :=
  and_iff_right hG

private def counitAction {C D : SSet.{u}} {G : D ⟶ C} {F : C ⟶ D}
    (ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F)) :
    ((ihom D).obj C).Edge
      (((pre G).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv C C (F ≫ G)))
      (functionSpaceVertexEquiv D C G) :=
  castEdge (homotopyToEdge (ε.opCounit.h ≫ G) (G ≫ F ≫ G) G
    (by rw [← Category.assoc, ε.opCounit.h₀, Category.assoc])
    (by rw [← Category.assoc, ε.opCounit.h₁, Category.id_comp]))
    (functionSpaceVertexEquiv_pre G (F ≫ G)).symm rfl

private theorem counitAction_universal {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {G : D ⟶ C} {F : C ⟶ D}
    (ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F))
    (hε : letI : D.op.Quasicategory := quasicategory_op; ε.IsUnit) :
    IsUniversalArrowTo ((pre G).app C) (counitAction ε) := by
  intro z
  obtain ⟨U, rfl⟩ := (functionSpaceVertexEquiv C C).surjective z
  rw [universalArrowComparison, show edgePostcompose _ (counitAction ε) =
    LeanFormalizations.Quasicategories.rightMappingSpacePostcompose _ (counitAction ε) from rfl]
  exact HABook.adjunctionEndomorphismClassifying C D G F ε hε U

private theorem exists_universal_counitAction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {G : D ⟶ C} {F : C ⟶ D} (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit) :
    ∃ ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F),
      IsUniversalArrowTo ((pre G).app C) (counitAction ε) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hAdj := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).2 ⟨η, hη⟩
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  exact ⟨ε, counitAction_universal ε hε⟩

private theorem exists_final_degreeOne {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {G : D ⟶ C}
    {z : (arrowsInto ((pre G).app C) (functionSpaceVertexEquiv D C G)) _⦋0⦌}
    (hz : IsFinal _ z)
    (G₀ : (EndomorphismMonad.action C D).M0 _⦋0⦌)
    (hG₀ : (EndomorphismMonad.action C D).p0.app (op ⦋0⦌) G₀ =
      ComposableArrows.mk₀ (deltaObj 0))
    (hG : (EndomorphismMonad.action C D).m0ZeroVertex G₀ hG₀ =
      functionSpaceVertexEquiv D C G) :
    ∃ w : (strictFiber ((EndomorphismMonad.action C D).q_G G₀ hG₀)
        (nerveVertex (deltaObj 1))) _⦋0⦌, IsFinal _ w := by
  let A := EndomorphismMonad.action C D
  let : A.E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  let : A.M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  let x : A.M _⦋0⦌ := A.m0ZeroVertex G₀ hG₀
  let v : (fixedTargetArrowEq x : SSet.{u}) _⦋0⦌ :=
    ⟨fixedTargetArrowId x, (mem_fullSubcategory_obj_zero _ _).2
      ((isFinal_fixedTargetArrowFiber_iff x _).1 (isFinal_fixedTargetArrowId x))⟩
  have hv : (fixedTargetSource (SSet.const x)).app (op ⦋0⦌) v.1 = x := by
    have hh := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·)
      (fixedTargetArrowToId_source x (fixedTargetArrowId x))
    rw [← Category.assoc, fixedTargetArrowToId_tgt, SSet.const_comp,
      stdSimplex.δ_zero_eq_const, HigherAlgebra.BarrBeck.fixedTargetArrowEdge_target_comp] at hh
    have h := congrArg SSet.yonedaEquiv hh
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  change x = functionSpaceVertexEquiv D C G at hG
  have hAct : A.actAt ((fixedTargetSource (SSet.const x)).app (op ⦋0⦌) v.1) =
      (pre G).app C := by
    rw [hv, hG, EndomorphismMonad.actAt_eq_pre, Equiv.symm_apply_apply]
  have hPairs : ∃ z : (arrowsInto
      (A.actAt ((fixedTargetSource (SSet.const x)).app (op ⦋0⦌) v.1)) x) _⦋0⦌, IsFinal _ z := by
    rw [hAct, hG]
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hPairs
  let e := A.degreeOneIso G₀ hG₀
  have := quasicategory_arrowsInto
    (A.actAt ((fixedTargetSource (SSet.const x)).app (op ⦋0⦌) v.1)) x
  have := A.quasicategory_actionPullback x
  have hf := (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    (A.categoricalEquivalences_universalActionComparison x v) z).1 hz
  exact ⟨_, hf.map_iso e.symm⟩

section Strings

variable (A : SimplicialMonoidAction.{u})

private theorem strictStringDiagram_iff (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (n : DeltaOp.{u}) (F : nerve (PoFiber n) ⟶ A.M0) :
    (∃ x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌,
        A.strictStringDiagram G₀ hG₀ n x = F) ↔
      F ≫ A.p0 = nerveMap (jPoFiber n) ∧ A.IsEnrichedFiberDiagram n F ∧
        nerveMap (inclPo0Fiber n) ≫ F = SSet.const G₀ := by
  let e := A.strictFiberQGIso G₀ hG₀ n
  let N := nerve (PoFiber n)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have (K : SSet.{u}) : Epi (fst K (Δ[0] : SSet.{u})) :=
    epi_of_epi_fac (CartesianMonoidalCategory.lift_fst (𝟙 K) (stdSimplex.isTerminalObj₀.from K))
  have hc (x : (A.EnrichedStringFiber G₀ n) _⦋0⦌) :
      SSet.const x ≫ A.stringDiagram G₀ n = curry (fst N (Δ[0] : SSet.{u}) ≫ A.diagramOfString x) := by
    have h := A.diagramOfString_app (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) v
    have hv : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) v = x := by
      rw [SSet.const_app]
      change (A.EnrichedStringFiber G₀ n).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
      exact congrArg (fun f ↦ f x) ((A.EnrichedStringFiber G₀ n).map_id (op ⦋0⦌))
    rw [hv] at h
    apply uncurry_injective
    rw [uncurry_curry, h]
    have h₁ : fst N (Δ[0] : SSet.{u}) ≫ lift (𝟙 N) (SSet.const v) =
        𝟙 (N ⊗ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
          Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ((reassoc_of% h₁) _).symm
  constructor
  · rintro ⟨x, rfl⟩
    let z := e.hom.app (op ⦋0⦌) x
    change _ ≫ A.p0 = _ ∧ A.IsEnrichedFiberDiagram n (A.diagramOfString z) ∧ _
    obtain ⟨hp, hen, hd⟩ := (A.stringFamily_iff G₀ (fst N (Δ[0] : SSet.{u}) ≫
      A.diagramOfString z)).1 ⟨SSet.const z, hc z⟩
    rw [Category.assoc, cancel_epi] at hp
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← SSet.comp_const
      (fst (nerve (HigherAlgebra.BarrBeck.Po0Fiber n)) (Δ[0] : SSet.{u})) G₀, cancel_epi] at hd
    refine ⟨hp, ?_, hd⟩
    have h := hen v
    rwa [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at h
  · rintro ⟨hp, hen, hd⟩
    obtain ⟨g, hg⟩ := (A.stringFamily_iff G₀ (fst N (Δ[0] : SSet.{u}) ≫ F)).2
      ⟨by rw [Category.assoc, hp],
        fun y ↦ by rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]; exact hen,
        by rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hd, SSet.comp_const]⟩
    let z := g.app (op ⦋0⦌) v
    refine ⟨e.inv.app (op ⦋0⦌) z, ?_⟩
    have he : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id _) _
    change A.diagramOfString (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z)) = F
    rw [he, A.diagramOfString_app g v, hg, uncurry_curry,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

variable (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))

local notation "Q" => A.q_G G₀ hG₀
local notation "One" => strictFiber Q (nerveVertex (deltaObj 1))

private theorem strictStringDiagram_injective (n : DeltaOp.{u}) :
    Function.Injective (A.strictStringDiagram G₀ hG₀ n) := by
  have := A.mono_stringDiagram G₀ n
  have hs := (CategoryTheory.mono_iff_injective ((A.stringDiagram G₀ n).app (op ⦋0⦌))).1
    inferInstance
  have he := (ConcreteCategory.bijective_of_isIso
    ((A.strictFiberQGIso G₀ hG₀ n).hom.app (op ⦋0⦌))).1
  exact (functionSpaceVertexEquiv _ _).symm.injective.comp (hs.comp he)

variable [A.E.Quasicategory] [A.M.Quasicategory]

private theorem exists_final_degreeZero :
    ∃ x : (strictFiber Q (nerveVertex (deltaObj 0))) _⦋0⦌, IsFinal _ x := by
  let e := (A.strictFiberQGIso G₀ hG₀ (deltaObj 0)).trans (A.enrichedStringFiberZeroIso G₀ hG₀)
  exact ⟨e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
    A.isFinal_strictFiber_q_G_zero G₀ hG₀ _⟩

private theorem exists_final_strictFiber_of_intervalDiagram
    (y : One _⦋0⦌) (hy : IsFinal One y) (n : DeltaOp.{u})
    (F : nerve (PoFiber n) ⟶ A.M0) (hp : F ≫ A.p0 = nerveMap (jPoFiber n))
    (hen : A.IsEnrichedFiberDiagram n F) (hd : nerveMap (inclPo0Fiber n) ≫ F = SSet.const G₀)
    (hAdjacent : ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1),
      nerveMap (adjacentIntervals w hw).monotone.functor ≫ F =
        A.strictStringDiagram G₀ hG₀ (deltaObj 1) y) :
    ∃ x : (strictFiber Q (nerveVertex n)) _⦋0⦌, IsFinal _ x := by
  obtain ⟨x, hx⟩ := (strictStringDiagram_iff A G₀ hG₀ n F).2 ⟨hp, hen, hd⟩
  refine ⟨x, A.isFinal_strictFiber_q_G_of_adjacent G₀ hG₀ n x ?_⟩
  intro w hw z hz
  rw [hx, hAdjacent w hw] at hz
  rw [strictStringDiagram_injective A G₀ hG₀ _ hz]
  exact hy

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem exists_adjacentIntervalDiagram {n : DeltaOp.{u}} (y : One _⦋0⦌)
    (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1) :
    ∃ F : nerve ↥(Set.Ici w) ⟶ A.M0,
      F ≫ A.p0 = nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap Set.Ioi_subset_Ici_self ≫ F = SSet.const G₀ ∧
      nerveMap (adjacentIci w hw) ≫ F = A.strictStringDiagram G₀ hG₀ (deltaObj 1) y := by
  let t := A.strictStringDiagram G₀ hG₀ (deltaObj 1) y
  obtain ⟨ht, _, ht₀⟩ := (strictStringDiagram_iff A G₀ hG₀ (deltaObj 1) t).1 ⟨y, rfl⟩
  let e := nerveMap (adjacentIci w hw)
  let e₀ := nerveMap (adjacentIoi w hw)
  have : IsIso e := isIso_adjacentIci w hw
  have : IsIso e₀ := isIso_adjacentIoi w hw
  have he : e ≫ nerveSubsetInclusion (Set.Ici w) = nerveMap (adjacentIntervals w hw).monotone.functor :=
    nerve_hom_ext_of_vertices fun _ ↦ rfl
  have he₀ : e₀ ≫ nerveSubsetMap Set.Ioi_subset_Ici_self =
      nerveMap (inclPo0Fiber (deltaObj 1)) ≫ e := nerve_hom_ext_of_vertices fun _ ↦ rfl
  refine ⟨inv e ≫ t, ?_, ?_, ?_⟩
  · rw [Category.assoc, ht, ← adjacentIntervals_projection w hw, ← he,
      Category.assoc e, IsIso.inv_hom_id_assoc]
  · apply (cancel_epi e₀).1
    rw [← Category.assoc, he₀, Category.assoc, IsIso.hom_inv_id_assoc, ht₀, SSet.comp_const]
  · change e ≫ inv e ≫ t = t
    exact IsIso.hom_inv_id_assoc e t

private def shortIntervals (n : DeltaOp.{u}) : Set (PoFiber n) :=
  {w | w.hi.val ≤ w.lo.val + 1}

private theorem shortIntervals_upper (n : DeltaOp.{u}) : IsUpperSet (shortIntervals n) := by
  intro v w h hv
  obtain ⟨hl, hr⟩ := h
  change v.lo.val ≤ w.lo.val at hl
  change w.hi.val ≤ v.hi.val at hr
  change v.hi.val ≤ v.lo.val + 1 at hv
  change w.hi.val ≤ w.lo.val + 1
  omega

private theorem diagonal_subset_shortIntervals (n : DeltaOp.{u}) :
    diagonal n ⊆ shortIntervals n := by
  intro w hw
  change w.lo = w.hi at hw
  change w.hi.val ≤ w.lo.val + 1
  rw [hw]
  exact Nat.le_succ _

private abbrev adjacentInSubset {n : DeltaOp.{u}} {S : Set (PoFiber n)}
    (hS : IsUpperSet S) (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1) (hmem : w ∈ S) :
    nerve (PoFiber (deltaObj 1)) ⟶ nerve S :=
  nerveMap (adjacentIci w hw) ≫ nerveSubsetMap (fun _ hv ↦ hS hv hmem : Set.Ici w ⊆ S)

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem exists_shortIntervalDiagram (n : DeltaOp.{u}) (y : One _⦋0⦌) :
    ∃ F : nerve (shortIntervals n) ⟶ A.M0,
      F ≫ A.p0 = nerveSubsetInclusion (shortIntervals n) ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap (diagonal_subset_shortIntervals n) ≫ F = SSet.const G₀ ∧
      ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1),
        adjacentInSubset (shortIntervals_upper n) w hw (le_of_eq hw) ≫ F =
          A.strictStringDiagram G₀ hG₀ (deltaObj 1) y := by
  let D := diagonal n
  let T := shortIntervals n
  let t := A.strictStringDiagram G₀ hG₀ (deltaObj 1) y
  have : Finite (PoFiber n) := Finite.of_injective
    (fun x ↦ (x.lo, x.hi)) fun ⟨a, b, _⟩ ⟨c, d, _⟩ h ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  have hD : IsUpperSet D := by
    intro v w ⟨hl, hr⟩ hv
    change v.lo = v.hi at hv
    exact le_antisymm w.le (hr.trans (hv.symm.le.trans hl))
  have hpD : (SSet.const G₀ : nerve D ⟶ A.M0) ≫ A.p0 =
      nerveSubsetInclusion D ≫ nerveMap (jPoFiber n) := by
    apply (cancel_epi (diagonalChart n).hom).1
    rw [SSet.const_comp, SSet.comp_const, ← Category.assoc, diagonalChart_hom,
      nerveMap_comp_nerveMap]
    exact A.constFiber0Map_over G₀ hG₀ n
  let K : Set (Set (PoFiber n)) := {S | ∃ (hS : IsUpperSet S) (hDS : D ⊆ S),
    S ⊆ T ∧ ∃ F : nerve S ⟶ A.M0,
      F ≫ A.p0 = nerveSubsetInclusion S ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap hDS ≫ F = SSet.const G₀ ∧
      ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1) (hmem : w ∈ S),
        adjacentInSubset hS w hw hmem ≫ F = t}
  have hK : K.Nonempty := ⟨D, hD, Set.Subset.rfl, diagonal_subset_shortIntervals n,
    SSet.const G₀, hpD, SSet.comp_const _ _, fun w hw hm ↦ by
      change w.lo = w.hi at hm
      have hv := congrArg Fin.val hm
      omega⟩
  obtain ⟨S, ⟨hS, hDS, hST, F, hp, hd, hadj⟩, hmax⟩ :=
    (Set.toFinite K).exists_maximal hK
  suffices he : S = T by
    subst S
    exact ⟨F, hp, hd, fun w hw ↦ hadj w hw (le_of_eq hw)⟩
  by_contra he
  have hdiff : (T \ S).Nonempty := by
    by_contra h
    exact he (Set.Subset.antisymm hST fun w hw ↦ by
      by_contra hmem
      exact h ⟨w, hw, hmem⟩)
  obtain ⟨w, hwT, hwS⟩ := hdiff
  have hw : w.hi.val = w.lo.val + 1 := by
    have hne : w.lo ≠ w.hi := fun h ↦ hwS (hDS h)
    have hlt : w.lo.val < w.hi.val := lt_of_le_of_ne w.le (fun h ↦ hne (Fin.ext h))
    change w.hi.val ≤ w.lo.val + 1 at hwT
    omega
  have hI : Set.Ioi w ⊆ S := (diagonal_of_proper hw).trans hDS
  have hInt : Set.Ioi w = S ∩ Set.Ici w := by
    ext v
    exact ⟨fun h ↦ ⟨hI h, Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp h))⟩, fun h ↦
      Set.mem_Ioi.mpr (lt_of_le_of_ne (Set.mem_Ici.mp h.2)
        (fun eq : w = v ↦ hwS (eq.symm ▸ h.1)))⟩
  obtain ⟨L, hLp, hL₀, hLa⟩ := exists_adjacentIntervalDiagram A G₀ hG₀ y w hw
  let U := S ∪ Set.Ici w
  let l : nerve S ⟶ nerve U := nerveSubsetMap Set.subset_union_left
  let r : nerve ↥(Set.Ici w) ⟶ nerve U := nerveSubsetMap Set.subset_union_right
  have sq : IsPushout (nerveSubsetMap hI) (nerveSubsetMap Set.Ioi_subset_Ici_self) l r :=
    isPushout_nerveUpperSets hS (IsUpperSet.Ici w) hInt rfl _ _ _ _
  have hglue : nerveSubsetMap hI ≫ F = nerveSubsetMap Set.Ioi_subset_Ici_self ≫ L := by
    rw [hL₀, ← nerveSubsetMap_comp (diagonal_of_proper hw) hDS, Category.assoc, hd,
      SSet.comp_const]
  let R := sq.desc F L hglue
  have hRF : l ≫ R = F := sq.inl_desc F L hglue
  have hRL : r ≫ R = L := sq.inr_desc F L hglue
  let hU := hS.union (IsUpperSet.Ici w)
  have hUK : U ∈ K := by
    refine ⟨hU, hDS.trans Set.subset_union_left,
      Set.union_subset hST (fun v hv ↦ shortIntervals_upper n hv hwT), R, ?_, ?_, ?_⟩
    · apply sq.hom_ext
      · rw [← Category.assoc l, hRF, hp]
        exact (nerveSubsetMap_nerveSubsetInclusion_assoc _ _).symm
      · rw [← Category.assoc r, hRL, hLp]
        exact (nerveSubsetMap_nerveSubsetInclusion_assoc _ _).symm
    · rw [← nerveSubsetMap_comp hDS Set.subset_union_left, Category.assoc]
      exact (congrArg (nerveSubsetMap hDS ≫ ·) hRF).trans hd
    · intro v hv hvU
      by_cases hvS : v ∈ S
      · have hle : Set.Ici v ⊆ S := fun _ h ↦ hS h hvS
        change (nerveMap (adjacentIci v hv) ≫ nerveSubsetMap (hle.trans Set.subset_union_left)) ≫ R = t
        rw [← nerveSubsetMap_comp hle Set.subset_union_left, Category.assoc, Category.assoc]
        exact (congrArg (adjacentInSubset hS v hv hvS ≫ ·) hRF).trans (hadj v hv hvS)
      · have hle : w ≤ v := hvU.resolve_left hvS
        have h : v = w := by
          have hl := hle.1
          have hr := hle.2
          change w.lo.val ≤ v.lo.val at hl
          change v.hi.val ≤ w.hi.val at hr
          have hlo : v.lo = w.lo := Fin.ext (by omega)
          have hhi : v.hi = w.hi := Fin.ext (by omega)
          apply le_antisymm _ hle
          change v.lo ≤ w.lo ∧ w.hi ≤ v.hi
          exact ⟨hlo.le, hhi.ge⟩
        subst v
        change (nerveMap (adjacentIci w hv) ≫ r) ≫ R = t
        rw [Category.assoc, hRL]
        exact hLa
  exact hwS ((hmax hUK Set.subset_union_left) (Or.inr (Set.mem_Ici.mpr le_rfl)))

/-- A section through the chosen degree-one vertex whose values are all fiber-final. -/
private theorem exists_fiberFinalSection (y : One _⦋0⦌) (hy : IsFinal One y)
    (h : ∀ n : DeltaOp.{u}, ∃ x : (strictFiber Q (nerveVertex n)) _⦋0⦌, IsFinal _ x) :
    ∃ s : nerve DeltaOp.{u} ⟶ A.EndOpG G₀ hG₀,
      s ≫ Q = 𝟙 _ ∧ (∀ n : DeltaOp.{u}, IsFiberFinal Q (s.app (op ⦋0⦌) (nerveVertex n))) ∧
      s.app (op ⦋0⦌) (nerveVertex (deltaObj 1)) =
        (pullback.fst Q (SSet.const (nerveVertex (deltaObj 1)))).app (op ⦋0⦌) y := by
  let q := Q
  let b := nerveVertex (deltaObj 1)
  let p := fiberFinalProjection q
  have hq := A.isCocartesianFibration_q_G G₀ hG₀
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hp : trivialKanFibrations p := hq.trivialKanFibrations_fiberFinalProjection fun z ↦ by
    obtain ⟨n, rfl⟩ : ∃ n : DeltaOp.{u}, nerveVertex n = z := ⟨z.obj 0, ComposableArrows.ext₀ rfl⟩
    obtain ⟨x, hx⟩ := h n
    have : (strictFiber q (nerveVertex n)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd q (SSet.const (nerveVertex n)))
    exact ⟨x, (SimplicialMap.isHFinal_iff_isFinal x).2 hx⟩
  let x := (pullback.fst q (SSet.const b)).app (op ⦋0⦌) y
  have hx : q.app (op ⦋0⦌) x = b := by
    refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q)
      (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _))) _) y).trans ?_
    change ((SSet.const b : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
      ((pullback.snd q (SSet.const b)).app (op ⦋0⦌) y)) = b
    rw [SSet.const_app, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hxy : strictFiberVertex q x hx = y := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let v : (fiberFinalSubcomplex q : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_fiberFinalSubcomplex_zero q x).2 ((isFiberFinal_iff q hx).2 (hxy.symm ▸ hy))⟩
  let j : (Δ[0] : SSet.{u}) ⟶ nerve DeltaOp := SSet.const b
  have : Mono j := stdSimplex.isTerminalObj₀.mono_from j
  have sq : CommSq (SSet.const v) j p (𝟙 _) := ⟨by
    rw [SSet.const_comp, Category.comp_id]
    exact congrArg SSet.const hx⟩
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rwa [SSet.rlp_monomorphisms]
  have hLift : sq.HasLift := (hp' j (inferInstanceAs (Mono j))).sq_hasLift sq
  refine ⟨sq.lift ≫ (fiberFinalSubcomplex q).ι, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    exact sq.fac_right
  · intro n
    exact (mem_fiberFinalSubcomplex_zero q _).1
      (sq.lift.app (op ⦋0⦌) (nerveVertex n)).property
  · have hv := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
    exact congrArg Subtype.val hv

end Strings

private theorem exists_intervalDiagram_from_cutCone (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory] {n : DeltaOp.{u}}
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val)
    (g : nerve ↥(Set.Ioi w) ⟶ A.M0)
    (hg : g ≫ A.p0 = nerveSubsetInclusion (Set.Ioi w) ≫ nerveMap (jPoFiber n))
    (e : simplicialLeftCone (nerve ↥(Set.Ioi w)) ≅ nerve ↥(Set.Ici w))
    (he : simplicialLeftConeDiagram.app _ ≫ e.hom = nerveSubsetMap Set.Ioi_subset_Ici_self)
    (a : simplicialLeftCone (nerve CospanPoset.{u}) ⟶ A.M0)
    (ha : simplicialLeftConeDiagram.app _ ≫ a = nerveMap (cuts w hw).monotone.functor ≫ g)
    (ha₀ : a ≫ A.p0 = simplicialLeftConeFunctor.map (nerveMap (cuts w hw).monotone.functor) ≫
      e.hom ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n))
    (haLim : IsRelativeLimitDiagram A.p0 a) :
    ∃ F : nerve ↥(Set.Ici w) ⟶ A.M0,
      F ≫ A.p0 = nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap Set.Ioi_subset_Ici_self ≫ F = g ∧
      simplicialLeftConeFunctor.map (nerveMap (cuts w hw).monotone.functor) ≫ e.hom ≫ F = a ∧
      IsRelativeLimitDiagram A.p0 (e.hom ≫ F) := by
  have : InnerFibration A.p0 :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_p0).1
  have := A.quasicategory_M0
  let p := e.hom ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n)
  obtain ⟨c, hc, hc', hcp⟩ := exists_leftCone_extension A.p0 (leftAnodyne_cuts w hw) a g p
    ha ha₀ (by
      change _ = (simplicialLeftConeDiagram.app (nerve ↥(Set.Ioi w))) ≫
        e.hom ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n)
      rw [hg, ← Category.assoc, he, nerveSubsetMap_nerveSubsetInclusion_assoc])
  have hf : e.hom ≫ e.inv ≫ c = c := e.hom_inv_id_assoc c
  refine ⟨e.inv ≫ c, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hcp, show p = _ from rfl, e.inv_hom_id_assoc]
  · rw [← he, Category.assoc, hf]
    exact hc'
  · rw [hf, hc]
  · rw [hf, isRelativeLimitDiagram_iff_of_leftAnodyneExtensions A.p0
      (leftAnodyne_cuts w hw), hc]
    exact haLim


section RelativeNerveCorners

open HigherToposTheory.RelativeNerve
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveTriangle δ_comp_nerveTriangle)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (glue
  horizontal0_glue horizontal1_glue vertical0_glue vertical1_glue)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareLeftEdge squareBottomEdge squareRightEdge)

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

private theorem relativeSimplexValue_eq_map_eqToHom {i j : I} (h : i = j) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ F.obj i) (g : (Δ[n] : SSet.{u}) ⟶ F.obj j) :
    f ≫ F.map (eqToHom h) = g ↔ HEq f g := by
  subst j
  rw [eqToHom_refl, F.map_id, Category.comp_id]
  exact heq_iff_eq.symm

private theorem exists_relativeSimplex_append {n : ℕ}
    (s : ComposableArrows I (n + 1)) (x : RelativeNerve.Simplex F n)
    (hx : x.base = (nerve I).map (previousFace n).op s)
    (z : (Δ[n+1] : SSet.{u}) ⟶ F.obj (s.obj (Fin.last (n + 1))))
    (hz : stdSimplex.δ (Fin.last (n + 1)) ≫ z =
      x.value (Fin.last n) ≫ F.map
        (eqToHom (congrArg (fun t : ComposableArrows I n ↦ t.obj (Fin.last n)) hx) ≫
          s.map (homOfLE (Fin.le_last ((Fin.last n).castSucc))))) :
    ∃ y : RelativeNerve.Simplex F (n + 1), y.base = s ∧
      y.restrict (SimplexCategory.δ (Fin.last (n + 1))) = x ∧
      HEq (y.value (Fin.last (n + 1))) z := by
  have hz' : SSet.stdSimplex.map (previousFace n) ≫ z = _ :=
    (congrArg (fun f : ⦋n⦌ ⟶ ⦋n+1⦌ ↦ SSet.stdSimplex.map f ≫ z) (previousFace_eq_δ n)).trans hz
  rw [← previousFace_eq_δ]
  exact ⟨x.append s hx z hz', Simplex.append_base s x hx z hz',
    Simplex.append_previousFace s x hx z hz', Simplex.append_lastValue s x hx z hz'⟩

private theorem relativeSimplex_face_lastValue {n : ℕ}
    (y : RelativeNerve.Simplex F (n + 1)) (j : Fin (n + 2))
    (hj : j ≠ Fin.last (n + 1)) {i : I}
    (z : (Δ[n+1] : SSet.{u}) ⟶ F.obj i)
    (hc : y.base.obj (Fin.last (n + 1)) = i)
    (hz : HEq (y.value (Fin.last (n + 1))) z) :
    HEq ((y.restrict (SimplexCategory.δ j)).value (Fin.last n)) (stdSimplex.δ j ≫ z) := by
  let d := SimplexCategory.δ j
  have hlast : d.toOrderHom (Fin.last n) = Fin.last (n + 1) := δ_preserves_last j hj
  have eqFace : stdSimplex.δ j ≫ y.value (Fin.last (n + 1)) =
      (y.restrict d).value (Fin.last n) ≫
        F.map (y.base.map (homOfLE (Fin.le_last (d.toOrderHom (Fin.last n))))) := by
    change SSet.stdSimplex.map d ≫ y.value (Fin.last (n + 1)) =
      (SSet.stdSimplex.map (prefixRestriction d (Fin.last n)) ≫
        y.value (d.toOrderHom (Fin.last n))) ≫
        F.map (y.base.map (homOfLE (Fin.le_last (d.toOrderHom (Fin.last n)))))
    rw [Category.assoc, ← y.compatible (Fin.le_last (d.toOrderHom (Fin.last n))),
      ← Category.assoc, ← SSet.stdSimplex.map_comp, prefixRestriction_last]
  have map_last (k : Fin (n + 2)) (hk : k = Fin.last (n + 1)) :
      y.base.map (homOfLE (Fin.le_last k)) = eqToHom (congrArg y.base.obj hk) := by
    subst k
    exact y.base.map_id _
  rw [map_last _ hlast] at eqFace
  have castFace := (relativeSimplexValue_eq_map_eqToHom (congrArg y.base.obj hlast)
    ((y.restrict d).value (Fin.last n)) (stdSimplex.δ j ≫ y.value (Fin.last (n + 1)))).1 eqFace.symm
  subst i
  exact castFace.trans (heq_of_eq (congrArg (stdSimplex.δ j ≫ ·) (eq_of_heq hz)))

private theorem relativeEdge_eq {x y : (Δ[1] : SSet.{u}) ⟶ relativeNerve F}
    (hbase : x ≫ relativeNerveProjection F = y ≫ relativeNerveProjection F)
    (hsource : stdSimplex.δ 1 ≫ x = stdSimplex.δ 1 ≫ y)
    (hvalue : HEq (edgeTargetValue x) (edgeTargetValue y)) : x = y := by
  apply SSet.yonedaEquiv.injective
  apply Simplex.ext_previousFace
  · exact congrArg SSet.yonedaEquiv hbase
  · have h := congrArg SSet.yonedaEquiv hsource
    rw [previousFace_eq_δ]
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  · exact hvalue

private theorem edgeTargetValue_endpoints {a b : I} (f : a ⟶ b)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F)
    (he : e ≫ relativeNerveProjection F = nerveEdge f)
    (x : (Δ[0] : SSet.{u}) ⟶ F.obj a) (y : (Δ[0] : SSet.{u}) ⟶ F.obj b)
    (hx : stdSimplex.δ 1 ≫ e = x ≫ relativeNerveFiberInclusion F a)
    (hy : stdSimplex.δ 0 ≫ e = y ≫ relativeNerveFiberInclusion F b) :
    ∃ u : (Δ[1] : SSet.{u}) ⟶ F.obj b, HEq (edgeTargetValue e) u ∧
      stdSimplex.δ 1 ≫ u = x ≫ F.map f ∧ stdSimplex.δ 0 ≫ u = y := by
  let s : RelativeNerve.Simplex F 1 := SSet.yonedaEquiv e
  have hs : s.base = ComposableArrows.mk₁ f := by
    dsimp only [s]
    rw [← projection_comp, he, nerveEdge]
    exact (SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _
  let hb : s.base.obj 1 = b := congrArg (fun k : ComposableArrows I 1 ↦ k.obj 1) hs
  let ha : s.base.obj 0 = a := congrArg (fun k : ComposableArrows I 1 ↦ k.obj 0) hs
  let u := s.value 1 ≫ F.map (eqToHom hb)
  have hv : HEq (edgeTargetValue e) u :=
    (relativeSimplexValue_eq_map_eqToHom hb _ _).1 rfl
  refine ⟨u, hv, ?_, ?_⟩
  · have h₀ := congrArg SSet.yonedaEquiv hx
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h₀
    change s.restrict (SimplexCategory.δ 1) =
      constantBaseSimplex F a ⦋0⦌ (SSet.yonedaEquiv x) at h₀
    have hvl := Simplex.value_heq h₀ 0
    rw [← show previousFace 0 = SimplexCategory.δ 1 from previousFace_eq_δ 0,
      Simplex.previousFace_value] at hvl
    have hc : (constantBaseSimplex F a ⦋0⦌ (SSet.yonedaEquiv x)).value 0 = x :=
      (lastValue_constantBaseSimplex F a ⦋0⦌ _).trans (Equiv.symm_apply_apply _ _)
    have h₀' : s.value 0 ≫ F.map (eqToHom ha) = x :=
      (relativeSimplexValue_eq_map_eqToHom ha _ _).2 (hvl.trans (heq_of_eq hc))
    have hmor : s.base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb =
        eqToHom ha ≫ f := by
      have aux (q : ComposableArrows I 1) (h : q = ComposableArrows.mk₁ f) :
          q.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
              eqToHom (congrArg (fun k : ComposableArrows I 1 ↦ k.obj 1) h) =
            eqToHom (congrArg (fun k : ComposableArrows I 1 ↦ k.obj 0) h) ≫ f := by
        subst q
        change f ≫ 𝟙 b = 𝟙 a ≫ f
        rw [Category.id_comp, Category.comp_id]
      exact aux s.base hs
    have hδ : stdSimplex.{u}.δ 1 = SSet.stdSimplex.map (previousFace 0) :=
      congrArg SSet.stdSimplex.map (previousFace_eq_δ 0).symm
    rw [hδ]
    dsimp only [u]
    rw [← Category.assoc, s.compatible (show (0 : Fin 2) ≤ 1 by decide),
      Category.assoc, ← F.map_comp, hmor, F.map_comp, ← Category.assoc, h₀']
  · have h₁ := congrArg SSet.yonedaEquiv hy
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h₁
    change s.restrict (SimplexCategory.δ 0) =
      constantBaseSimplex F b ⦋0⦌ (SSet.yonedaEquiv y) at h₁
    have hv₁ := Simplex.value_heq h₁ 0
    have hc : (constantBaseSimplex F b ⦋0⦌ (SSet.yonedaEquiv y)).value 0 = y :=
      (lastValue_constantBaseSimplex F b ⦋0⦌ _).trans (Equiv.symm_apply_apply _ _)
    exact eq_of_heq ((relativeSimplex_face_lastValue s 0 (by decide) u hb hv).symm.trans
      (hv₁.trans (heq_of_eq hc)))


private theorem exists_relativeEdge {a b : I} (f : a ⟶ b)
    (x : (Δ[0] : SSet.{u}) ⟶ F.obj a) (y : (Δ[0] : SSet.{u}) ⟶ F.obj b)
    (u : (Δ[1] : SSet.{u}) ⟶ F.obj b)
    (hx : stdSimplex.δ 1 ≫ u = x ≫ F.map f)
    (hy : stdSimplex.δ 0 ≫ u = y) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F, e ≫ relativeNerveProjection F = nerveEdge f ∧
      stdSimplex.δ 1 ≫ e = x ≫ relativeNerveFiberInclusion F a ∧
      stdSimplex.δ 0 ≫ e = y ≫ relativeNerveFiberInclusion F b ∧
      HEq (edgeTargetValue e) u := by
  let s := ComposableArrows.mk₁ f
  let v := constantBaseSimplex F a ⦋0⦌ (SSet.yonedaEquiv x)
  have hv : v.base = (nerve I).map (previousFace 0).op s := ComposableArrows.ext₀ rfl
  obtain ⟨w, hbase, hsrc, htgt⟩ := exists_relativeSimplex_append s v hv u (by
    change stdSimplex.δ 1 ≫ u =
      v.value (Fin.last 0) ≫ F.map (eqToHom rfl ≫ f)
    rw [eqToHom_refl, Category.id_comp, lastValue_constantBaseSimplex, Equiv.symm_apply_apply, hx])
  let e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F := SSet.yonedaEquiv.symm w
  have he : SSet.yonedaEquiv e = w := SSet.yonedaEquiv.apply_symm_apply _
  have hb : w.base.obj (Fin.last 1) = b :=
    congrArg (fun c : ComposableArrows I 1 ↦ c.obj (Fin.last 1)) hbase
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [projection_comp, he, nerveEdge]
    exact hbase.trans ((SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _).symm
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_comp]
    exact hsrc
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_comp]
    change w.restrict (SimplexCategory.δ 0) = constantBaseSimplex F b ⦋0⦌ (SSet.yonedaEquiv y)
    apply Simplex.ext_value (ComposableArrows.ext₀ hb)
    intro j
    have h0 : j = Fin.last 0 := Fin.eq_zero j
    subst j
    rw [lastValue_constantBaseSimplex, Equiv.symm_apply_apply]
    exact (relativeSimplex_face_lastValue w 0 (by decide) u hb htgt).trans (heq_of_eq hy)
  · change HEq ((SSet.yonedaEquiv e).value 1) u
    rw [he]
    exact htgt


private theorem exists_relativeTriangle {a b c : I} (f : a ⟶ b) (g : b ⟶ c)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F) (he : e ≫ relativeNerveProjection F = nerveEdge f)
    (v : (Δ[1] : SSet.{u}) ⟶ F.obj b) (hv : HEq (edgeTargetValue e) v)
    (z : (Δ[2] : SSet.{u}) ⟶ F.obj c) (hz : stdSimplex.δ 2 ≫ z = v ≫ F.map g) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve F,
      σ ≫ relativeNerveProjection F = nerveTriangle f g ∧ stdSimplex.δ 2 ≫ σ = e ∧
        HEq (edgeTargetValue (stdSimplex.δ 0 ≫ σ)) (stdSimplex.δ 0 ≫ z) ∧
        HEq (edgeTargetValue (stdSimplex.δ 1 ≫ σ)) (stdSimplex.δ 1 ≫ z) := by
  let s := ComposableArrows.mk₂ f g
  let x : RelativeNerve.Simplex F 1 := SSet.yonedaEquiv e
  have hx₀ : x.base = ComposableArrows.mk₁ f := by
    dsimp only [x]
    rw [← projection_comp, he, nerveEdge]
    exact (SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _
  have hx₁ : ComposableArrows.mk₁ f = (nerve I).map (previousFace 1).op s := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hx := hx₀.trans hx₁
  have hc : stdSimplex.δ (Fin.last 2) ≫ z = x.value (Fin.last 1) ≫ F.map
      (eqToHom (congrArg (fun t : ComposableArrows I 1 ↦ t.obj (Fin.last 1)) hx) ≫
        s.map (homOfLE (Fin.le_last ((Fin.last 1).castSucc)))) := by
    change stdSimplex.δ 2 ≫ z = x.value 1 ≫ F.map (eqToHom
      (congrArg (fun t : ComposableArrows I 1 ↦ t.obj 1) hx) ≫ g)
    rw [hz, F.map_comp, ← Category.assoc]
    exact congrArg (· ≫ F.map g) ((relativeSimplexValue_eq_map_eqToHom
      (congrArg (fun t : ComposableArrows I 1 ↦ t.obj 1) hx) _ _).2 hv).symm
  obtain ⟨y, hy, hy₂, hyz⟩ := exists_relativeSimplex_append s x hx z hc
  let σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve F := SSet.yonedaEquiv.symm y
  have hσ : SSet.yonedaEquiv σ = y := SSet.yonedaEquiv.apply_symm_apply _
  have hc' : y.base.obj (Fin.last 2) = c :=
    congrArg (fun t : ComposableArrows I 2 ↦ t.obj (Fin.last 2)) hy
  have hface (j : Fin 3) (hj : j ≠ Fin.last 2) :
      HEq (edgeTargetValue (stdSimplex.δ j ≫ σ)) (stdSimplex.δ j ≫ z) := by
    rw [edgeTargetValue, stdSimplex.yonedaEquiv_δ_comp, hσ]
    exact relativeSimplex_face_lastValue y j hj z hc' hyz
  refine ⟨σ, ?_, ?_, hface 0 (by decide), hface 1 (by decide)⟩
  · apply SSet.yonedaEquiv.injective
    rw [projection_comp, hσ, nerveTriangle]
    exact hy.trans ((SSet.yonedaEquiv (X := nerve I) (n := ⦋2⦌)).apply_symm_apply _).symm
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, hσ]
    exact hy₂


private theorem exists_relativeSquare_of_triangles {a b c d : I}
    {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d} (hsq : f ≫ r = t ≫ k)
    (L T R K : (Δ[1] : SSet.{u}) ⟶ relativeNerve F)
    (hlbase : L ≫ relativeNerveProjection F = nerveEdge f)
    (htbase : T ≫ relativeNerveProjection F = nerveEdge t)
    (hrbase : R ≫ relativeNerveProjection F = nerveEdge r)
    (hkbase : K ≫ relativeNerveProjection F = nerveEdge k)
    (ht₀ : stdSimplex.δ 1 ≫ T = stdSimplex.δ 1 ≫ L)
    (hk₀ : stdSimplex.δ 1 ≫ K = stdSimplex.δ 0 ≫ T)
    (hr₀ : stdSimplex.δ 1 ≫ R = stdSimplex.δ 0 ≫ L)
    (L₁ : (Δ[1] : SSet.{u}) ⟶ F.obj b)
    (T₁ : (Δ[1] : SSet.{u}) ⟶ F.obj c)
    (R₁ K₁ : (Δ[1] : SSet.{u}) ⟶ F.obj d)
    (hl : HEq (edgeTargetValue L) L₁) (ht : HEq (edgeTargetValue T) T₁)
    (hr : HEq (edgeTargetValue R) R₁) (hk : HEq (edgeTargetValue K) K₁)
    (ℓ τ : (Δ[2] : SSet.{u}) ⟶ F.obj d)
    (hℓ₂ : stdSimplex.δ 2 ≫ ℓ = L₁ ≫ F.map r)
    (hτ₂ : stdSimplex.δ 2 ≫ τ = T₁ ≫ F.map k)
    (hℓ₀ : stdSimplex.δ 0 ≫ ℓ = R₁) (hτ₀ : stdSimplex.δ 0 ≫ τ = K₁)
    (hdiag : stdSimplex.δ 1 ≫ τ = stdSimplex.δ 1 ≫ ℓ) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ relativeNerve F,
      squareTopEdge σ = T ∧ squareLeftEdge σ = L ∧ squareBottomEdge σ = R ∧ squareRightEdge σ = K := by
  obtain ⟨l, hlp, hl₂, hl₀, hld⟩ := exists_relativeTriangle f r L hlbase L₁ hl ℓ hℓ₂
  obtain ⟨u, hup, hu₂, hu₀, hud⟩ := exists_relativeTriangle t k T htbase T₁ ht τ hτ₂
  have source_next (σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve F) :
      stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ = stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
  have source_long (σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve F) :
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))
  have hR : stdSimplex.δ 0 ≫ l = R := by
    apply relativeEdge_eq
    · rw [Category.assoc, hlp, (δ_comp_nerveTriangle f r).2.1, hrbase]
    · rw [source_next, hl₂, hr₀]
    · exact hl₀.trans ((heq_of_eq hℓ₀).trans hr.symm)
  have hK : stdSimplex.δ 0 ≫ u = K := by
    apply relativeEdge_eq
    · rw [Category.assoc, hup, (δ_comp_nerveTriangle t k).2.1, hkbase]
    · rw [source_next, hu₂, hk₀]
    · exact hu₀.trans ((heq_of_eq hτ₀).trans hk.symm)
  have hd : stdSimplex.δ 1 ≫ u = stdSimplex.δ 1 ≫ l := by
    apply relativeEdge_eq
    · rw [Category.assoc, Category.assoc, hup, hlp, (δ_comp_nerveTriangle f r).2.2,
        (δ_comp_nerveTriangle t k).2.2, hsq]
    · rw [source_long, source_long, hu₂, hl₂, ht₀]
    · exact hud.trans ((heq_of_eq hdiag).trans hld.symm)
  exact ⟨glue u l hd, (horizontal0_glue u l hd).trans hu₂,
    (vertical0_glue u l hd).trans hl₂, (horizontal1_glue u l hd).trans hR,
    (vertical1_glue u l hd).trans hK⟩

end RelativeNerveCorners

section IntervalCoordinates

open HigherAlgebra.BarrBeck (cutFalse cutDropMod cutGap cutGap_eq_some_iff)

variable (A : SimplicialMonoidAction.{u})

private theorem fiberMap_inert_coordinate {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (f : X ⟶ Y)
    (hf : FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map f))
    (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin Y.base.arity))
    (hij : (HigherAlgebra.BarrBeck.lmForget.map f).toFun (some i) = some j)
    (d : SimplexCategoryᵒᵖ) (x : (A.fiberObj X).obj d) :
    ((A.functor.map f).app d x).1 j = x.1 i := by
  have h₁ := assoc_list_eq_singleton_of_inert f.1 hf j
  have h₂ := inertPreimage_eq hf hij
  change (((f.1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d))) = _
  rw [h₁, h₂]
  change A.combine (x.1 i) (Sum.inl (A.one d)) = x.1 i
  cases x.1 i with
  | inl g => exact congrArg Sum.inl (A.mul_one g)
  | inr m => rfl

private def firstSlot (X : HigherAlgebra.BarrBeck.LMObj.{u}) (hX : 0 < X.base.arity) : ULift.{u} (Fin X.base.arity) :=
  ⟨⟨0, hX⟩⟩

private def nextSlot {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (j : ULift.{u} (Fin Y.base.arity)) : ULift.{u} (Fin X.base.arity) :=
  ⟨⟨j.down.val + 1, by have := j.down.isLt; omega⟩⟩

private def prependCoordinate {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (d : SimplexCategoryᵒᵖ) (x : (A.E ⊗ A.fiberObj Y).obj d)
    (i : ULift.{u} (Fin X.base.arity)) : A.E.obj d ⊕ A.M.obj d :=
  if hi : i.down.val = 0 then Sum.inl x.1 else
    x.2.1 ⟨⟨i.down.val - 1, by have := i.down.isLt; omega⟩⟩

private def prependFiber {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (hzero : X.isModule (firstSlot X (by omega)) = false)
    (hshift : ∀ j, X.isModule (nextSlot hlen j) = Y.isModule j) :
    A.E ⊗ A.fiberObj Y ⟶ A.fiberObj X where
  app d := ↾fun x ↦
    ⟨prependCoordinate A hlen d x, fun i ↦ by
      unfold prependCoordinate
      split
      · rename_i hi
        have he : i = firstSlot X (by omega) := ULift.down_injective (Fin.ext hi)
        rw [he, hzero]
        rfl
      · rename_i hi
        let j : ULift.{u} (Fin Y.base.arity) := ⟨⟨i.down.val - 1, by have := i.down.isLt; omega⟩⟩
        have he : i = nextSlot hlen j := ULift.down_injective (Fin.ext (by
          change i.down.val = (i.down.val - 1) + 1
          omega))
        exact (x.2.2 j).trans ((congrArg X.isModule he).trans (hshift j)).symm⟩
  naturality d d' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    change prependCoordinate A hlen d' (A.E.map θ x.1, (A.fiberObj Y).map θ x.2) i =
      Sum.map (A.E.map θ) (A.M.map θ) (prependCoordinate A hlen d x i)
    unfold prependCoordinate
    split_ifs <;> rfl

private def headFiber (X : HigherAlgebra.BarrBeck.LMObj.{u}) (hX : 0 < X.base.arity)
    (hcolor : X.isModule (firstSlot X hX) = false) : A.fiberObj X ⟶ A.E where
  app d := ↾fun x ↦ SimplicialMonoidAction.getLeft (x.1 (firstSlot X hX)) ((x.2 (firstSlot X hX)).trans hcolor)
  naturality d d' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    have hl (z : A.E.obj d ⊕ A.M.obj d) (hz : z.isRight = false)
        (hz' : (Sum.map (A.E.map θ) (A.M.map θ) z).isRight = false) :
        SimplicialMonoidAction.getLeft (Sum.map (A.E.map θ) (A.M.map θ) z) hz' = A.E.map θ (SimplicialMonoidAction.getLeft z hz) := by
      cases z with
      | inl g => rfl
      | inr g => cases hz
    exact hl (x.1 (firstSlot X hX)) _ _

private theorem prependFiber_next {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (hz : X.isModule (firstSlot X (by omega)) = false)
    (hs : ∀ j, X.isModule (nextSlot hlen j) = Y.isModule j)
    (d : SimplexCategoryᵒᵖ) (x : (A.E ⊗ A.fiberObj Y).obj d)
    (j : ULift.{u} (Fin Y.base.arity)) :
    ((prependFiber A hlen hz hs).app d x).1 (nextSlot hlen j) = x.2.1 j := by
  have hj : (nextSlot hlen j).down.val ≠ 0 := Nat.succ_ne_zero _
  change prependCoordinate A hlen d x (nextSlot hlen j) = _
  rw [prependCoordinate, dite_eq_right hj]
  rfl

private theorem prependFiber_tail {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (hz : X.isModule (firstSlot X (by omega)) = false)
    (hs : ∀ j, X.isModule (nextSlot hlen j) = Y.isModule j)
    (r : X ⟶ Y) (hr : FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map r))
    (ht : ∀ j, (HigherAlgebra.BarrBeck.lmForget.map r).toFun (some (nextSlot hlen j)) = some j) :
    prependFiber A hlen hz hs ≫ A.functor.map r =
      CartesianMonoidalCategory.snd A.E (A.fiberObj Y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext j
  change ((A.functor.map r).app d ((prependFiber A hlen hz hs).app d x)).1 j = x.2.1 j
  rw [fiberMap_inert_coordinate A r hr _ _ (ht j), prependFiber_next]

private theorem prependFiber_head {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (hz : X.isModule (firstSlot X (by omega)) = false)
    (hs : ∀ j, X.isModule (nextSlot hlen j) = Y.isModule j) :
    prependFiber A hlen hz hs ≫ headFiber A X (by omega) hz =
      CartesianMonoidalCategory.fst A.E (A.fiberObj Y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let i := firstSlot X (by omega)
  let y := (prependFiber A hlen hz hs).app d x
  have hi : y.1 i = Sum.inl x.1 := by
    change prependCoordinate A hlen d x i = _
    erw [prependCoordinate, dite_eq_left (show i.down.val = 0 from rfl)]
  have aux (v : A.E.obj d ⊕ A.M.obj d) (hv : v.isRight = false) (he : v = Sum.inl x.1) :
      SimplicialMonoidAction.getLeft v hv = x.1 := by
    subst v
    rfl
  exact aux (y.1 i) ((y.2 i).trans hz) hi

private def firstTailIso {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (hlen : X.base.arity = Y.base.arity + 1)
    (hz : X.isModule (firstSlot X (by omega)) = false)
    (hs : ∀ j, X.isModule (nextSlot hlen j) = Y.isModule j)
    (r : X ⟶ Y) (hr : FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map r))
    (ht : ∀ j, (HigherAlgebra.BarrBeck.lmForget.map r).toFun (some (nextSlot hlen j)) = some j) :
    A.fiberObj X ≅ A.E ⊗ A.fiberObj Y where
  hom := CartesianMonoidalCategory.lift (headFiber A X (by omega) hz) (A.functor.map r)
  inv := prependFiber A hlen hz hs
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    let z : (A.E ⊗ A.fiberObj Y).obj d :=
      ((headFiber A X (by omega) hz).app d x, (A.functor.map r).app d x)
    change ((prependFiber A hlen hz hs).app d z).1 i = x.1 i
    by_cases hi : i.down.val = 0
    · have hei : i = firstSlot X (by omega) := ULift.down_injective (Fin.ext hi)
      rw [hei]
      change prependCoordinate A hlen d z (firstSlot X (by omega)) = _
      erw [prependCoordinate, dite_eq_left (show (firstSlot X (by omega)).down.val = 0 from rfl)]
      let k := firstSlot X (by omega)
      have aux (v : A.E.obj d ⊕ A.M.obj d) (hv : v.isRight = false) :
          Sum.inl (SimplicialMonoidAction.getLeft v hv) = v := by
        cases v with
        | inl x => rfl
        | inr x => cases hv
      exact aux (x.1 k) ((x.2 k).trans hz)
    · let j : ULift.{u} (Fin Y.base.arity) := ⟨⟨i.down.val - 1, by have := i.down.isLt; omega⟩⟩
      have hij : i = nextSlot hlen j := ULift.down_injective (Fin.ext (by
        change i.down.val = (i.down.val - 1) + 1
        omega))
      rw [hij, prependFiber_next]
      exact fiberMap_inert_coordinate A r hr _ _ (ht j) d x
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, CartesianMonoidalCategory.lift_fst, prependFiber_head]
    · erw [Category.assoc, CartesianMonoidalCategory.lift_snd, prependFiber_tail A hlen hz hs r hr ht]
      exact (Category.id_comp _).symm

private theorem cutFirstTail_hasColor {a b : DeltaOp.{u}} (h : a.len.down = b.len.down + 1) :
    ∀ j, (cutTrue.obj a).isModule (nextSlot (by change a.len.down + 1 = b.len.down + 1 + 1; omega) j) =
      (cutTrue.obj b).isModule j := by
  intro j
  change decide (j.down.val + 1 = a.len.down) = decide (j.down.val = b.len.down)
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_eq, decide_eq_true_eq]
  omega

private noncomputable def cutFirstTailIso {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (ht : ∀ j, (r.down j).val = j.val + 1) :
    A.F0.obj a ≅ A.E ⊗ A.F0.obj b :=
  firstTailIso A (by change a.len.down + 1 = b.len.down + 1 + 1; omega)
    (by change decide (0 = a.len.down) = false; exact decide_eq_false (by omega))
    (cutFirstTail_hasColor hlen) (cutTrue.map r)
    (cutsApart_tail r hlen ht (𝟙 a) (by omega) (fun _ ↦ rfl)).1
    (fun j ↦ (cutTrue_tail_iff r hlen ht _ j).2 rfl)

private theorem headFiber_prefix {a b : DeltaOp.{u}} (f : a ⟶ b)
    (hb : 0 < b.len.down) (ha : 0 < a.len.down)
    (hf : ∀ j, (f.down j).val = j.val) :
    A.F0.map f ≫ headFiber A (cutTrue.obj b) (Nat.zero_lt_succ _)
      (by change decide (0 = b.len.down) = false; exact decide_eq_false (by omega)) =
      headFiber A (cutTrue.obj a) (Nat.zero_lt_succ _)
        (by change decide (0 = a.len.down) = false; exact decide_eq_false (by omega)) := by
  let i := firstSlot (cutTrue.obj a) (Nat.zero_lt_succ _)
  let j := firstSlot (cutTrue.obj b) (Nat.zero_lt_succ _)
  have hj : (cutTrue.map f).1.1.2 j = [i] := by
    change (if h : 0 < b.len.down then
        finRangeIco (a.len.down + 1)
          (f.down (⟨0, h⟩ : Fin b.len.down).castSucc).val
          (f.down (⟨0, h⟩ : Fin b.len.down).succ).val _
      else finRangeIco (a.len.down + 1) (f.down (Fin.last b.len.down)).val (a.len.down + 1) _) = [i]
    erw [dite_eq_left hb]
    have aux (l u : ℕ) (hu : u ≤ a.len.down + 1) (hl : l = 0) (he : u = 1) :
        finRangeIco (a.len.down + 1) l u hu = [i] := by
      subst l u
      exact finRangeIco_singleton _ 0 (Nat.zero_lt_succ _)
    exact aux _ _ _ (hf _) (hf _)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have hx : ((A.F0.map f).app d x).1 j = x.1 i := by
    change (((cutTrue.map f).1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d)) = _
    rw [hj]
    change A.combine (x.1 i) (Sum.inl (A.one d)) = x.1 i
    cases x.1 i with
    | inl x => exact congrArg Sum.inl (A.mul_one x)
    | inr x => rfl
  have aux (u v : A.E.obj d ⊕ A.M.obj d) (hu : u.isRight = false) (hv : v.isRight = false)
      (h : u = v) : getLeft u hu = getLeft v hv := by
    subst v
    rfl
  exact aux _ _ _ _ hx

private theorem cutFirstTailIso_snd {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (ht : ∀ j, (r.down j).val = j.val + 1) :
    (cutFirstTailIso A r hlen ht).hom ≫ CartesianMonoidalCategory.snd _ _ = A.F0.map r :=
  CartesianMonoidalCategory.lift_snd _ _

private theorem cutFirstTailIso_fst {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (ht : ∀ j, (r.down j).val = j.val + 1) :
    (cutFirstTailIso A r hlen ht).hom ≫ CartesianMonoidalCategory.fst _ _ =
      headFiber A (cutTrue.obj a) (Nat.zero_lt_succ _)
        (by change decide (0 = a.len.down) = false; exact decide_eq_false (by omega)) :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem exists_shortening_edge_in_target
    {a b c d : DeltaOp.{u}} {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d}
    (hsq : f ≫ r = t ≫ k)
    (htlen : a.len.down = c.len.down + 1) (hrlen : b.len.down = d.len.down + 1)
    (ht : ∀ j, (t.down j).val = j.val + 1) (hr : ∀ j, (r.down j).val = j.val + 1)
    (hf : ∀ j, (f.down j).val = j.val)
    (V : (Δ[0] : SSet.{u}) ⟶ A.F0.obj c) (W : (Δ[0] : SSet.{u}) ⟶ A.F0.obj b)
    (e : (Δ[1] : SSet.{u}) ⟶ A.F0.obj d)
    (he₀ : stdSimplex.δ 1 ≫ e = V ≫ A.F0.map k)
    (he₁ : stdSimplex.δ 0 ≫ e = W ≫ A.F0.map r) :
    ∃ U : (Δ[0] : SSet.{u}) ⟶ A.F0.obj a,
      U ≫ A.F0.map t = V ∧ ∃ l : (Δ[1] : SSet.{u}) ⟶ A.F0.obj b,
        stdSimplex.δ 1 ≫ l = U ≫ A.F0.map f ∧ stdSimplex.δ 0 ≫ l = W ∧
          l ≫ A.F0.map r = e ∧ l ≫ (cutFirstTailIso A r hrlen hr).hom ≫ fst _ _ =
            stdSimplex.σ 0 ≫ W ≫ (cutFirstTailIso A r hrlen hr).hom ≫ fst _ _ := by
  let eU := cutFirstTailIso A t htlen ht
  let eW := cutFirstTailIso A r hrlen hr
  let head := W ≫ eW.hom ≫ fst _ _
  let U := lift head V ≫ eU.inv
  let p := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let l := lift (p ≫ head) e ≫ eW.inv
  have hU : U ≫ eU.hom = lift head V := by
    dsimp only [U]
    rw [Category.assoc, eU.inv_hom_id, Category.comp_id]
  have hl : l ≫ eW.hom = lift (p ≫ head) e := by
    dsimp only [l]
    rw [Category.assoc, eW.inv_hom_id, Category.comp_id]
  have ht' : U ≫ A.F0.map t = V := by
    rw [← cutFirstTailIso_snd A t htlen ht, ← Category.assoc, hU, CartesianMonoidalCategory.lift_snd]
  have hr' : l ≫ A.F0.map r = e := by
    rw [← cutFirstTailIso_snd A r hrlen hr, ← Category.assoc, hl, CartesianMonoidalCategory.lift_snd]
  have hp (i : Fin 2) : stdSimplex.δ i ≫ p = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨U, ht', l, ?_, ?_, hr', ?_⟩
  · apply (cancel_mono eW.hom).1
    rw [Category.assoc, hl, comp_lift, ← Category.assoc (stdSimplex.δ 1), hp, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
        cutFirstTailIso_fst A r hrlen hr,
        headFiber_prefix A f (by omega) (by omega) hf,
        ← cutFirstTailIso_fst A t htlen ht, ← Category.assoc, hU,
        CartesianMonoidalCategory.lift_fst]
    · rw [CartesianMonoidalCategory.lift_snd, he₀, Category.assoc, Category.assoc,
        cutFirstTailIso_snd A r hrlen hr, ← CategoryTheory.Functor.map_comp, hsq,
        CategoryTheory.Functor.map_comp, ← Category.assoc, ht']
  · apply (cancel_mono eW.hom).1
    rw [Category.assoc, hl, comp_lift, ← Category.assoc (stdSimplex.δ 0), hp, Category.id_comp, he₁]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst]
      rfl
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, cutFirstTailIso_snd A r hrlen hr]
  · have hp' : p = stdSimplex.σ 0 := stdSimplex.isTerminalObj₀.hom_ext _ _
    change l ≫ eW.hom ≫ fst _ _ = stdSimplex.σ 0 ≫ head
    rw [← Category.assoc, hl, CartesianMonoidalCategory.lift_fst, hp']

set_option backward.isDefEq.respectTransparency false

private theorem cutFalse_tail_iff {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hr : ∀ j, (r.down j).val = j.val + 1)
    (i : ULift.{u} (Fin a.len.down)) (j : ULift.{u} (Fin b.len.down)) :
    (HigherAlgebra.BarrBeck.lmForget.map (cutFalse.map r)).toFun (some i) = some j ↔
      i.down.val = j.down.val + 1 := by
  change cutGap r.down i.down = some j ↔ _
  rw [cutGap_eq_some_iff, hr, hr]
  change (j.down.val + 1 ≤ i.down.val ∧ i.down.val < j.down.val + 1 + 1) ↔ _
  omega

private noncomputable def cutFalseFirstTailIso {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (hr : ∀ j, (r.down j).val = j.val + 1) :
    A.FE.obj a ≅ A.E ⊗ A.FE.obj b := by
  let f := HigherAlgebra.BarrBeck.lmForget.map (cutFalse.map r)
  have hi : FinitePointed.IsInert f := by
    intro j
    change ULift.{u} (Fin b.len.down) at j
    let k : ULift.{u} (Fin a.len.down) := ⟨⟨j.down.val + 1, by omega⟩⟩
    refine ⟨some k, (cutFalse_tail_iff r hr k j).2 rfl, ?_⟩
    rintro (_ | i) h
    · exact False.elim ((Option.some_ne_none j) (h.symm.trans f.map_point))
    · exact congrArg some (ULift.down_injective (Fin.ext ((cutFalse_tail_iff r hr i j).1 h)))
  exact firstTailIso A hlen rfl (fun _ ↦ rfl) (cutFalse.map r) hi
    (fun j ↦ (cutFalse_tail_iff r hr _ j).2 rfl)

private theorem cutFalseFirstTailIso_hom {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (hr : ∀ j, (r.down j).val = j.val + 1) :
    (cutFalseFirstTailIso A r hlen hr).hom =
      lift (headFiber A (cutFalse.obj a) (by change 0 < a.len.down; omega) rfl) (A.FE.map r) := rfl

private theorem headFiber_dropModule (a : DeltaOp.{u}) (ha : 0 < a.len.down) :
    A.πE.app a ≫ headFiber A (cutFalse.obj a) ha rfl =
      headFiber A (cutTrue.obj a) (Nat.zero_lt_succ _)
        (by change decide (0 = a.len.down) = false; exact decide_eq_false (by omega)) := by
  let i := firstSlot (cutTrue.obj a) (Nat.zero_lt_succ _)
  let j := firstSlot (cutFalse.obj a) ha
  have hj : (cutDropMod.app a).1.1.2 j = [i] := finRangeIco_singleton _ 0 (Nat.zero_lt_succ _)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have hx : ((A.πE.app a).app d x).1 j = x.1 i := by
    change (((cutDropMod.app a).1.1.2 j).map x.1).foldr A.combine (Sum.inl (A.one d)) = _
    rw [hj]
    change A.combine (x.1 i) (Sum.inl (A.one d)) = x.1 i
    cases x.1 i with
    | inl x => exact congrArg Sum.inl (A.mul_one x)
    | inr x => rfl
  have aux (v w : A.E.obj d ⊕ A.M.obj d) (hv : v.isRight = false) (hw : w.isRight = false)
      (h : v = w) : SimplicialMonoidAction.getLeft v hv = SimplicialMonoidAction.getLeft w hw := by
    subst w
    rfl
  exact aux _ _ _ _ hx

private theorem cutFirstTail_projection {a b : DeltaOp.{u}} (r : a ⟶ b)
    (hlen : a.len.down = b.len.down + 1) (hr : ∀ j, (r.down j).val = j.val + 1) :
    A.πE.app a ≫ (cutFalseFirstTailIso A r hlen hr).hom =
      (cutFirstTailIso A r hlen hr).hom ≫
        lift (fst A.E (A.F0.obj b)) (snd A.E (A.F0.obj b) ≫ A.πE.app b) := by
  rw [cutFalseFirstTailIso_hom, comp_lift, comp_lift, headFiber_dropModule,
    cutFirstTailIso_fst A r hlen hr, ← A.πE.naturality r,
    ← Category.assoc (cutFirstTailIso A r hlen hr).hom, cutFirstTailIso_snd]

private theorem isEquivalenceEdge_lift_of_components {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : (Δ[1] : SSet.{u}) ⟶ X} {g : (Δ[1] : SSet.{u}) ⟶ Y}
    (hf : IsEquivalenceEdge f) (hg : IsEquivalenceEdge g) : IsEquivalenceEdge (lift f g) := by
  let Z (b : Bool) : SSet.{u} := match b with
    | false => X
    | true => Y
  let : ∀ b, (Z b).Quasicategory := fun b ↦ by cases b <;> assumption
  let k (b : Bool) : X ⊗ Y ⟶ Z b := match b with
    | false => fst X Y
    | true => snd X Y
  let j := Pi.lift k
  let l := lift (Pi.π Z false) (Pi.π Z true)
  let e : X ⊗ Y ≅ ∏ᶜ Z := ⟨j, l, by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [l]
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [Pi.lift_comp_π, Category.id_comp]
    · dsimp only [l]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [Pi.lift_comp_π, Category.id_comp], by
    apply Pi.hom_ext
    intro b
    rw [Category.assoc, Pi.lift_comp_π]
    cases b
    · rw [show k false = fst X Y from rfl, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    · rw [show k true = snd X Y from rfl, CartesianMonoidalCategory.lift_snd, Category.id_comp]⟩
  have ht : IsEquivalenceEdge (lift f g ≫ e.hom) := by
    apply (isEquivalenceEdge_pi_iff _).2
    intro b
    rw [Category.assoc, show e.hom = Pi.lift k from rfl, Pi.lift_comp_π]
    cases b
    · rw [show k false = fst X Y from rfl, CartesianMonoidalCategory.lift_fst]
      exact hf
    · rw [show k true = snd X Y from rfl, CartesianMonoidalCategory.lift_snd]
      exact hg
  have hEq := HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor ht e.inv
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hEq

private theorem shortening_projection_isEquivalence
    [A.E.Quasicategory] [A.M.Quasicategory]
    {b d : DeltaOp.{u}} (r : b ⟶ d) (hlen : b.len.down = d.len.down + 1)
    (hr : ∀ j, (r.down j).val = j.val + 1)
    (W : (Δ[0] : SSet.{u}) ⟶ A.F0.obj b)
    (l : (Δ[1] : SSet.{u}) ⟶ A.F0.obj b) (e : (Δ[1] : SSet.{u}) ⟶ A.F0.obj d)
    (htail : l ≫ A.F0.map r = e)
    (hhead : l ≫ (cutFirstTailIso A r hlen hr).hom ≫ fst _ _ =
      stdSimplex.σ 0 ≫ W ≫ (cutFirstTailIso A r hlen hr).hom ≫ fst _ _)
    (he : IsEquivalenceEdge (e ≫ A.πE.app d)) :
    IsEquivalenceEdge (l ≫ A.πE.app b) := by
  let : (A.FE.obj d).Quasicategory := A.quasicategory_FE d
  have hhead' : IsEquivalenceEdge (l ≫ (cutFirstTailIso A r hlen hr).hom ≫ fst _ _) := by
    rw [hhead]
    have h₀ : (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h₀, SSet.const_comp]
    exact isEquivalenceEdge_const _
  have hh : (l ≫ A.πE.app b) ≫ (cutFalseFirstTailIso A r hlen hr).hom =
      lift (l ≫ (cutFirstTailIso A r hlen hr).hom ≫ fst _ _) (e ≫ A.πE.app d) := by
    rw [Category.assoc, cutFirstTail_projection, ← Category.assoc l, comp_lift,
      Category.assoc l, Category.assoc l, ← Category.assoc (cutFirstTailIso A r hlen hr).hom,
      cutFirstTailIso_snd, ← Category.assoc l (A.F0.map r), htail]
  have h : IsEquivalenceEdge ((l ≫ A.πE.app b) ≫ (cutFalseFirstTailIso A r hlen hr).hom) :=
    hh.symm ▸ isEquivalenceEdge_lift_of_components hhead' he
  have hi := HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h
    (cutFalseFirstTailIso A r hlen hr).inv
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hi

end IntervalCoordinates

section IntervalCutSquares

open HigherToposTheory.RelativeNerve
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)

set_option backward.isDefEq.respectTransparency false

private theorem invStruct_targetValue_iff {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {a b : I} (f : a ⟶ b) {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F}
    (he : e ≫ relativeNerveProjection F = nerveEdge f) (z : (Δ[1] : SSet.{u}) ⟶ F.obj b)
    (hz : HEq (edgeTargetValue e) z) :
    IsEquivalenceInTarget e ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv z)).InvStruct := by
  have hs : (SSet.yonedaEquiv e).base.obj 1 = b := by
    have h : (SSet.yonedaEquiv e).base = ComposableArrows.mk₁ f :=
      (projection_comp e).symm.trans ((congrArg SSet.yonedaEquiv he).trans
        ((SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _))
    exact congrArg (fun s : ComposableArrows I 1 ↦ s.obj 1) h
  let X := F.obj ((SSet.yonedaEquiv e).base.obj 1)
  have key {Y : SSet.{u}} (h : X = Y) (w : (Δ[1] : SSet.{u}) ⟶ Y)
      (hw : HEq (edgeTargetValue e) w) :
      IsEquivalenceInTarget e ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv w)).InvStruct := by
    subst Y
    rw [← eq_of_heq hw]
    rfl
  exact key (congrArg F.obj hs) z hz

private theorem targetValue_map {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}
    (θ : F ⟶ G) {a b : I} (f : a ⟶ b) {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F}
    (he : e ≫ relativeNerveProjection F = nerveEdge f)
    (z : (Δ[1] : SSet.{u}) ⟶ F.obj b) (hz : HEq (edgeTargetValue e) z) :
    HEq (edgeTargetValue (e ≫ relativeNerveMap θ)) (z ≫ θ.app b) := by
  rw [edgeTargetValue, SSet.yonedaEquiv_comp]
  have h : (SSet.yonedaEquiv e).base = ComposableArrows.mk₁ f :=
    (projection_comp e).symm.trans ((congrArg SSet.yonedaEquiv he).trans
      ((SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _))
  let a' := (SSet.yonedaEquiv e).base.obj 1
  have key {q : I} (h : a' = q) (v : (Δ[1] : SSet.{u}) ⟶ F.obj q)
      (hv : HEq (edgeTargetValue e) v) :
      HEq (edgeTargetValue e ≫ θ.app a') (v ≫ θ.app q) := by
    subst q
    rw [eq_of_heq hv]
  exact key (congrArg (fun s : ComposableArrows I 1 ↦ s.obj 1) h) z hz

private def edgeBetweenMaps {X : SSet.{u}} {x y : (Δ[0] : SSet.{u}) ⟶ X}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hx : stdSimplex.δ 1 ≫ e = x) (hy : stdSimplex.δ 0 ≫ e = y) :
    Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) :=
  Edge.mk (SSet.yonedaEquiv e)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hx])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hy])

private theorem exists_factorizing_triangle {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y)
    (x y z : (Δ[0] : SSet.{u}) ⟶ X) (r k : (Δ[1] : SSet.{u}) ⟶ X)
    (hr₀ : stdSimplex.δ 1 ≫ r = y) (hr₁ : stdSimplex.δ 0 ≫ r = z)
    (hk₀ : stdSimplex.δ 1 ≫ k = x) (hk₁ : stdSimplex.δ 0 ≫ k = z)
    (hr : IsEquivalenceEdge r) (hk : IsEquivalenceEdge (k ≫ p)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e = x ∧ stdSimplex.δ 0 ≫ e = y ∧
      IsEquivalenceEdge (e ≫ p) ∧ ∃ τ : (Δ[2] : SSet.{u}) ⟶ X,
        stdSimplex.δ 2 ≫ τ = e ∧ stdSimplex.δ 0 ≫ τ = r ∧ stdSimplex.δ 1 ≫ τ = k := by
  let r' := edgeBetweenMaps r hr₀ hr₁
  let k' := edgeBetweenMaps k hk₀ hk₁
  let : IsIso (homMk r') := isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv r)) r' rfl hr
  obtain ⟨e, he⟩ : ∃ e : Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y),
      homMk e = homMk k' ≫ inv (homMk r')  :=
    exists_edge_of_homotopyCategory_hom (homMk k' ≫ inv (homMk r'))
  have hcomp : homMk e ≫ homMk r' = homMk k' := by
    rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hcomp
  let l : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let τ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm t.simplex
  refine ⟨l, ?_, ?_, ?_, τ, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  · have hK : IsIso (homMk (k'.map p)) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (k ≫ p))) (k'.map p)
        (SSet.yonedaEquiv_comp k p) hk
    have hP := congrArg ((mapHomotopyCategory p).map) hcomp
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at hP
    let : IsIso (homMk (r'.map p)) := by
      rw [← mapHomotopyCategory_map_homMk]
      infer_instance
    let : IsIso (homMk (e.map p) ≫ homMk (r'.map p)) := hP.symm ▸ hK
    exact isIso_homMk_of_edge_eq (e.map p) (Edge.mk' (SSet.yonedaEquiv (l ≫ p)))
      (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (IsIso.of_isIso_comp_right (homMk (e.map p)) (homMk (r'.map p)))
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.d₂
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact t.d₀
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact t.d₁


private theorem exists_cutIntervalSquare (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    {a b c d : DeltaOp.{u}} {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d}
    (hsq : f ≫ r = t ≫ k)
    (htlen : a.len.down = c.len.down + 1) (hrlen : b.len.down = d.len.down + 1)
    (ht : ∀ j, (t.down j).val = j.val + 1) (hr : ∀ j, (r.down j).val = j.val + 1)
    (hf : ∀ j, (f.down j).val = j.val)
    (V : (Δ[0] : SSet.{u}) ⟶ A.F0.obj c) (W : (Δ[0] : SSet.{u}) ⟶ A.F0.obj b)
    (Z : (Δ[0] : SSet.{u}) ⟶ A.F0.obj d)
    (R K : (Δ[1] : SSet.{u}) ⟶ A.M0)
    (hRp : R ≫ A.p0 = nerveEdge r) (hKp : K ≫ A.p0 = nerveEdge k)
    (hR₀ : stdSimplex.δ 1 ≫ R = W ≫ relativeNerveFiberInclusion A.F0 b)
    (hR₁ : stdSimplex.δ 0 ≫ R = Z ≫ relativeNerveFiberInclusion A.F0 d)
    (hK₀ : stdSimplex.δ 1 ≫ K = V ≫ relativeNerveFiberInclusion A.F0 c)
    (hK₁ : stdSimplex.δ 0 ≫ K = Z ≫ relativeNerveFiberInclusion A.F0 d)
    (hR : IsCocartesianEdge A.p0 R) (hK : IsCocartesianEdge A.pE (K ≫ A.L_E)) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A.M0,
      squareTopEdge σ ≫ A.p0 = nerveEdge t ∧ squareLeftEdge σ ≫ A.p0 = nerveEdge f ∧
      squareBottomEdge σ = R ∧ squareRightEdge σ = K ∧
      IsCocartesianEdge A.p0 (squareTopEdge σ) ∧
      IsCocartesianEdge A.pE (squareLeftEdge σ ≫ A.L_E) := by
  obtain ⟨R₁, hRv, hR₁₀, hR₁₁⟩ := edgeTargetValue_endpoints r R hRp W Z hR₀ hR₁
  obtain ⟨K₁, hKv, hK₁₀, hK₁₁⟩ := edgeTargetValue_endpoints k K hKp V Z hK₀ hK₁
  let : (A.F0.obj d).Quasicategory := A.quasicategory_F0 d
  let : (A.FE.obj d).Quasicategory := A.quasicategory_FE d
  have hRinv : IsEquivalenceEdge R₁ := by
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    exact (invStruct_targetValue_iff r hRp R₁ hRv).1
      ((isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_F0 _).1 hR)
  have hKinv : IsEquivalenceEdge (K₁ ≫ A.πE.app d) := by
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    have h : (K ≫ A.L_E) ≫ A.pE = nerveEdge k := by
      rw [Category.assoc, relativeNerveMap_projection]
      exact hKp
    exact (invStruct_targetValue_iff k h _ (targetValue_map A.πE k hKp K₁ hKv)).1
      ((isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_FE _).1 hK)
  obtain ⟨e, he₀, he₁, he, ℓ, hℓ₂, hℓ₀, hℓ₁⟩ :=
    exists_factorizing_triangle (A.πE.app d) _ _ _ R₁ K₁ hR₁₀ hR₁₁ hK₁₀ hK₁₁ hRinv hKinv
  obtain ⟨U, hU, l, hl₀, hl₁, hl, hlHead⟩ :=
    exists_shortening_edge_in_target A hsq htlen hrlen ht hr hf V W e he₀ he₁
  let cst := stdSimplex.σ 0 ≫ V
  have hconst (i : Fin 2) : stdSimplex.δ i ≫ cst = V := by
    change (stdSimplex.δ i ≫ stdSimplex.σ 0 ≫ V) = V
    rw [← Category.assoc]
    have ht : stdSimplex.δ i ≫ (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
  obtain ⟨T, hTp, hT₀, hT₁, hTv⟩ :=
    exists_relativeEdge t U V cst ((hconst 1).trans hU.symm) (hconst 0)
  obtain ⟨L, hLp, hL₀, hL₁, hLv⟩ := exists_relativeEdge f U W l hl₀ hl₁
  let τ := stdSimplex.σ (0 : Fin 2) ≫ K₁
  have hτ₂ : stdSimplex.δ 2 ≫ τ = cst ≫ A.F0.map k := by
    dsimp only [τ, cst]
    have hσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ stdSimplex.δ (1 : Fin 2) := by
      change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    rw [← Category.assoc, hσ, Category.assoc, hK₁₀, Category.assoc]
  have hτ₀ : stdSimplex.δ 0 ≫ τ = K₁ := by
    dsimp only [τ]
    exact stdSimplex.δ_comp_σ_self_assoc (i := (0 : Fin 2)) K₁
  have hτ₁ : stdSimplex.δ 1 ≫ τ = K₁ := by
    dsimp only [τ]
    exact stdSimplex.δ_comp_σ_succ_assoc (i := (0 : Fin 2)) K₁
  obtain ⟨σ, hTσ, hLσ, hRσ, hKσ⟩ := exists_relativeSquare_of_triangles hsq L T R K
    hLp hTp hRp hKp (hT₀.trans hL₀.symm) (hK₀.trans hT₁.symm) (hR₀.trans hL₁.symm)
    l cst R₁ K₁ hLv hTv hRv hKv ℓ τ (hℓ₂.trans hl.symm) hτ₂ hℓ₀ hτ₀ (hτ₁.trans hℓ₁.symm)
  refine ⟨σ, hTσ.symm ▸ hTp, hLσ.symm ▸ hLp, hRσ, hKσ, ?_, ?_⟩
  · rw [hTσ]
    apply (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_F0 _).2
    apply (invStruct_targetValue_iff t hTp cst hTv).2
    rw [show cst = stdSimplex.σ 0 ≫ V from rfl, stdSimplex.yonedaEquiv_σ_comp]
    exact ⟨(Edge.InvStruct.invStructId (SSet.yonedaEquiv V)).ofEq rfl⟩
  · rw [hLσ]
    have h : (L ≫ A.L_E) ≫ A.pE = nerveEdge f := by
      rw [Category.assoc, relativeNerveMap_projection]
      exact hLp
    apply (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_FE _).2
    apply (invStruct_targetValue_iff f h _ (targetValue_map A.πE f hLp l hLv)).2
    let : (A.FE.obj b).Quasicategory := A.quasicategory_FE b
    apply (isIso_homMk_iff_nonempty_invStruct _).1
    exact shortening_projection_isEquivalence A r hrlen hr W l e hl hlHead he

end IntervalCutSquares

section Recognition

open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder
  exists_edge_of_homotopyCategory_hom isIso_toKanHomotopyCategory_map_iff_of_kan)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeNerve
open HigherAlgebra.Operad
open HigherAlgebra.Quasicategory (isCocartesianLift_nerveMap nerveEdge_comp_nerveMap)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)

private theorem homMk_castEdge {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : Edge x y)
    (hx : x = x') (hy : y = y') :
    homMk (castEdge e hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  exact (eqToHom_homMk_eqToHom e (castEdge e hx hy) rfl _ _).symm

private theorem homMk_mapEdge {X Y : SSet.{u}} (k : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    homMk (mapEdge k e) = (mapHomotopyCategory k).map (homMk e) :=
  (congrArg homMk (Edge.ext rfl : mapEdge k e = e.map k)).trans
    (mapHomotopyCategory_map_homMk k e).symm

private theorem natTransWhiskerLeft_homMk {L K Y : SSet.{u}} (k : L ⟶ K)
    {f g : K ⟶ Y} {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g')
    (a : Edge (functionSpaceVertexEquiv K Y f) (functionSpaceVertexEquiv K Y g)) :
    natTransWhiskerLeft k hf hg (homMk a) =
      homMk (castEdge (mapEdge ((pre k).app Y) a)
        ((functionSpaceVertexEquiv_pre k f).trans (congrArg (functionSpaceVertexEquiv L Y) hf))
        ((functionSpaceVertexEquiv_pre k g).trans (congrArg (functionSpaceVertexEquiv L Y) hg))) := by
  rw [homMk_castEdge, homMk_mapEdge]
  rfl

private theorem natTransWhiskerRight_homMk {K Y Z : SSet.{u}} (k : Y ⟶ Z)
    {f g : K ⟶ Y} {f' g' : K ⟶ Z} (hf : f ≫ k = f') (hg : g ≫ k = g')
    (a : Edge (functionSpaceVertexEquiv K Y f) (functionSpaceVertexEquiv K Y g)) :
    natTransWhiskerRight k hf hg (homMk a) =
      homMk (castEdge (mapEdge ((ihom K).map k) a)
        ((functionSpaceVertexEquiv_post f k).trans (congrArg (functionSpaceVertexEquiv K Z) hf))
        ((functionSpaceVertexEquiv_post g k).trans (congrArg (functionSpaceVertexEquiv K Z) hg))) := by
  rw [homMk_castEdge, homMk_mapEdge]
  rfl

/-- For an action already based at the fixed functor, the comparison formed
using the supplied adjunction unit detects the classifying property. -/
private theorem normalizedRecognition {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    (T : C ⟶ C) (a : Edge (functionSpaceVertexEquiv D C (G ≫ T)) (functionSpaceVertexEquiv D C G))
    (s : Edge (((pre G).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv C C (F ≫ G)))
      (functionSpaceVertexEquiv D C G))
    (hs : IsUniversalArrowTo ((pre G).app C) s)
    (hv : homMk (castEdge s (functionSpaceVertexEquiv_pre G (F ≫ G)) rfl) =
      natTransWhiskerRight G (Category.assoc G F G) (Category.id_comp G) hη.counit) :
    IsUniversalArrowTo ((pre G).app C) (castEdge a (functionSpaceVertexEquiv_pre G T).symm rfl) ↔
      IsIso (natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η) ≫
        natTransWhiskerLeft F rfl rfl (homMk a)) := by
  let t := natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η) ≫
    natTransWhiskerLeft F rfl rfl (homMk a)
  have hc := HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.evaluate_transpose hη (T := T) (homMk a)
  obtain ⟨e, he⟩ : ∃ e : Edge (functionSpaceVertexEquiv C C T)
      (functionSpaceVertexEquiv C C (F ≫ G)), homMk e = t :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom t
  change _ ↔ IsIso t
  rw [← he]
  apply hs.iff_isIso
  change natTransWhiskerLeft G rfl rfl t ≫
    natTransWhiskerRight G (Category.assoc G F G) (Category.id_comp G) hη.counit = homMk a at hc
  let L := (pre G).app C
  let hT := functionSpaceVertexEquiv_pre G T
  let hFG := functionSpaceVertexEquiv_pre G (F ≫ G)
  let e' := castEdge (mapEdge L e) hT hFG
  have hN : natTransWhiskerLeft G rfl rfl (homMk e) = homMk e' :=
    natTransWhiskerLeft_homMk G rfl rfl e
  have hN' : homMk e' = eqToHom (congrArg HomotopyCategory.mk hT.symm) ≫
      homMk (e.map L) ≫ eqToHom (congrArg HomotopyCategory.mk hFG) := by
    rw [show e' = castEdge (e.map L) hT hFG from congrArg (fun x ↦ castEdge x hT hFG) (Edge.ext rfl)]
    exact homMk_castEdge _ _ _
  have hS : homMk (castEdge s hFG rfl) =
      eqToHom (congrArg HomotopyCategory.mk hFG.symm) ≫ homMk s := by
    rw [homMk_castEdge, eqToHom_refl, Category.comp_id]
  erw [← he, hN, ← hv, hN', hS] at hc
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hT.symm))).1
  refine hc.trans ?_
  rw [homMk_castEdge]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The counit determined by the given unit gives a universal action. -/
private theorem suppliedCounitUniversal {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    (ε : SSet.Homotopy (G ≫ F) (𝟙 D)) (hε : natTransHom ε = hη.counit) :
    IsUniversalArrowTo ((pre G).app C)
      (atVertex (preCounit C ε) (functionSpaceVertexEquiv D C G)) := by
  let ηF : SSet.Homotopy F (F ≫ G ≫ F) :=
    simplicialHomotopyOfCylinder (η.h ≫ F)
      (by rw [← Category.assoc, η.h₀, Category.id_comp])
      (by rw [← Category.assoc, η.h₁, Category.assoc])
  let εF : SSet.Homotopy (F ≫ G ≫ F) F :=
    simplicialHomotopyOfCylinder (F ▷ (Δ[1] : SSet.{u}) ≫ ε.h)
      (by rw [SSet.ι₀_comp_assoc, ε.h₀])
      (by rw [SSet.ι₁_comp_assoc, ε.h₁, Category.comp_id])
  let ηG : SSet.Homotopy G ((G ≫ F) ≫ G) :=
    simplicialHomotopyOfCylinder (G ▷ (Δ[1] : SSet.{u}) ≫ η.h)
      (by rw [SSet.ι₀_comp_assoc, η.h₀, Category.comp_id])
      (by rw [SSet.ι₁_comp_assoc, η.h₁, Category.assoc])
  let εG : SSet.Homotopy ((G ≫ F) ≫ G) G :=
    simplicialHomotopyOfCylinder (ε.h ≫ G)
      (by rw [← Category.assoc, ε.h₀])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  have hF : natTransHom ηF ≫ natTransHom εF = 𝟙 _ := by
    have h := hη.left_triangle
    rw [← hε, natTransWhiskerRight_natTransHom F _ _ η ηF rfl,
      natTransWhiskerLeft_natTransHom F _ _ ε εF rfl] at h
    exact h
  have hG : natTransHom ηG ≫ natTransHom εG = 𝟙 _ := by
    have h := hη.right_triangle
    rw [← hε, natTransWhiskerLeft_natTransHom G _ _ η ηG rfl,
      natTransWhiskerRight_natTransHom G _ _ ε εG rfl] at h
    exact h
  obtain ⟨tF, hF₂, hF₀, hF₁⟩ := triangleFamily ηF εF hF
  obtain ⟨tG, hG₂, hG₀, hG₁⟩ := triangleFamily ηG εG hG
  intro z
  obtain ⟨U, rfl⟩ := (functionSpaceVertexEquiv C C).surjective z
  let x := functionSpaceVertexEquiv C C U
  let y := functionSpaceVertexEquiv D C G
  let L := (pre G).app C
  let R := (pre F).app C
  have h := comparison_isIso (preUnit C η) (preCounit C ε) x y
    (pre_left_triangle η ε U tG hG₂ hG₀ hG₁)
    (pre_right_triangle η ε G tF hF₂ hF₀ hF₁)
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x (R.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (L.app (op ⦋0⦌) x)
      ((𝟙 (FunS D C) : FunS D C ⟶ FunS D C).app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap L x (R.app (op ⦋0⦌) y) ≫
    LeanFormalizations.Quasicategories.rightMappingSpacePostcompose (L.app (op ⦋0⦌) x)
      (atVertex (preCounit C ε) y)
  change LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse m
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan m).1 h

private theorem actionVertex_eq {C D : SSet.{u}}
    (Tv : ((ihom C).obj C) _⦋0⦌) (gv : ((ihom D).obj C) _⦋0⦌) :
    actOnFun Tv gv = functionSpaceVertexEquiv D C
      ((functionSpaceVertexEquiv D C).symm gv ≫ (functionSpaceVertexEquiv C C).symm Tv) := by
  have hT : Tv = functionSpaceVertexEquiv C C ((functionSpaceVertexEquiv C C).symm Tv) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [← pre_actOnFun_vertex, hT]
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]

private theorem unitCompositeComparison {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (η : AdjunctionUnitTransformation F G)
    (Tv : ((ihom C).obj C) _⦋0⦌) (gv : ((ihom D).obj C) _⦋0⦌)
    (e : Edge gv (functionSpaceVertexEquiv D C G)) [he : IsIso (homMk e)]
    (a : Edge (actOnFun Tv gv) (functionSpaceVertexEquiv D C G)) :
    let T := (functionSpaceVertexEquiv C C).symm Tv
    let _g := (functionSpaceVertexEquiv D C).symm gv
    let e₀ := castEdge e (Equiv.apply_symm_apply _ _).symm rfl
    let eT := natTransWhiskerRight T rfl rfl (homMk e₀)
    let a' := homMk (castEdge a (actionVertex_eq Tv gv) rfl)
    let : IsIso eT := by
      have : IsIso (homMk e₀) := by
        dsimp only [e₀]
        rw [homMk_castEdge]
        infer_instance
      dsimp only [eT, natTransWhiskerRight]
      infer_instance
    isEndomorphismUnitEquivalence η Tv gv (functionSpaceVertexEquiv D C G) e a rfl ↔
      IsIso (natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η) ≫
        natTransWhiskerLeft F rfl rfl (inv eT ≫ a')) := by
  intro T g e₀ eT a' this
  let U : SSet.Homotopy T (F ≫ G ≫ T) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (η.h ≫ T)
      (by rw [← Category.assoc, η.h₀, Category.id_comp])
      (by rw [← Category.assoc, η.h₁, Category.assoc])
  let uT := natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η)
  let E := natTransWhiskerLeft F rfl rfl eT
  let aF := natTransWhiskerLeft F rfl rfl a'
  have hE : IsIso E := by
    dsimp only [E, natTransWhiskerLeft]
    infer_instance
  have hUnit : uT = homMk (homotopyToEdge U.h T (F ≫ G ≫ T) U.h₀ U.h₁) :=
    (natTransWhiskerRight_natTransHom T (Category.id_comp T) rfl η U rfl).trans
      (congrArg homMk (Edge.ext rfl))
  have hAct : ∀ aEdge : Edge (functionSpaceVertexEquiv C C (F ≫ g ≫ T))
      (functionSpaceVertexEquiv C C (F ≫ G)),
      aEdge.edge = (((pre F).app C).app (op ⦋1⦌)) a.edge → aF = homMk aEdge := by
    intro aEdge haEdge
    exact (natTransWhiskerLeft_homMk F rfl rfl _).trans (congrArg homMk (Edge.ext haEdge.symm))
  have hEquiv : ∀ eEdge : Edge (functionSpaceVertexEquiv C C (F ≫ g ≫ T))
      (functionSpaceVertexEquiv C C (F ≫ G ≫ T)),
      eEdge.edge = (((pre F).app C ≫ (ihom C).map T).app (op ⦋1⦌)) e.edge →
      E = homMk eEdge := by
    intro eEdge heEdge
    dsimp only [E, eT]
    rw [← natTransWhiskerRight_natTransWhiskerLeft F T rfl rfl rfl rfl
      (Category.assoc F g T) (Category.assoc F G T) rfl rfl,
      natTransWhiskerLeft_homMk, natTransWhiskerRight_homMk]
    exact congrArg homMk (Edge.ext heEdge.symm)
  have hTransport : natTransWhiskerLeft F rfl rfl (inv eT ≫ a') = inv E ≫ aF := by
    rw [natTransWhiskerLeft_comp F rfl rfl rfl]
    have h : natTransWhiskerLeft F rfl rfl (inv eT) ≫ E = 𝟙 _ := by
      rw [show E = natTransWhiskerLeft F rfl rfl eT from rfl,
        ← natTransWhiskerLeft_comp F rfl rfl rfl, IsIso.inv_hom_id, natTransWhiskerLeft_id]
    rw [(cancel_mono E).1 (h.trans (IsIso.inv_hom_id E).symm)]
  change isEndomorphismUnitEquivalence η Tv gv (functionSpaceVertexEquiv D C G) e a rfl ↔
    IsIso (uT ≫ natTransWhiskerLeft F rfl rfl (inv eT ≫ a'))
  rw [hTransport]
  have hSpec :
      isEndomorphismUnitEquivalence η Tv gv (functionSpaceVertexEquiv D C G) e a rfl ↔
        ∃ f : functorHomotopyObj T ⟶ functorHomotopyObj (F ≫ g ≫ T),
          f ≫ E = uT ∧ IsIso (f ≫ aF) := by
    unfold isEndomorphismUnitEquivalence
    dsimp only
    erw [← hUnit, ← hAct _ rfl, ← hEquiv _ rfl]
  rw [hSpec]
  constructor
  · rintro ⟨f, hf, hfa⟩
    have h : f = uT ≫ inv E := by rw [← hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rwa [← Category.assoc, ← h]
  · intro h
    refine ⟨uT ≫ inv E, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id], ?_⟩
    rwa [Category.assoc]

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H

set_option backward.isDefEq.respectTransparency false in
private theorem universalArrowTest {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) {z : X _⦋0⦌} {p : Y _⦋0⦌} (a : Edge (f.app (op ⦋0⦌) z) p)
    (x : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (universalArrowComparison f a x) ↔
      IsIso (HABook.homMap f x z ≫ postHom (eVertex Y (f.app (op ⦋0⦌) x)) (eEdge a)) := by
  let Q := toSimplicialGeometricHomotopyCategory
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x z ≫
    rightMappingSpacePostcompose (f.app (op ⦋0⦌) x) a
  change HasSimplicialHomotopyInverse m ↔ _
  have h : Q.map m ≫ (rightMappingSpaceHomotopyIso (f.app (op ⦋0⦌) x) p).hom =
      (rightMappingSpaceHomotopyIso x z).hom ≫
        HABook.homMap f x z ≫ postHom (eVertex Y (f.app (op ⦋0⦌) x)) (eEdge a) := by
    rw [Functor.map_comp, Category.assoc]
    erw [rightMappingSpaceHomotopyIso_postcompose (f.app (op ⦋0⦌) x) a,
      ← Category.assoc, rightMappingSpaceHomotopyIso_naturality f x z, Category.assoc]
    rfl
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) x) p).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan m, ← isIso_geometricMap_iff,
    ← isIso_comp_right_iff (Q.map m) (rightMappingSpaceHomotopyIso _ _).hom, h,
    isIso_comp_left_iff]

set_option backward.isDefEq.respectTransparency false in
private theorem universalActionTransport {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f g : X ⟶ Y} (β : SSet.Homotopy f g)
    (hβ : ∀ x, IsIso (homMk (atVertex β x))) {z : X _⦋0⦌} {p : Y _⦋0⦌}
    (a : Edge (f.app (op ⦋0⦌) z) p) (b : Edge (g.app (op ⦋0⦌) z) p)
    (hab : homMk (atVertex β z) ≫ homMk b = homMk a) :
    IsUniversalArrowTo f a ↔ IsUniversalArrowTo g b := by
  apply forall_congr'
  intro x
  rw [universalArrowTest, universalArrowTest]
  have hc := eEdge_comp (compStruct_of_homMk_comp_eq hab).some
  rw [← hc, eHomWhiskerLeft_comp, ← Category.assoc]
  rw [show HABook.homMap f x z ≫ postHom (eVertex Y (f.app (op ⦋0⦌) x))
    (eEdge (atVertex β z)) = HABook.homMap g x z ≫ preHom (eEdge (atVertex β x))
      (eVertex Y (g.app (op ⦋0⦌) z)) from mapHom_naturality β x z]
  rw [Category.assoc, ← eHom_whisker_exchange]
  have := (isIso_eEdge_iff (atVertex β x)).2 (hβ x)
  have := isIso_preHom (eEdge (atVertex β x)) (eVertex Y p)
  rw [← Category.assoc]
  exact isIso_comp_right_iff
    (HABook.homMap g x z ≫ postHom (eVertex Y (g.app (op ⦋0⦌) x)) (eEdge b))
    (preHom (eEdge (atVertex β x)) (eVertex Y p))


private theorem inertEdgeM_isIso {C D : SSet.{u}} [C.Quasicategory]
    (x : (LModFun C D : SSet.{u}) _⦋0⦌) : IsIso (homMk (inertEdgeM x)) := by
  let g : LM ⟶ ActFun C D := overMap x.1
  obtain ⟨_, hF, _⟩ := EndomorphismMonad.actionFibration C D
  have hρ : FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map (EndomorphismMonad.operators.map ρM)) := by
    change FinitePointed.IsInert (lmForget.map ρM)
    exact FinitePointed.isInert_ρ objAM.base ⟨1⟩
  have hi : IsInertEdge HigherAlgebra.BarrBeck.lmMap (nerveEdge (EndomorphismMonad.operators.map ρM)) := by
    have := HigherAlgebra.BarrBeck.isStronglyCocartesian_lm_of_inert (EndomorphismMonad.operators.map ρM) hρ
    exact isInertEdge_iff.2 ⟨_, _, _, hρ,
      isCocartesianLift_nerveMap (F := HigherAlgebra.BarrBeck.lmForget) _ _⟩
  have hbase : EndomorphismMonad.operatorIso.{u}.hom ≫ HigherAlgebra.BarrBeck.lmMap = lmMap := rfl
  have hb := EndomorphismMonad.isOperadMap_iso HigherAlgebra.BarrBeck.lmMap lmMap EndomorphismMonad.operatorIso.symm
    (by rw [Iso.symm_hom, ← hbase, Iso.inv_hom_id_assoc])
  have hi' : IsInertEdge lmMap (nerveEdge ρM) := by
    have h := hb.2 _ hi
    change IsInertEdge lmMap (nerveEdge (EndomorphismMonad.operators.map ρM) ≫ EndomorphismMonad.operatorIso.inv) at h
    rwa [← nerveEdge_comp_nerveMap, show nerveMap EndomorphismMonad.operators = EndomorphismMonad.operatorIso.hom from rfl,
      Category.assoc, EndomorphismMonad.operatorIso.hom_inv_id, Category.comp_id] at h
  have hg : IsOperadMap lmMap (ActFunProj C D ≫ lmMap) g := by
    have h : IsOperadMap (𝟙 LM.{u} ≫ lmMap) (ActFunProj C D ≫ lmMap) g :=
      (mem_fullSubcategory_obj_zero _ x.1).1 x.2
    rwa [Category.id_comp] at h
  have hc := ((EndomorphismMonad.isOperad_lm).1.isInertEdge_comp_iff hF).1 (hg.2 _ hi')
  let : (EndomorphismMonad.action C D).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  let : (EndomorphismMonad.action C D).M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  have hFFun (i : LMObj.{u}) : ((FFun C D).obj i).Quasicategory := by
    rw [EndomorphismMonad.actionFunctor C D]
    exact (EndomorphismMonad.action C D).quasicategory_fiberObj (EndomorphismMonad.operators.obj i)
  obtain ⟨invData⟩ := (isCocartesianEdge_iff_isEquivalenceInTarget hFFun _).1 hc.2
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  let s : RelativeNerve.Simplex (FFun C D) 1 := SSet.yonedaEquiv (nerveEdge ρM ≫ g)
  have hb : s.base = ComposableArrows.mk₁ ρM := by
    change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge ρM ≫ g)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, overMap_over x.1, Category.comp_id]
    rfl
  let m := (FFun C D).map (eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hb)) ≫
    projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)
  refine ⟨(invData.map m).ofEq ?_⟩
  change m.app (op ⦋1⦌) (SSet.yonedaEquiv (s.value 1)) =
    SSet.yonedaEquiv (s.value 1 ≫ m)
  rw [SSet.yonedaEquiv_comp]
  rfl


private theorem restrictionHomotopy_component_homMk {C D : SSet.{u}} {g G : D ⟶ C}
    (β : SSet.Homotopy g G) (T : C ⟶ C) :
    homMk (castEdge (atVertex (restrictionHomotopy C β) (functionSpaceVertexEquiv C C T))
      (functionSpaceVertexEquiv_pre g T) (functionSpaceVertexEquiv_pre G T)) =
        natTransWhiskerRight T rfl rfl (natTransHom β) := by
  let βT : SSet.Homotopy (g ≫ T) (G ≫ T) :=
    simplicialHomotopyOfCylinder (β.h ≫ T)
      (by rw [← Category.assoc, β.h₀]) (by rw [← Category.assoc, β.h₁])
  rw [natTransWhiskerRight_natTransHom T rfl rfl β βT rfl]
  apply congrArg homMk
  apply Edge.ext
  exact restrictionHomotopy_component β T

private theorem suppliedCounit_class {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (ε : SSet.Homotopy (G ≫ F) (𝟙 D)) :
    homMk (castEdge (atVertex (preCounit C ε) (functionSpaceVertexEquiv D C G))
      (functionSpaceVertexEquiv_pre G (F ≫ G)) rfl) =
      natTransWhiskerRight G (Category.assoc G F G) (Category.id_comp G) (natTransHom ε) := by
  let εG : SSet.Homotopy (G ≫ F ≫ G) G :=
    simplicialHomotopyOfCylinder (ε.h ≫ G)
      (by rw [← Category.assoc, ε.h₀, Category.assoc])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  rw [natTransWhiskerRight_natTransHom G (Category.assoc G F G) (Category.id_comp G) ε εG rfl]
  apply congrArg homMk
  apply Edge.ext
  exact preCounit_component ε G

private theorem universalArrow_congr {X Y : SSet.{u}} [Y.Quasicategory]
    {f g : X ⟶ Y} (hfg : f = g) {z w : X _⦋0⦌} (hzw : z = w) {p : Y _⦋0⦌}
    (a : Edge (f.app (op ⦋0⦌) z) p) (b : Edge (g.app (op ⦋0⦌) w) p) (hab : a.edge = b.edge) :
    IsUniversalArrowTo f a ↔ IsUniversalArrowTo g b := by
  subst g
  subst w
  rw [Edge.ext hab]

private theorem isIso_homMk_cast_iff {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (a : Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (homMk (castEdge a hx hy)) ↔ IsIso (homMk a) := by
  subst x'
  subst y'
  exact iff_of_eq (congrArg (fun e : Edge x y ↦ IsIso (homMk e)) (Edge.ext rfl))

private theorem restrictionHomotopy_isIso {C D : SSet.{u}} {g G : D ⟶ C}
    (β : SSet.Homotopy g G) [IsIso (natTransHom β)] (x : ((ihom C).obj C) _⦋0⦌) :
    IsIso (homMk (atVertex (restrictionHomotopy C β) x)) := by
  obtain ⟨U, rfl⟩ := (functionSpaceVertexEquiv C C).surjective x
  apply (isIso_homMk_cast_iff (atVertex (restrictionHomotopy C β) (functionSpaceVertexEquiv C C U))
    (functionSpaceVertexEquiv_pre g U) (functionSpaceVertexEquiv_pre G U)).1
  rw [restrictionHomotopy_component_homMk]
  unfold natTransWhiskerRight
  infer_instance

private theorem restrictionHomotopy_comp {C D : SSet.{u}} {g G : D ⟶ C}
    (β : SSet.Homotopy g G) (T : C ⟶ C) (z : ((ihom D).obj C) _⦋0⦌)
    (a : Edge (functionSpaceVertexEquiv D C (g ≫ T)) z)
    (b : Edge (functionSpaceVertexEquiv D C (G ≫ T)) z)
    (hcomp : natTransWhiskerRight T rfl rfl (natTransHom β) ≫ homMk b = homMk a) :
    homMk (atVertex (restrictionHomotopy C β) (functionSpaceVertexEquiv C C T)) ≫
      homMk (castEdge b (functionSpaceVertexEquiv_pre G T).symm rfl) =
        homMk (castEdge a (functionSpaceVertexEquiv_pre g T).symm rfl) := by
  let p := eqToHom (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre g T).symm)
  let q := eqToHom (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre G T))
  let m := homMk (atVertex (restrictionHomotopy C β) (functionSpaceVertexEquiv C C T))
  have h : p ≫ m ≫ q = natTransWhiskerRight T rfl rfl (natTransHom β) := by
    have h := restrictionHomotopy_component_homMk β T
    rw [homMk_castEdge] at h
    exact h
  rw [homMk_castEdge, homMk_castEdge, eqToHom_refl, Category.comp_id, Category.comp_id]
  have hp : IsIso p := by dsimp only [p]; infer_instance
  apply (cancel_epi p).1
  calc
    p ≫ m ≫ q ≫ homMk b = (p ≫ m ≫ q) ≫ homMk b := by
      rw [Category.assoc, Category.assoc]
    _ = homMk a := by rw [h, hcomp]
    _ = p ≫ eqToHom (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre g T)) ≫ homMk a := by
      dsimp only [p]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem classifying_iff_universal_pre {C D : SSet.{u}} [C.Quasicategory]
    (Tv : ((ihom C).obj C) _⦋0⦌) (gv z : ((ihom D).obj C) _⦋0⦌)
    (a : Edge (actOnFun Tv gv) z) :
    let T := (functionSpaceVertexEquiv C C).symm Tv
    let g := (functionSpaceVertexEquiv D C).symm gv
    isClassifyingEndomorphism Tv gv z a ↔
      IsUniversalArrowTo ((pre g).app C) (castEdge a
        ((actionVertex_eq Tv gv).trans (functionSpaceVertexEquiv_pre g T).symm) rfl) := by
  intro T g
  have hT : functionSpaceVertexEquiv C C T = Tv := Equiv.apply_symm_apply _ _
  symm
  refine EndomorphismMonad.classifying_of_edge_criterion Tv gv z a fun s hs ↦ ?_
  exact (universalArrow_congr (X := (ihom C).obj C) (Y := (ihom D).obj C)
    (EndomorphismMonad.actAt_eq_pre gv) hT.symm s
    (castEdge a ((actionVertex_eq Tv gv).trans (functionSpaceVertexEquiv_pre g T).symm) rfl)
    hs).symm

private theorem universal_normalizedRecognition {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    (T : C ⟶ C) (b : Edge (functionSpaceVertexEquiv D C (G ≫ T)) (functionSpaceVertexEquiv D C G)) :
    IsUniversalArrowTo ((pre G).app C) (castEdge b (functionSpaceVertexEquiv_pre G T).symm rfl) ↔
      IsIso (natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η) ≫
        natTransWhiskerLeft F rfl rfl (homMk b)) := by
  obtain ⟨ε, hε⟩ := exists_natTransHom_eq hη.counit
  let s := atVertex (preCounit C ε) (functionSpaceVertexEquiv D C G)
  have hs := suppliedCounitUniversal η hη ε hε
  have hv := (suppliedCounit_class (G := G) ε).trans
    (congrArg (natTransWhiskerRight G (Category.assoc G F G) (Category.id_comp G)) hε)
  exact normalizedRecognition η hη T b s hs hv

private theorem classifying_suppliedUnitRecognition {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    (Tv : ((ihom C).obj C) _⦋0⦌) (gv : ((ihom D).obj C) _⦋0⦌)
    (e : Edge gv (functionSpaceVertexEquiv D C G)) [IsIso (homMk e)]
    (a : Edge (actOnFun Tv gv) (functionSpaceVertexEquiv D C G)) :
    isClassifyingEndomorphism Tv gv (functionSpaceVertexEquiv D C G) a ↔
      isEndomorphismUnitEquivalence η Tv gv (functionSpaceVertexEquiv D C G) e a rfl := by
  let T := (functionSpaceVertexEquiv C C).symm Tv
  let g := (functionSpaceVertexEquiv D C).symm gv
  let e₀ := castEdge e (Equiv.apply_symm_apply (functionSpaceVertexEquiv D C) gv).symm rfl
  let a' := castEdge a (actionVertex_eq Tv gv) rfl
  let : IsIso (homMk e₀) := (isIso_homMk_cast_iff _ _ _).2 inferInstance
  let eT := natTransWhiskerRight T rfl rfl (homMk e₀)
  let : IsIso eT := by
    dsimp only [eT, natTransWhiskerRight]
    infer_instance
  obtain ⟨b, hb⟩ : ∃ b : Edge (functionSpaceVertexEquiv D C (G ≫ T))
      (functionSpaceVertexEquiv D C G), homMk b = inv eT ≫ homMk a' :=
    exists_edge_of_homotopyCategory_hom (inv eT ≫ homMk a')
  obtain ⟨β, hβ⟩ := exists_natTransHom_eq (homMk e₀)
  let : IsIso (natTransHom β) := hβ.symm ▸ inferInstanceAs (IsIso (homMk e₀))
  have hcomp : natTransWhiskerRight T rfl rfl (natTransHom β) ≫ homMk b = homMk a' := by
    rw [hβ, hb, ← Category.assoc, show natTransWhiskerRight T rfl rfl (homMk e₀) = eT from rfl,
      IsIso.hom_inv_id, Category.id_comp]
  let a₀ := castEdge a' (functionSpaceVertexEquiv_pre g T).symm rfl
  let b₀ := castEdge b (functionSpaceVertexEquiv_pre G T).symm rfl
  have hClass : isClassifyingEndomorphism Tv gv (functionSpaceVertexEquiv D C G) a ↔
      IsUniversalArrowTo ((pre g).app C) a₀ := by
    refine (classifying_iff_universal_pre Tv gv _ a).trans ?_
    exact universalArrow_congr rfl rfl _ a₀ rfl
  refine hClass.trans ((universalActionTransport (restrictionHomotopy C β)
    (restrictionHomotopy_isIso β) a₀ b₀ (restrictionHomotopy_comp β T _ a' b hcomp)).trans ?_)
  refine (universal_normalizedRecognition η hη T b).trans ?_
  let uT := natTransWhiskerRight T (Category.id_comp T) rfl (natTransHom η)
  let pred (m : functorHomotopyObj (G ≫ T) ⟶ functorHomotopyObj G) :=
    IsIso (uT ≫ natTransWhiskerLeft F rfl rfl m)
  have hh : pred (homMk b) = pred (inv eT ≫ homMk a') := congrArg pred hb
  exact (Iff.of_eq hh).trans (unitCompositeComparison η Tv gv e a).symm

private theorem moduleRecognition {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
    (hG : (forgetFun C D).app (op ⦋0⦌) (moduleVertex Gbar) =
      functionSpaceVertexEquiv D C G) :
    IsEndomorphismMonad G (moduleVertex Gbar) ↔
      isEndomorphismUnitEquivalence η (actionPair (moduleVertex Gbar)).1
        (actionPair (moduleVertex Gbar)).2 ((forgetFun C D).app (op ⦋0⦌) (moduleVertex Gbar))
        (inertEdgeM (moduleVertex Gbar)) (actionEdge (moduleVertex Gbar)) hG := by
  refine (isEndomorphismMonad_iff_classifying G Gbar hG).trans ?_
  have aux (tv : ((ihom C).obj C) _⦋0⦌) (gv z : ((ihom D).obj C) _⦋0⦌)
      (hz : z = functionSpaceVertexEquiv D C G)
      (e : Edge gv z) (a : Edge (actOnFun tv gv) z) (he : IsIso (homMk e)) :
      isClassifyingEndomorphism tv gv z a ↔ isEndomorphismUnitEquivalence η tv gv z e a hz := by
    subst z
    exact classifying_suppliedUnitRecognition η hη tv gv e a
  exact aux _ _ _ hG _ _ (inertEdgeM_isIso (moduleVertex Gbar))

end Recognition

end

end HABook

/-! The degreewise final strings are built from short intervals by extending over
proper subintervals with the relative limit at the two maximal cuts. -/

section NerveCornerSquare

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits (nerveSquare ι₀_nerveSquare)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveTriangle δ_comp_nerveTriangle)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge squareBottomEdge)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial


namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem nerveSquare_boundary {I : Type u} [SmallCategory I] {a b c d : I}
    {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d} (s : CommSq t f k r) :
    squareTopEdge (nerveSquare s) = nerveEdge t ∧
    squareLeftEdge (nerveSquare s) = nerveEdge f ∧
    squareBottomEdge (nerveSquare s) = nerveEdge r ∧
    squareRightEdge (nerveSquare s) = nerveEdge k := by
  refine ⟨ι₀_nerveSquare s, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (squareLeftEdge (nerveSquare s)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact commSquareDiagram_map₂.{u,u,u} t f k r s.w (homOfLE (ULift.up_le.2 (by decide))))
  · apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (squareBottomEdge (nerveSquare s)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ r))
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact commSquareDiagram_map₄.{u,u,u} t f k r s.w (homOfLE (ULift.up_le.2 (by decide))))
  · apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (squareRightEdge (nerveSquare s)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ k))
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact commSquareDiagram_map₃.{u,u,u} t f k r s.w (homOfLE (ULift.up_le.2 (by decide))))

private theorem square_over_nerve {I : Type u} [SmallCategory I] {a b c d : I}
    {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d}
    (s : CommSq t f k r) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve I)
    (ht : squareTopEdge σ = nerveEdge t) (hf : squareLeftEdge σ = nerveEdge f)
    (hr : squareBottomEdge σ = nerveEdge r) (hk : squareRightEdge σ = nerveEdge k) :
    σ = nerveSquare s := by
  have hδ₂₁₀ : stdSimplex.δ 2 ≫ triangle10.{u} =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
    δ₂_triangle10
  have hδ₀₀₁ : stdSimplex.δ 0 ≫ triangle01.{u} =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
    δ₀_triangle01
  have hδ₂₀₁ : stdSimplex.δ 2 ≫ triangle01.{u} =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) :=
    δ₂_triangle01
  have hδ₀₁₀ : stdSimplex.δ 0 ≫ triangle10.{u} =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) :=
    δ₀_triangle10
  have topRight : triangle10 ≫ σ = nerveTriangle t k := by
    apply SSet.yonedaEquiv.injective
    apply HigherAlgebra.Quasicategory.nerve_two_ext
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₀₁₀, (δ_comp_nerveTriangle t k).2.1]
      exact congrArg SSet.yonedaEquiv hk
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₂₁₀, (δ_comp_nerveTriangle t k).1]
      exact congrArg SSet.yonedaEquiv ht
  have leftBottom : triangle01 ≫ σ = nerveTriangle f r := by
    apply SSet.yonedaEquiv.injective
    apply HigherAlgebra.Quasicategory.nerve_two_ext
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₀₀₁, (δ_comp_nerveTriangle f r).2.1]
      exact congrArg SSet.yonedaEquiv hr
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₂₀₁, (δ_comp_nerveTriangle f r).1]
      exact congrArg SSet.yonedaEquiv hf
  have h : stdSimplex.δ 1 ≫ nerveTriangle t k = stdSimplex.δ 1 ≫ nerveTriangle f r := by
    rw [(δ_comp_nerveTriangle t k).2.2, (δ_comp_nerveTriangle f r).2.2, s.w]
  refine (glue_unique _ _ h σ topRight leftBottom).trans (glue_unique _ _ h (nerveSquare s) ?_ ?_).symm
  · apply SSet.yonedaEquiv.injective
    apply HigherAlgebra.Quasicategory.nerve_two_ext
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₀₁₀, (δ_comp_nerveTriangle t k).2.1]
      exact congrArg SSet.yonedaEquiv (nerveSquare_boundary s).2.2.2
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₂₁₀, (δ_comp_nerveTriangle t k).1]
      exact congrArg SSet.yonedaEquiv (nerveSquare_boundary s).1
  · apply SSet.yonedaEquiv.injective
    apply HigherAlgebra.Quasicategory.nerve_two_ext
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₀₀₁, (δ_comp_nerveTriangle f r).2.1]
      exact congrArg SSet.yonedaEquiv (nerveSquare_boundary s).2.2.1
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, hδ₂₀₁, (δ_comp_nerveTriangle f r).1]
      exact congrArg SSet.yonedaEquiv (nerveSquare_boundary s).2.1

private theorem nerveSquare_map {I J : Type u} [SmallCategory I] [SmallCategory J]
    {a b c d : I} {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d} {k : c ⟶ d}
    (s : CommSq t f k r) (p : I ⥤ J) :
    nerveSquare s ≫ nerveMap p = nerveSquare (s.map p) := by
  obtain ⟨ht, hf, hr, hk⟩ := nerveSquare_boundary s
  apply square_over_nerve (s.map p)
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap p) ht).trans (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap p) hf).trans (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap p) hr).trans (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap p) hk).trans (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _))

end HABook

end NerveCornerSquare

section CutConeChart

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge squareBottomEdge)
open HigherAlgebra.Quasicategory (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions)
open scoped Simplicial


namespace HABook

set_option backward.isDefEq.respectTransparency false

private noncomputable def cutConeFromSquare {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    simplicialLeftCone (nerve CospanPoset.{u}) ⟶ X :=
  simplicialLeftConeFunctor.map horn22IsoNerveCospan.inv ≫ horn22LeftConeIsoSquare.hom ≫ σ

private theorem cutConeFromSquare_diagram {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (g : nerve CospanPoset.{u} ⟶ X)
    (hr : SSet.horn₂₂.ι₀₂ ≫ horn22IsoNerveCospan.hom ≫ g = squareRightEdge σ)
    (hb : SSet.horn₂₂.ι₁₂ ≫ horn22IsoNerveCospan.hom ≫ g = squareBottomEdge σ) :
    simplicialLeftConeDiagram.app _ ≫ cutConeFromSquare σ = g := by
  apply (cancel_epi horn22IsoNerveCospan.hom).1
  rw [cutConeFromSquare, ← Category.assoc (simplicialLeftConeDiagram.app _),
    ← simplicialLeftConeDiagram.naturality, CategoryTheory.Functor.id_map,
    Category.assoc, horn22IsoNerveCospan.hom_inv_id_assoc]
  apply SSet.horn₂₂.isPushout.hom_ext
  · change SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr _ _ ≫ horn22LeftConeIsoSquare.hom ≫ σ =
      SSet.horn₂₂.ι₀₂ ≫ horn22IsoNerveCospan.hom ≫ g
    rw [← Category.assoc (simplicialJoinInr _ _), ← Category.assoc SSet.horn₂₂.ι₀₂,
      horn22_ι₀₂_comp_horn22LeftConeIsoSquare]
    exact hr.symm
  · change SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr _ _ ≫ horn22LeftConeIsoSquare.hom ≫ σ =
      SSet.horn₂₂.ι₁₂ ≫ horn22IsoNerveCospan.hom ≫ g
    rw [← Category.assoc (simplicialJoinInr _ _), ← Category.assoc SSet.horn₂₂.ι₁₂,
      horn22_ι₁₂_comp_horn22LeftConeIsoSquare]
    exact hb.symm

private theorem cutConeFromSquare_relativeLimit {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h : IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ σ)) :
    IsRelativeLimitDiagram p (cutConeFromSquare σ) := by
  have hh : leftAnodyneExtensions horn22IsoNerveCospan.{u}.hom :=
    LeanFormalizations.Quasicategories.leftFibrations.llp.of_isIso _
  refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions p hh _).2 ?_
  rw [cutConeFromSquare, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    horn22IsoNerveCospan.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact h

end HABook

end CutConeChart

section IntervalCutLimit

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp SimplicialMonoidAction cutTrue cutFalse)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction
  (cutsApart_tail isRelativeLimitDiagram_cutSquare lmProj)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge)
open scoped Simplicial


namespace HABook

private theorem isRelativeLimitDiagram_intervalCut (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    {a b c d : DeltaOp.{u}} {f : a ⟶ b} {t : a ⟶ c} {r : b ⟶ d}
    (htlen : a.len.down = c.len.down + 1) (hrlen : b.len.down = d.len.down + 1)
    (ht : ∀ j, (t.down j).val = j.val + 1) (hr : ∀ j, (r.down j).val = j.val + 1)
    (hf : ∀ j, (f.down j).val = j.val)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A.M0)
    (htp : squareTopEdge σ ≫ A.p0 = nerveEdge t)
    (hfp : squareLeftEdge σ ≫ A.p0 = nerveEdge f)
    (hrp : squareBottomEdge σ ≫ A.p0 = nerveEdge r)
    (htc : IsCocartesianEdge A.p0 (squareTopEdge σ))
    (hfc : IsCocartesianEdge A.pE (squareLeftEdge σ ≫ A.L_E))
    (hrc : IsCocartesianEdge A.p0 (squareBottomEdge σ)) :
    IsRelativeLimitDiagram A.p0 (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have hb : 0 < b.len.down := by omega
  let β := lmProj (cutFalse.obj b) ⟨⟨0, hb⟩⟩
  apply isRelativeLimitDiagram_cutSquare A f t r β _ _ σ hfp htp hrp hfc htc hrc
  · exact cutsApart_tail t htlen ht f hb hf
  · have h := cutsApart_tail r hrlen hr (𝟙 b) hb (fun _ ↦ rfl)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h

end HABook

end IntervalCutLimit

section IntervalConeChart

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (nerveJoinIso nerveJoinIso_inr)
open scoped Simplicial CategoryTheory.Prod


namespace HABook

private abbrev PointCat := ULift.{u} (Fin 1)

variable {P : Type u} [PartialOrder P]

private def upperIntervalJoin (w : P) :
    Join PointCat.{u} (Set.Ioi w) ⥤ Set.Ici w :=
  Join.mkFunctor ((Functor.const PointCat).obj (⟨w, le_rfl⟩ : Set.Ici w))
    ((show Monotone fun x : Set.Ioi w ↦ (⟨x.val, le_of_lt x.property⟩ : Set.Ici w)
      from fun _ _ h ↦ h).functor)
    { app x := homOfLE (le_of_lt x.2.property)
      naturality _ _ _ := Subsingleton.elim _ _ }

private noncomputable def upperIntervalConeIso (w : P) :
    simplicialLeftCone (nerve (Set.Ioi w)) ≅ nerve (Set.Ici w) := by
  let F := upperIntervalJoin w
  have : F.Faithful := ⟨fun {a b} f g _ ↦ by
    cases a with
    | left a =>
      cases b with
      | left b => exact @Subsingleton.elim (ULift (a ⟶ b)) inferInstance f g
      | right b => exact Subsingleton.elim f g
    | right a =>
      cases b with
      | left b => exact (Join.false_of_right_to_left f).elim
      | right b => exact @Subsingleton.elim (ULift (a ⟶ b)) inferInstance f g⟩
  have : F.Full := ⟨fun {a b} f ↦ by
    cases a with
    | left a =>
      cases b with
      | left b => exact ⟨(Join.inclLeft _ _).map (homOfLE (by exact le_of_eq (Subsingleton.elim a b))), Subsingleton.elim _ _⟩
      | right b => exact ⟨Join.edge a b, Subsingleton.elim _ _⟩
    | right a =>
      cases b with
      | left b => exact (not_le_of_gt a.property (leOfHom f)).elim
      | right b => exact ⟨(Join.inclRight _ _).map (homOfLE (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have hb : Function.Bijective F.obj := by
    constructor
    · intro a b h
      cases a with
      | left a =>
        cases b with
        | left b => exact congrArg Join.left (Subsingleton.elim a b)
        | right b => exact (ne_of_lt b.property (congrArg Subtype.val h)).elim
      | right a =>
        cases b with
        | left b => exact (ne_of_gt a.property (congrArg Subtype.val h)).elim
        | right b => exact congrArg Join.right (Subtype.ext (congrArg (fun q : Set.Ici w ↦ q.val) h))
    · intro a
      by_cases e : w = a.val
      · exact ⟨Join.left ⟨0⟩, Subtype.ext e⟩
      · exact ⟨Join.right ⟨a.val, lt_of_le_of_ne a.property e⟩, Subtype.ext rfl⟩
  have : IsIso (nerveMap F) := HigherAlgebra.Nerve.isIso_nerveMap _ hb
  exact simplicialJoinBifunctor.mapIso
    ((stdSimplex.isoNerve.{u} 0).prod (Iso.refl (nerve (Set.Ioi w)))) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso PointCat.{u} (Set.Ioi w)).symm ≪≫ asIso (nerveMap F)

private theorem upperIntervalConeIso_diagram (w : P) :
    simplicialLeftConeDiagram.app (nerve (Set.Ioi w)) ≫ (upperIntervalConeIso w).hom =
      nerveSubsetMap Set.Ioi_subset_Ici_self := by
  change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
    ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫ (LeanFormalizations.Quasicategories.nerveJoinIso PointCat.{u} (Set.Ioi w)).inv ≫
      nerveMap (upperIntervalJoin w) = _
  rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (upperIntervalJoin w))
      (LeanFormalizations.Quasicategories.nerveJoinIso_inr PointCat (Set.Ioi w))).trans rfl)

private theorem upperIntervalConeIso_point (w : P) :
    simplicialJoinInl _ _ ≫ (upperIntervalConeIso w).hom =
      SSet.const (nerveVertex (⟨w, Set.self_mem_Ici⟩ : Set.Ici w)) := by
  change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map
    ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso PointCat.{u} (Set.Ioi w)).inv ≫
        nerveMap (upperIntervalJoin w) = _
  rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc]
  refine (congrArg ((stdSimplex.isoNerve.{u} 0).hom ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (upperIntervalJoin w))
      (LeanFormalizations.Quasicategories.nerveJoinIso_inl PointCat (Set.Ioi w))))).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

end HABook

end IntervalConeChart

section IntervalInduction

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction jPoFiber)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (isPushout_nerveUpperSets)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open LeanFormalizations.Quasicategories (nerveSubsetInclusion)
open scoped Simplicial


namespace HABook

private def IsEnrichedOnUpperSet (A : SimplicialMonoidAction.{u}) {n : DeltaOp.{u}}
    {S : Set (PoFiber n)} (F : nerve S ⟶ A.M0) : Prop :=
  (∀ (v w : S) (f : v ⟶ w), v.val.hi = w.val.hi →
    IsCocartesianEdge A.p0 (nerveEdge f ≫ F)) ∧
  (∀ (v w : S) (f : v ⟶ w), IsCocartesianEdge A.pE (nerveEdge f ≫ F ≫ A.L_E))

private theorem enrichedOnUnion (A : SimplicialMonoidAction.{u}) {n : DeltaOp.{u}}
    {S T : Set (PoFiber n)} (hS : IsUpperSet S) (hT : IsUpperSet T)
    (F : nerve S ⟶ A.M0) (G : nerve T ⟶ A.M0) (H : nerve ↥(S ∪ T) ⟶ A.M0)
    (hF : nerveSubsetMap Set.subset_union_left ≫ H = F)
    (hG : nerveSubsetMap Set.subset_union_right ≫ H = G)
    (hF' : IsEnrichedOnUpperSet A F) (hG' : IsEnrichedOnUpperSet A G) :
    IsEnrichedOnUpperSet A H := by
  have restrict {U : Set (PoFiber n)} (hU : IsUpperSet U) (i : U ⊆ S ∪ T)
      (v w : (S ∪ T : Set (PoFiber n))) (f : v ⟶ w) (hv : v.val ∈ U) :
      ∃ (v' w' : U) (f' : v' ⟶ w'), v'.val = v.val ∧ w'.val = w.val ∧
        nerveEdge f' ≫ nerveSubsetMap i = nerveEdge f := by
    let hw := hU (leOfHom f) hv
    refine ⟨⟨v.val,hv⟩, ⟨w.val,hw⟩, homOfLE (leOfHom f), rfl, rfl, ?_⟩
    rw [nerveSubsetMap, nerveEdge_comp_nerveMap]
    rfl
  constructor
  · intro v w f h
    rcases v.property with hv | hv
    · obtain ⟨v', w', f', hv', hw', h'⟩ := restrict hS Set.subset_union_left v w f hv
      rw [← h', Category.assoc, hF]
      exact hF'.1 _ _ f' (by rw [hv', hw', h])
    · obtain ⟨v', w', f', hv', hw', h'⟩ := restrict hT Set.subset_union_right v w f hv
      rw [← h', Category.assoc, hG]
      exact hG'.1 _ _ f' (by rw [hv', hw', h])
  · intro v w f
    rcases v.property with hv | hv
    · obtain ⟨v', w', f', _, _, h'⟩ := restrict hS Set.subset_union_left v w f hv
      rw [← h', Category.assoc, ← Category.assoc (nerveSubsetMap Set.subset_union_left), hF]
      exact hF'.2 _ _ f'
    · obtain ⟨v', w', f', _, _, h'⟩ := restrict hT Set.subset_union_right v w f hv
      rw [← h', Category.assoc, ← Category.assoc (nerveSubsetMap Set.subset_union_right), hG]
      exact hG'.2 _ _ f'

private theorem exists_fullIntervalDiagram (A : SimplicialMonoidAction.{u}) {n : DeltaOp.{u}}
    (F : nerve (shortIntervals n) ⟶ A.M0)
    (hF : F ≫ A.p0 = nerveSubsetInclusion (shortIntervals n) ≫ nerveMap (jPoFiber n))
    (hE : IsEnrichedOnUpperSet A F)
    (extend : ∀ (w : PoFiber n), w.lo.val + 2 ≤ w.hi.val →
      ∀ G : nerve ↥(Set.Ioi w) ⟶ A.M0,
        G ≫ A.p0 = nerveSubsetInclusion (Set.Ioi w) ≫ nerveMap (jPoFiber n) →
        IsEnrichedOnUpperSet A G →
          ∃ H : nerve ↥(Set.Ici w) ⟶ A.M0,
            H ≫ A.p0 = nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
            nerveSubsetMap Set.Ioi_subset_Ici_self ≫ H = G ∧ IsEnrichedOnUpperSet A H) :
    ∃ G : nerve (PoFiber n) ⟶ A.M0, G ≫ A.p0 = nerveMap (jPoFiber n) ∧
      nerveSubsetInclusion (shortIntervals n) ≫ G = F ∧ A.IsEnrichedFiberDiagram n G := by
  have : Finite (PoFiber n) := Finite.of_injective
    (fun x ↦ (x.lo, x.hi)) fun ⟨a,b,_⟩ ⟨c,d,_⟩ e ↦ by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
  let K : Set (Set (PoFiber n)) := {S | ∃ (_ : IsUpperSet S) (h : shortIntervals n ⊆ S)
    (G : nerve S ⟶ A.M0), G ≫ A.p0 = nerveSubsetInclusion S ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap h ≫ G = F ∧ IsEnrichedOnUpperSet A G}
  have hK : K.Nonempty := ⟨shortIntervals n, shortIntervals_upper n, Set.Subset.rfl, F, hF,
    Category.id_comp _, hE⟩
  obtain ⟨S, ⟨hS, hshort, G, hG, hGF, hGe⟩, hmax⟩ := (Set.toFinite K).exists_maximal hK
  have hUN : S = Set.univ := by
    by_contra hn
    obtain ⟨w, hw, hwm⟩ := (Set.toFinite Sᶜ).exists_maximal (Set.nonempty_compl.2 hn)
    have ha : Set.Ioi w ⊆ S := by
      intro v hv
      by_contra hnv
      exact (not_le_of_gt hv) (hwm hnv (le_of_lt hv))
    have hwL : w.lo.val + 2 ≤ w.hi.val := by
      have hl : w ∉ shortIntervals n := fun h ↦ hw (hshort h)
      change ¬ w.hi.val ≤ w.lo.val + 1 at hl
      omega
    let d := nerveSubsetMap ha
    have hg : (d ≫ G) ≫ A.p0 = nerveSubsetInclusion (Set.Ioi w) ≫ nerveMap (jPoFiber n) := by
      rw [Category.assoc, hG, nerveSubsetMap_nerveSubsetInclusion_assoc]
    have he : IsEnrichedOnUpperSet A (d ≫ G) := by
      constructor
      · intro v u f hv
        rw [← Category.assoc, show d = nerveSubsetMap ha from rfl, nerveSubsetMap, nerveEdge_comp_nerveMap]
        exact hGe.1 _ _ _ hv
      · intro v u f
        rw [← Category.assoc (nerveEdge f), ← Category.assoc (nerveEdge f),
          show d = nerveSubsetMap ha from rfl, nerveSubsetMap, nerveEdge_comp_nerveMap]
        exact hGe.2 _ _ _
    obtain ⟨L, hLp, hL, hLe⟩ := extend w hwL _ hg he
    have hI : Set.Ioi w = S ∩ Set.Ici w := by
      ext v
      exact ⟨fun h ↦ ⟨ha h, (show w ≤ v from le_of_lt h)⟩, fun h ↦ lt_of_le_of_ne h.2
        (fun e : w = v ↦ hw (e.symm ▸ h.1))⟩
    let U := S ∪ Set.Ici w
    let i : nerve S ⟶ nerve U := nerveSubsetMap Set.subset_union_left
    let j : nerve ↥(Set.Ici w) ⟶ nerve U := nerveSubsetMap Set.subset_union_right
    have sq : IsPushout d (nerveSubsetMap Set.Ioi_subset_Ici_self) i j :=
      isPushout_nerveUpperSets hS (IsUpperSet.Ici w) hI rfl _ _ _ _
    let R := sq.desc G L hL.symm
    have hRG : i ≫ R = G := sq.inl_desc _ _ _
    have hRL : j ≫ R = L := sq.inr_desc _ _ _
    have hR : U ∈ K := by
      refine ⟨hS.union (IsUpperSet.Ici w), hshort.trans Set.subset_union_left, R, ?_, ?_,
        enrichedOnUnion A hS (IsUpperSet.Ici w) G L R hRG hRL hGe hLe⟩
      · apply sq.hom_ext
        · rw [← Category.assoc i, hRG, hG]
          exact (nerveSubsetMap_nerveSubsetInclusion_assoc _ _).symm
        · rw [← Category.assoc j, hRL, hLp]
          exact (nerveSubsetMap_nerveSubsetInclusion_assoc _ _).symm
      · rw [← nerveSubsetMap_comp hshort Set.subset_union_left, Category.assoc, hRG, hGF]
    exact hw (hmax hR Set.subset_union_left (Or.inr (show w ∈ Set.Ici w from Set.self_mem_Ici)))
  subst S
  let i := nerveMap (show Monotone fun x : PoFiber n ↦
    (⟨x, trivial⟩ : (Set.univ : Set (PoFiber n))) from fun _ _ h ↦ h).functor
  have hi : i ≫ nerveSubsetInclusion _ = 𝟙 _ := rfl
  refine ⟨i ≫ G, ?_, ?_, ?_⟩
  · rw [Category.assoc, hG, ← Category.assoc i, hi, Category.id_comp]
  · rw [← Category.assoc, show nerveSubsetInclusion (shortIntervals n) ≫ i =
      nerveSubsetMap hshort from rfl, hGF]
  · constructor
    · intro l l' r h₁ h₂
      rw [← Category.assoc, nerveEdge_comp_nerveMap]
      exact hGe.1 _ _ _ rfl
    · intro l l' r' r h₁ h₂ h₃
      rw [← Category.assoc (nerveEdge _), ← Category.assoc (nerveEdge _), nerveEdge_comp_nerveMap]
      exact hGe.2 _ _ _

end HABook

end IntervalInduction

section RelativeFiberVertex

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherAlgebra.BarrBeck (DeltaOp SimplicialMonoidAction)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (glue)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial


namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem exists_relativeFiberVertexMap {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    (a : I) (x : (Δ[0] : SSet.{u}) ⟶ relativeNerve F)
    (hx : x ≫ relativeNerveProjection F = SSet.const (nerveVertex a)) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ F.obj a, v ≫ relativeNerveFiberInclusion F a = x := by
  let sq := isPullback_relativeNerveFiber F a
  have h : x ≫ relativeNerveProjection F = 𝟙 _ ≫ SSet.const (nerveEquiv.symm a) :=
    hx.trans (Category.id_comp _).symm
  exact ⟨sq.lift x (𝟙 _) h, sq.lift_fst x (𝟙 _) h⟩

end HABook

end RelativeFiberVertex

section IntervalExtension

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits (nerveSquare)
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction jPoFiber)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (cuts nerveTriangle δ_comp_nerveTriangle)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory.RelativeNerve
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge squareBottomEdge)
open LeanFormalizations.Quasicategories (nerveSubsetInclusion)
open scoped Simplicial CategoryTheory.Prod


namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem intervalBaseCone {n : DeltaOp.{u}} (w : PoFiber n)
    (hw : w.lo.val + 2 ≤ w.hi.val)
    (e : simplicialLeftCone (nerve ↥(Set.Ioi w)) ≅ nerve ↥(Set.Ici w))
    (he : simplicialLeftConeDiagram.app _ ≫ e.hom = nerveSubsetMap Set.Ioi_subset_Ici_self)
    (he₀ : simplicialJoinInl _ _ ≫ e.hom = SSet.const (nerveVertex ⟨w, Set.self_mem_Ici⟩)) :
    let i' : Fin (n.len.down + 1) := ⟨w.lo.val + 1, by omega⟩
    let j' : Fin (n.len.down + 1) := ⟨w.hi.val - 1, by omega⟩
    let V : PoFiber n := ⟨i', w.hi, by exact show w.lo.val + 1 ≤ w.hi.val by omega⟩
    let W : PoFiber n := ⟨w.lo, j', by exact show w.lo.val ≤ w.hi.val - 1 by omega⟩
    let Z : PoFiber n := ⟨i', j', by exact show w.lo.val + 1 ≤ w.hi.val - 1 by omega⟩
    let t : w ⟶ V := homOfLE ⟨Nat.le_succ _, le_rfl⟩
    let f : w ⟶ W := homOfLE ⟨le_rfl, Nat.sub_le _ _⟩
    let r : W ⟶ Z := homOfLE ⟨Nat.le_succ _, le_rfl⟩
    let k : V ⟶ Z := homOfLE ⟨le_rfl, Nat.sub_le _ _⟩
    let s : CommSq t f k r := ⟨Subsingleton.elim _ _⟩
    simplicialLeftConeFunctor.map (horn22IsoNerveCospan.hom ≫
      nerveMap (cuts w hw).monotone.functor) ≫ e.hom ≫ nerveSubsetInclusion (Set.Ici w) =
      horn22LeftConeIsoSquare.hom ≫ nerveSquare s := by
  intro i' j' V W Z t f r k s
  let j := horn22IsoNerveCospan.hom ≫ nerveMap (cuts w hw).monotone.functor
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ _ = _
  apply HigherToposTheory.nerve_poset_join_hom_ext
  · refine ((reassoc_of% (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) j))
      (e.hom ≫ nerveSubsetInclusion (Set.Ici w))).trans ?_
    refine ((Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveSubsetInclusion (Set.Ici w)) he₀).trans (SSet.const_comp _ _)))).trans ?_
    rw [nerveSquare, reassoc_of% simplicialJoinInl_horn22LeftConeIsoSquare]
    apply HigherToposTheory.nerve_poset_hom_ext
    intro x
    rw [SSet.const_app]
    exact ComposableArrows.ext₀ rfl
  · have he' : (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve ↥(Set.Ioi w)) ≫ e.hom) ≫
        nerveSubsetInclusion (Set.Ici w) = nerveSubsetInclusion (Set.Ioi w) :=
      (congrArg (· ≫ nerveSubsetInclusion (Set.Ici w)) he).trans
        (nerveSubsetMap_nerveSubsetInclusion _)
    refine ((reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) j))
      (e.hom ≫ nerveSubsetInclusion (Set.Ici w))).trans ?_
    refine (congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans he')).trans ?_
    rw [nerveSquare, reassoc_of% simplicialJoinInr_horn22LeftConeIsoSquare]
    apply HigherToposTheory.nerve_poset_hom_ext
    intro x
    apply ComposableArrows.ext₀
    change ((cuts w hw) ((horn22IsoNerveCospan.hom.app (op ⦋0⦌) x).obj 0)).1 =
      (commSquareDiagram.{u,u,u} t f k r s.w).obj
        ⟨((horn22IsoNerveCospan.hom.app (op ⦋0⦌) x).obj 0).down.1⟩
    generalize (horn22IsoNerveCospan.hom.app (op ⦋0⦌) x).obj 0 = a
    obtain ⟨⟨⟨i,k⟩,h⟩⟩ := a
    fin_cases i <;> fin_cases k
    · exact (h rfl).elim
    · rfl
    · rfl
    · rfl

private theorem cocartesian_comp_nerveEdges {P : Type u} [SmallCategory P] {X Y : SSet.{u}}
    [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p] (F : nerve P ⟶ X)
    {a b c : P} (f : a ⟶ b) (g : b ⟶ c)
    (hf : IsCocartesianEdge p (nerveEdge f ≫ F)) (hg : IsCocartesianEdge p (nerveEdge g ≫ F)) :
    IsCocartesianEdge p (nerveEdge (f ≫ g) ≫ F) := by
  let τ := nerveTriangle f g ≫ F
  have hτ₂ : stdSimplex.δ 2 ≫ τ = nerveEdge f ≫ F := by
    rw [show τ = _ from rfl, ← Category.assoc, (δ_comp_nerveTriangle f g).1]
  have hτ₀ : stdSimplex.δ 0 ≫ τ = nerveEdge g ≫ F := by
    rw [show τ = _ from rfl, ← Category.assoc, (δ_comp_nerveTriangle f g).2.1]
  have hτ₁ : stdSimplex.δ 1 ≫ τ = nerveEdge (f ≫ g) ≫ F := by
    rw [show τ = _ from rfl, ← Category.assoc, (δ_comp_nerveTriangle f g).2.2]
  rw [← hτ₁]
  exact (HigherAlgebra.BarrBeck.SimplicialMonoidAction.isCocartesianEdge_last_iff_long
    p τ (hτ₂.symm ▸ hf)).1 (hτ₀.symm ▸ hg)

set_option maxHeartbeats 600000 in
private theorem intervalExtension_enriched (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory] {n : DeltaOp.{u}}
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val)
    (G : nerve ↥(Set.Ioi w) ⟶ A.M0) (F : nerve ↥(Set.Ici w) ⟶ A.M0)
    (hG : IsEnrichedOnUpperSet A G) (hF : nerveSubsetMap Set.Ioi_subset_Ici_self ≫ F = G) :
    let i' : Fin (n.len.down + 1) := ⟨w.lo.val + 1, by omega⟩
    let j' : Fin (n.len.down + 1) := ⟨w.hi.val - 1, by omega⟩
    let V : PoFiber n := ⟨i', w.hi, by exact show w.lo.val + 1 ≤ w.hi.val by omega⟩
    let W : PoFiber n := ⟨w.lo, j', by exact show w.lo.val ≤ w.hi.val - 1 by omega⟩
    let a : Set.Ici w := ⟨w, Set.self_mem_Ici⟩
    let b : Set.Ici w := ⟨V, Set.mem_Ici.mpr ⟨Nat.le_succ _, le_rfl⟩⟩
    let c : Set.Ici w := ⟨W, Set.mem_Ici.mpr ⟨le_rfl, Nat.sub_le _ _⟩⟩
    IsCocartesianEdge A.p0 (nerveEdge (homOfLE (show a ≤ b from b.property)) ≫ F) →
    IsCocartesianEdge A.pE (nerveEdge (homOfLE (show a ≤ c from c.property)) ≫ F ≫ A.L_E) →
    IsEnrichedOnUpperSet A F := by
  dsimp only
  intro ht hl
  have hM := A.quasicategory_M0
  have hE := A.quasicategory_ME
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_p0).1
  have : InnerFibration A.pE := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_pE).1
  have proper (u v : Set.Ici w) (f : u ⟶ v) (hu : w < u.val) :
      (u.val.hi = v.val.hi → IsCocartesianEdge A.p0 (nerveEdge f ≫ F)) ∧
        IsCocartesianEdge A.pE (nerveEdge f ≫ F ≫ A.L_E) := by
    let u' : Set.Ioi w := ⟨u.val, hu⟩
    let v' : Set.Ioi w := ⟨v.val, lt_of_lt_of_le hu (leOfHom f)⟩
    let f' : u' ⟶ v' := homOfLE (leOfHom f)
    have he : nerveEdge f ≫ F = nerveEdge f' ≫ G := by
      rw [← hF, ← Category.assoc, nerveSubsetMap, nerveEdge_comp_nerveMap]
      rfl
    rw [← Category.assoc, he, Category.assoc]
    exact ⟨hG.1 _ _ f', hG.2 _ _ f'⟩
  have idp {v : Set.Ici w} : IsCocartesianEdge A.p0 (nerveEdge (𝟙 v) ≫ F) := by
    have he : nerveEdge (𝟙 v) = (SSet.const (nerveVertex v) : Δ[1] ⟶ nerve ↥(Set.Ici w)) := by
      have hz : (ComposableArrows.mk₀ v : (nerve ↥(Set.Ici w)) _⦋0⦌) = nerveVertex v :=
        ComposableArrows.ext₀ rfl
      rw [← hz]
      exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq v).symm
    rw [he, SSet.const_comp]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
  constructor
  · intro u v a h
    by_cases hu : w < u.val
    · exact (proper u v a hu).1 h
    have hu' : u = ⟨w, Set.self_mem_Ici⟩ :=
      Subtype.ext (((le_iff_lt_or_eq).1 u.property |>.resolve_left hu).symm)
    subst u
    by_cases hv : w < v.val
    · have hLo : w.lo.val < v.val.lo.val := by
        by_contra hn
        exact (ne_of_lt hv) (le_antisymm (le_of_lt hv)
          (show v.val ≤ w from ⟨Nat.le_of_not_gt hn, h.le⟩))
      let b : Set.Ici w := ⟨⟨⟨w.lo.val + 1, by omega⟩, w.hi, by
        exact show w.lo.val + 1 ≤ w.hi.val by omega⟩, Set.mem_Ici.mpr ⟨Nat.le_succ _, le_rfl⟩⟩
      have hb : w < b.val := lt_of_le_not_ge b.property (fun h ↦ Nat.not_succ_le_self _ h.1)
      let a₀ : (⟨w, Set.self_mem_Ici⟩ : Set.Ici w) ⟶ b := homOfLE b.property
      let a₁ : b ⟶ v := homOfLE (show b.val ≤ v.val from ⟨hLo, h.ge⟩)
      have ha : a = a₀ ≫ a₁ := Subsingleton.elim _ _
      rw [ha]
      exact cocartesian_comp_nerveEdges A.p0 F a₀ a₁ ht ((proper b v a₁ hb).1 h)
    have hv' : v = ⟨w, Set.self_mem_Ici⟩ :=
      Subtype.ext (((le_iff_lt_or_eq).1 v.property |>.resolve_left hv).symm)
    subst v
    exact (show a = 𝟙 _ from Subsingleton.elim _ _).symm ▸ idp
  · intro u v a
    by_cases hu : w < u.val
    · exact (proper u v a hu).2
    have hu' : u = ⟨w, Set.self_mem_Ici⟩ :=
      Subtype.ext (((le_iff_lt_or_eq).1 u.property |>.resolve_left hu).symm)
    subst u
    by_cases hv : w < v.val
    · let b : Set.Ici w := ⟨⟨⟨w.lo.val + 1, by omega⟩, w.hi, by
        exact show w.lo.val + 1 ≤ w.hi.val by omega⟩, Set.mem_Ici.mpr ⟨Nat.le_succ _, le_rfl⟩⟩
      let c : Set.Ici w := ⟨⟨w.lo, ⟨w.hi.val - 1, by omega⟩, by
        exact show w.lo.val ≤ w.hi.val - 1 by omega⟩, Set.mem_Ici.mpr ⟨le_rfl, Nat.sub_le _ _⟩⟩
      have hb : w < b.val := lt_of_le_not_ge b.property (fun h ↦ Nat.not_succ_le_self _ h.1)
      have hc : w < c.val := lt_of_le_not_ge c.property (fun h ↦ by
        have hh := h.2
        change w.hi.val ≤ w.hi.val - 1 at hh
        omega)
      obtain ⟨z, hz, az, zv, he⟩ :
          ∃ (z : Set.Ici w) (_ : w < z.val)
            (az : (⟨w, Set.self_mem_Ici⟩ : Set.Ici w) ⟶ z) (zv : z ⟶ v),
            IsCocartesianEdge A.pE (nerveEdge az ≫ F ≫ A.L_E) := by
        by_cases hLo : w.lo.val < v.val.lo.val
        · exact ⟨b, hb, homOfLE b.property, homOfLE (show b.val ≤ v.val from ⟨hLo, (le_of_lt hv).2⟩),
            by rw [← Category.assoc]; exact A.isCocartesianEdge_comp_LE ht⟩
        have hHi : v.val.hi.val < w.hi.val := by
          by_contra hn
          exact (ne_of_lt hv) (le_antisymm (le_of_lt hv) (show v.val ≤ w from
            ⟨Nat.le_of_not_gt hLo, Nat.le_of_not_gt hn⟩))
        exact ⟨c, hc, homOfLE c.property, homOfLE (show c.val ≤ v.val from ⟨(le_of_lt hv).1, Nat.le_sub_one_of_lt hHi⟩), hl⟩
      have ha : a = az ≫ zv := Subsingleton.elim _ _
      rw [ha]
      exact cocartesian_comp_nerveEdges A.pE (F ≫ A.L_E) az zv he (proper z v zv hz).2
    have hv' : v = ⟨w, Set.self_mem_Ici⟩ :=
      Subtype.ext (((le_iff_lt_or_eq).1 v.property |>.resolve_left hv).symm)
    subst v
    rw [show a = 𝟙 _ from Subsingleton.elim _ _, ← Category.assoc]
    exact A.isCocartesianEdge_comp_LE idp

end HABook

end IntervalExtension

section ExtendProperIntervals

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits (nerveSquare)
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction jPoFiber)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (cuts)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap δ_one_nerveEdge δ_zero_nerveEdge)
open HigherToposTheory.RelativeNerve
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge squareBottomEdge)
open LeanFormalizations.Quasicategories (nerveSubsetInclusion)
open scoped Simplicial CategoryTheory.Prod


namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
private theorem exists_enrichedIntervalExtension (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory] {n : DeltaOp.{u}}
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val)
    (G : nerve ↥(Set.Ioi w) ⟶ A.M0)
    (hG : G ≫ A.p0 = nerveSubsetInclusion (Set.Ioi w) ≫ nerveMap (jPoFiber n))
    (hGe : IsEnrichedOnUpperSet A G) :
    ∃ F : nerve ↥(Set.Ici w) ⟶ A.M0,
      F ≫ A.p0 = nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      nerveSubsetMap Set.Ioi_subset_Ici_self ≫ F = G ∧ IsEnrichedOnUpperSet A F := by
  have : A.M0.Quasicategory := A.quasicategory_M0
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_p0).1
  let i' : Fin (n.len.down + 1) := ⟨w.lo.val + 1, by omega⟩
  let j' : Fin (n.len.down + 1) := ⟨w.hi.val - 1, by omega⟩
  have hi : w.lo ≤ i' := Nat.le_succ _
  have hj : j' ≤ w.hi := Nat.sub_le _ _
  have hm : i' ≤ j' := by change w.lo.val + 1 ≤ w.hi.val - 1; omega
  let X : PoFiber n := ⟨i', w.hi, hm.trans hj⟩
  let Y : PoFiber n := ⟨w.lo, j', hi.trans hm⟩
  let Z : PoFiber n := ⟨i', j', hm⟩
  have hX : w < X := lt_of_le_not_ge ⟨hi,le_rfl⟩ (fun h ↦ Nat.not_succ_le_self _ h.1)
  have hY : w < Y := lt_of_le_not_ge ⟨le_rfl,hj⟩ (fun h ↦ by
    have hh := h.2
    change w.hi.val ≤ w.hi.val - 1 at hh
    omega)
  let V : Set.Ioi w := ⟨X, hX⟩
  let W : Set.Ioi w := ⟨Y, hY⟩
  let U : Set.Ioi w := ⟨Z, lt_of_lt_of_le hY ⟨hi,le_rfl⟩⟩
  let r' : W ⟶ U := homOfLE (show Y ≤ Z from ⟨hi, le_rfl⟩)
  let k' : V ⟶ U := homOfLE (show X ≤ Z from ⟨le_rfl, hj⟩)
  let t : w ⟶ X := homOfLE ⟨hi, le_rfl⟩
  let f : w ⟶ Y := homOfLE ⟨le_rfl, hj⟩
  let r : Y ⟶ Z := homOfLE ⟨hi, le_rfl⟩
  let k : X ⟶ Z := homOfLE ⟨le_rfl, hj⟩
  let s : CommSq t f k r := ⟨Subsingleton.elim _ _⟩
  let p := jPoFiber n
  let R := nerveEdge r' ≫ G
  let K := nerveEdge k' ≫ G
  have hRp : R ≫ A.p0 = nerveEdge (p.map r) := by
    rw [show R = _ from rfl, Category.assoc, hG, ← Category.assoc, nerveSubsetInclusion,
      nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]
    rfl
  have hKp : K ≫ A.p0 = nerveEdge (p.map k) := by
    rw [show K = _ from rfl, Category.assoc, hG, ← Category.assoc, nerveSubsetInclusion,
      nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]
    rfl
  have hv (v : Set.Ioi w) :
      (SSet.const (nerveVertex v) : Δ[0] ⟶ _) ≫ G ≫ A.p0 =
        SSet.const (nerveVertex (p.obj v.val)) := by
    rw [hG, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  obtain ⟨VV, hVV⟩ := exists_relativeFiberVertexMap (p.obj X) (SSet.const (nerveVertex V) ≫ G)
    ((Category.assoc _ _ _).trans (hv V))
  obtain ⟨WW, hWW⟩ := exists_relativeFiberVertexMap (p.obj Y) (SSet.const (nerveVertex W) ≫ G)
    ((Category.assoc _ _ _).trans (hv W))
  obtain ⟨UU, hUU⟩ := exists_relativeFiberVertexMap (p.obj Z) (SSet.const (nerveVertex U) ≫ G)
    ((Category.assoc _ _ _).trans (hv U))
  have hR₀ : stdSimplex.δ 1 ≫ R = WW ≫ relativeNerveFiberInclusion A.F0 (p.obj Y) := by
    rw [hWW, show R = _ from rfl, ← Category.assoc]
    exact congrArg (· ≫ G) (δ_one_nerveEdge r')
  have hR₁ : stdSimplex.δ 0 ≫ R = UU ≫ relativeNerveFiberInclusion A.F0 (p.obj Z) := by
    rw [hUU, show R = _ from rfl, ← Category.assoc]
    exact congrArg (· ≫ G) (δ_zero_nerveEdge r')
  have hK₀ : stdSimplex.δ 1 ≫ K = VV ≫ relativeNerveFiberInclusion A.F0 (p.obj X) := by
    rw [hVV, show K = _ from rfl, ← Category.assoc]
    exact congrArg (· ≫ G) (δ_one_nerveEdge k')
  have hK₁ : stdSimplex.δ 0 ≫ K = UU ≫ relativeNerveFiberInclusion A.F0 (p.obj Z) := by
    rw [hUU, show K = _ from rfl, ← Category.assoc]
    exact congrArg (· ≫ G) (δ_zero_nerveEdge k')
  have h₁ : (p.obj w).len.down = (p.obj X).len.down + 1 := by
    change w.hi.val - w.lo.val = w.hi.val - (w.lo.val + 1) + 1
    omega
  have h₂ : (p.obj Y).len.down = (p.obj Z).len.down + 1 := by
    change w.hi.val - 1 - w.lo.val = w.hi.val - 1 - (w.lo.val + 1) + 1
    omega
  have ht : ∀ j, ((p.map t).down j).val = j.val + 1 := by
    intro j
    change w.lo.val + 1 + j.val - w.lo.val = j.val + 1
    omega
  have hr : ∀ j, ((p.map r).down j).val = j.val + 1 := by
    intro j
    change w.lo.val + 1 + j.val - w.lo.val = j.val + 1
    omega
  have hf : ∀ j, ((p.map f).down j).val = j.val := by
    intro j
    change w.lo.val + j.val - w.lo.val = j.val
    omega
  have hR : IsCocartesianEdge A.p0 R := hGe.1 _ _ r' rfl
  have hK : IsCocartesianEdge A.pE (K ≫ A.L_E) := hGe.2 _ _ k'
  obtain ⟨σ, hσt, hσf, hσr, hσk, hσht, hσhf⟩ :=
    exists_cutIntervalSquare A (s.map p).w.symm h₁ h₂ ht hr hf VV WW UU R K
      hRp hKp hR₀ hR₁ hK₀ hK₁ hR hK
  let e := upperIntervalConeIso w
  let j := nerveMap (cuts w hw).monotone.functor
  let k₀ := horn22IsoNerveCospan.hom
  have hbase : simplicialLeftConeFunctor.map (k₀ ≫ j) ≫ e.hom ≫
      nerveSubsetInclusion (Set.Ici w) = horn22LeftConeIsoSquare.hom ≫ nerveSquare s :=
    intervalBaseCone w hw e (upperIntervalConeIso_diagram w) (upperIntervalConeIso_point w)
  have hbase' : σ ≫ A.p0 = nerveSquare (s.map p) := by
    apply square_over_nerve
    · exact (Category.assoc _ _ _).symm.trans hσt
    · exact (Category.assoc _ _ _).symm.trans hσf
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.p0) hσr).trans hRp)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.p0) hσk).trans hKp)
  have hproper :
      simplicialJoinInr _ _ ≫ simplicialLeftConeFunctor.map (k₀ ≫ j) ≫ e.hom ≫
        nerveSubsetInclusion (Set.Ici w) =
      k₀ ≫ j ≫ nerveSubsetInclusion (Set.Ioi w) := by
    have hh : simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ e.hom ≫
        nerveSubsetInclusion (Set.Ici w) = nerveSubsetInclusion (Set.Ioi w) :=
      (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ nerveSubsetInclusion (Set.Ici w)) (upperIntervalConeIso_diagram w)).trans
          (nerveSubsetMap_nerveSubsetInclusion _))
    refine ((reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (k₀ ≫ j)))
      (e.hom ≫ nerveSubsetInclusion (Set.Ici w))).trans ?_
    exact (congrArg ((k₀ ≫ j) ≫ ·) hh).trans (Category.assoc _ _ _)
  let I := nerveSubsetInclusion (Set.Ioi w)
  let I' := nerveSubsetInclusion (Set.Ici w)
  have : Mono I := HigherAlgebra.Limits.mono_subsetInclusion _
  have : Mono I' := HigherAlgebra.Limits.mono_subsetInclusion _
  have hproper' : simplicialJoinInr _ _ ≫ horn22LeftConeIsoSquare.hom ≫ nerveSquare s =
      k₀ ≫ j ≫ I := ((congrArg
        (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ ·) hbase).trans
          (Category.assoc _ _ _).symm).symm.trans hproper
  have hlegs :
      SSet.horn₂₂.ι₀₂ ≫ k₀ ≫ j ≫ G = squareRightEdge σ ∧
      SSet.horn₂₂.ι₁₂ ≫ k₀ ≫ j ≫ G = squareBottomEdge σ := by
    have hh₀ : SSet.horn₂₂.ι₀₂ ≫ k₀ ≫ j = nerveEdge k' := by
      apply (cancel_mono I).1
      rw [Category.assoc, Category.assoc, ← hproper', ← Category.assoc SSet.horn₂₂.ι₀₂,
        ← Category.assoc _ horn22LeftConeIsoSquare.hom, Category.assoc SSet.horn₂₂.ι₀₂,
        horn22_ι₀₂_comp_horn22LeftConeIsoSquare]
      change squareRightEdge (nerveSquare s) = _
      rw [(nerveSquare_boundary s).2.2.2, show I = nerveMap _ from rfl,
        nerveEdge_comp_nerveMap]
      rfl
    have hh₁ : SSet.horn₂₂.ι₁₂ ≫ k₀ ≫ j = nerveEdge r' := by
      apply (cancel_mono I).1
      rw [Category.assoc, Category.assoc, ← hproper', ← Category.assoc SSet.horn₂₂.ι₁₂,
        ← Category.assoc _ horn22LeftConeIsoSquare.hom, Category.assoc SSet.horn₂₂.ι₁₂,
        horn22_ι₁₂_comp_horn22LeftConeIsoSquare]
      change squareBottomEdge (nerveSquare s) = _
      rw [(nerveSquare_boundary s).2.2.1, show I = nerveMap _ from rfl,
        nerveEdge_comp_nerveMap]
      rfl
    exact ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hh₀).trans hσk.symm),
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hh₁).trans hσr.symm)⟩
  let a := cutConeFromSquare σ
  have ha : simplicialLeftConeDiagram.app _ ≫ a = j ≫ G :=
    cutConeFromSquare_diagram σ _ hlegs.1 hlegs.2
  have ha₀ : a ≫ A.p0 = simplicialLeftConeFunctor.map j ≫ e.hom ≫ I' ≫ nerveMap p := by
    apply (cancel_epi (simplicialLeftConeFunctor.map k₀)).1
    change simplicialLeftConeFunctor.map k₀ ≫
      (simplicialLeftConeFunctor.map horn22IsoNerveCospan.inv ≫ horn22LeftConeIsoSquare.hom ≫ σ) ≫ A.p0 = _
    have he : simplicialLeftConeFunctor.map k₀ ≫
        simplicialLeftConeFunctor.map horn22IsoNerveCospan.inv ≫ horn22LeftConeIsoSquare.hom ≫ σ =
        horn22LeftConeIsoSquare.hom ≫ σ :=
      (simplicialLeftConeFunctor.mapIso horn22IsoNerveCospan).hom_inv_id_assoc _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.p0) he).trans ?_)
    calc
      (horn22LeftConeIsoSquare.hom ≫ σ) ≫ A.p0 =
          horn22LeftConeIsoSquare.hom ≫ nerveSquare (s.map p) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hbase')
      _ = (horn22LeftConeIsoSquare.hom ≫ nerveSquare s) ≫ nerveMap p :=
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nerveSquare_map s p))).symm
      _ = simplicialLeftConeFunctor.map k₀ ≫ simplicialLeftConeFunctor.map j ≫
          e.hom ≫ I' ≫ nerveMap p := by
        have hmap := CategoryTheory.Functor.map_comp simplicialLeftConeFunctor k₀ j
        refine (congrArg (· ≫ nerveMap p) hbase.symm).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (simplicialLeftConeFunctor.map (k₀ ≫ j) ≫ ·)
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _))).trans ?_
        exact (congrArg (· ≫ e.hom ≫ I' ≫ nerveMap p) hmap).trans (Category.assoc _ _ _)
  have hrel := cutConeFromSquare_relativeLimit A.p0 σ
    (isRelativeLimitDiagram_intervalCut A h₁ h₂ ht hr hf σ hσt hσf
      ((congrArg (· ≫ A.p0) hσr).trans hRp) hσht hσhf (hσr.symm ▸ hR))
  obtain ⟨F, hFp, hFG, hFa, _⟩ := exists_intervalDiagram_from_cutCone A w hw G hG e
    (upperIntervalConeIso_diagram w) a ha ha₀ hrel
  let T : Set.Ici w := ⟨w, Set.self_mem_Ici⟩
  let X' : Set.Ici w := ⟨X, Set.mem_Ici.mpr (le_of_lt hX)⟩
  let Y' : Set.Ici w := ⟨Y, Set.mem_Ici.mpr (le_of_lt hY)⟩
  let Z' : Set.Ici w := ⟨Z, Set.mem_Ici.mpr (le_of_lt U.property)⟩
  let f' : T ⟶ Y' := homOfLE (show w ≤ Y from le_of_lt hY)
  let t' : T ⟶ X' := homOfLE (show w ≤ X from le_of_lt hX)
  let k'': X' ⟶ Z' := homOfLE (show X ≤ Z from ⟨le_rfl,hj⟩)
  let r'': Y' ⟶ Z' := homOfLE (show Y ≤ Z from ⟨hi,le_rfl⟩)
  let s' : CommSq t' f' k'' r'' := ⟨Subsingleton.elim _ _⟩
  have hchart : simplicialLeftConeFunctor.map (k₀ ≫ j) ≫ e.hom =
      horn22LeftConeIsoSquare.hom ≫ nerveSquare s' := by
    apply (cancel_mono I').1
    rw [Category.assoc, hbase, Category.assoc, show I' = nerveMap _ from rfl, nerveSquare_map]
  have hσ : nerveSquare s' ≫ F = σ := by
    apply (cancel_epi horn22LeftConeIsoSquare.hom).1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hchart.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine ((congrArg (· ≫ e.hom ≫ F)
      (CategoryTheory.Functor.map_comp simplicialLeftConeFunctor k₀ j)).trans
        (Category.assoc _ _ _)).trans ?_
    refine (congrArg (simplicialLeftConeFunctor.map k₀ ≫ ·) hFa).trans ?_
    exact (simplicialLeftConeFunctor.mapIso horn22IsoNerveCospan).hom_inv_id_assoc
      (horn22LeftConeIsoSquare.hom ≫ σ)
  have hT : nerveEdge t' ≫ F = squareTopEdge σ := by
    rw [← hσ]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (nerveSquare_boundary s').1) |>.symm
  have hL : nerveEdge f' ≫ F ≫ A.L_E = squareLeftEdge σ ≫ A.L_E := by
    rw [← hσ, ← Category.assoc]
    exact congrArg (· ≫ A.L_E) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (nerveSquare_boundary s').2.1)).symm
  exact ⟨F, hFp, hFG, intervalExtension_enriched A w hw G F hGe hFG
    (hT.symm ▸ hσht) (hL.symm ▸ hσhf)⟩

end HABook

end ExtendProperIntervals

section FinalIntervalStrings

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj inclPo0Fiber jPoFiber)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction
  (adjacentIci adjacentIntervals adjacent_le_iff diagonalChart diagonalChart_hom isIso_adjacentIci)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open LeanFormalizations.Quasicategories (IsFinal nerveSubsetInclusion)
open scoped Simplicial


namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem enrichedFiberDiagram_edges (A : SimplicialMonoidAction.{u}) {n : DeltaOp.{u}}
    (F : nerve (PoFiber n) ⟶ A.M0) (hF : A.IsEnrichedFiberDiagram n F) :
    (∀ (a b : PoFiber n) (f : a ⟶ b), a.hi = b.hi →
      IsCocartesianEdge A.p0 (nerveEdge f ≫ F)) ∧
    (∀ (a b : PoFiber n) (f : a ⟶ b), IsCocartesianEdge A.pE (nerveEdge f ≫ F ≫ A.L_E)) := by
  constructor
  · rintro ⟨i,j,hi⟩ ⟨i',j',hi'⟩ f h
    change j = j' at h
    subst j'
    exact (show f = _ from Subsingleton.elim _ _).symm ▸ hF.1 i i' j (leOfHom f).1 hi'
  · rintro ⟨i,j,hi⟩ ⟨i',j',hi'⟩ f
    exact (show f = _ from Subsingleton.elim _ _).symm ▸
      hF.2 i i' j' j (leOfHom f).1 hi' (leOfHom f).2

private theorem shortIntervalDiagram_enriched (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {n : DeltaOp.{u}} (F : nerve (shortIntervals n) ⟶ A.M0)
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (hadj : ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1),
        adjacentInSubset (shortIntervals_upper n) w hw (le_of_eq hw) ≫ F =
          A.strictStringDiagram G₀ hG₀ (deltaObj 1) y) :
    IsEnrichedOnUpperSet A F := by
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_p0).1
  let D := A.strictStringDiagram G₀ hG₀ (deltaObj 1) y
  have hD : A.IsEnrichedFiberDiagram (deltaObj 1) D :=
    ((strictStringDiagram_iff A G₀ hG₀ (deltaObj 1) D).1 ⟨y,rfl⟩).2.1
  have h (a b : shortIntervals n) (f : a ⟶ b) :
      (a.val.hi = b.val.hi → IsCocartesianEdge A.p0 (nerveEdge f ≫ F)) ∧
      IsCocartesianEdge A.pE (nerveEdge f ≫ F ≫ A.L_E) := by
    by_cases hdiag : a.val.lo = a.val.hi
    · have e : b = a := by
        apply Subtype.ext
        apply le_antisymm _ (show a.val ≤ b.val from leOfHom f)
        obtain ⟨hl, hr⟩ := leOfHom f
        have hlo : a.val.lo = b.val.lo := le_antisymm hl (b.val.le.trans (hr.trans hdiag.ge))
        have hhi : a.val.hi = b.val.hi := le_antisymm (hdiag.ge.trans (hl.trans b.val.le)) hr
        exact ⟨hlo.ge,hhi.le⟩
      subst b
      have hf : f = 𝟙 _ := Subsingleton.elim _ _
      have hf' : nerveEdge f ≫ F = SSet.const (F.app (op ⦋0⦌) (nerveVertex a)) := by
        rw [hf]
        have he : nerveEdge (𝟙 a) =
            (SSet.const (nerveVertex a) : Δ[1] ⟶ nerve (shortIntervals n)) := by
          have hz : (ComposableArrows.mk₀ a : (nerve (shortIntervals n)) _⦋0⦌) = nerveVertex a :=
            ComposableArrows.ext₀ rfl
          rw [← hz]
          exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq a).symm
        rw [he, SSet.const_comp]
      have hid : IsCocartesianEdge A.p0
          (SSet.const (F.app (op ⦋0⦌) (nerveVertex a))) :=
        (isCocartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
      exact ⟨fun _ ↦ hf'.symm ▸ hid, by
        rw [← Category.assoc]
        exact A.isCocartesianEdge_comp_LE (hf'.symm ▸ hid)⟩
    · have hw : a.val.hi.val = a.val.lo.val + 1 := by
        have h := a.property
        change a.val.hi.val ≤ a.val.lo.val + 1 at h
        have hn : a.val.lo.val < a.val.hi.val := lt_of_le_of_ne a.val.le (fun h ↦ hdiag (Fin.ext h))
        omega
      let i := adjacentIci a.val hw
      have : IsIso (nerveMap i) := isIso_adjacentIci _ _
      have hs (z : Set.Ici a.val) : ∃ u, i.obj u = z := by
        obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
          ((nerveMap i).app (op ⦋0⦌))).2 (nerveVertex z)
        exact ⟨u.obj 0, congrArg (fun q : (nerve ↥(Set.Ici a.val)) _⦋0⦌ ↦ q.obj 0) hu⟩
      obtain ⟨u, hu⟩ := hs ⟨a.val, Set.self_mem_Ici⟩
      obtain ⟨v, hv⟩ := hs ⟨b.val, Set.mem_Ici.mpr (leOfHom f)⟩
      have huv : u ≤ v := (adjacent_le_iff a.val hw _ _).1 (by
        exact le_of_eq hu |>.trans ((show (⟨a.val, Set.self_mem_Ici⟩ : Set.Ici a.val) ≤
          ⟨b.val, Set.mem_Ici.mpr (leOfHom f)⟩ from leOfHom f).trans (le_of_eq hv.symm)))
      let g : u ⟶ v := homOfLE huv
      have huh : (adjacentIntervals a.val hw u).hi = a.val.hi :=
        congrArg (fun z : Set.Ici a.val ↦ z.val.hi) hu
      have hvh : (adjacentIntervals a.val hw v).hi = b.val.hi :=
        congrArg (fun z : Set.Ici a.val ↦ z.val.hi) hv
      let j := nerveSubsetMap
        (fun _ h ↦ shortIntervals_upper n h a.property : Set.Ici a.val ⊆ shortIntervals n)
      have he : nerveEdge g ≫ nerveMap i ≫ j = nerveEdge f := by
        rw [← Category.assoc, nerveEdge_comp_nerveMap, show j = nerveSubsetMap _ from rfl,
          nerveSubsetMap, nerveEdge_comp_nerveMap]
        apply SSet.yonedaEquiv.injective
        rw [show SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f from SSet.yonedaEquiv.apply_symm_apply _]
        refine (SSet.yonedaEquiv.apply_symm_apply _).trans ?_
        exact ComposableArrows.ext₁
          (Subtype.ext (congrArg (fun z : Set.Ici a.val ↦ z.val) hu))
          (Subtype.ext (congrArg (fun z : Set.Ici a.val ↦ z.val) hv)) (Subsingleton.elim _ _)
      have ha : nerveEdge f ≫ F = nerveEdge g ≫ D := by
        rw [← he, Category.assoc, Category.assoc]
        exact congrArg (nerveEdge g ≫ ·) (hadj a.val hw)
      refine ⟨fun h ↦ ha.symm ▸ (enrichedFiberDiagram_edges A D hD).1 _ _ g ?_, ?_⟩
      · apply Fin.ext
        have h' := congrArg Fin.val (huh.trans (h.trans hvh.symm))
        change a.val.lo.val + u.hi.val = a.val.lo.val + v.hi.val at h'
        omega
      · rw [← Category.assoc, ha, Category.assoc]
        exact (enrichedFiberDiagram_edges A D hD).2 _ _ g
  exact ⟨fun a b f ↦ (h a b f).1, fun a b f ↦ (h a b f).2⟩

private theorem exists_finalIntervalString (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌) (hy : IsFinal _ y)
    (n : DeltaOp.{u}) :
    ∃ x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌,
      IsFinal _ x ∧ ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1),
        nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x =
          A.strictStringDiagram G₀ hG₀ (deltaObj 1) y := by
  obtain ⟨F, hF, hd, ha⟩ := exists_shortIntervalDiagram A G₀ hG₀ n y
  obtain ⟨H, hH, hHF, hHe⟩ := exists_fullIntervalDiagram A F hF
    (shortIntervalDiagram_enriched A G₀ hG₀ F y ha) (exists_enrichedIntervalExtension A)
  have hHd : nerveMap (inclPo0Fiber n) ≫ H = SSet.const G₀ := by
    have h := congrArg (fun a ↦ (diagonalChart n).hom ≫ a) hd
    rw [← hHF, nerveSubsetMap_nerveSubsetInclusion_assoc, ← Category.assoc (diagonalChart n).hom,
      diagonalChart_hom, SSet.comp_const] at h
    exact h
  have hHa (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1) :
      nerveMap (adjacentIntervals w hw).monotone.functor ≫ H =
        A.strictStringDiagram G₀ hG₀ (deltaObj 1) y := by
    have h := ha w hw
    change (nerveMap (adjacentIci w hw) ≫ nerveSubsetMap _) ≫ F = _ at h
    rw [← hHF, Category.assoc (nerveMap (adjacentIci w hw)),
      nerveSubsetMap_nerveSubsetInclusion_assoc, ← Category.assoc (nerveMap (adjacentIci w hw))] at h
    exact h
  obtain ⟨x,hx⟩ := (strictStringDiagram_iff A G₀ hG₀ n H).2 ⟨hH,hHe,hHd⟩
  refine ⟨x, A.isFinal_strictFiber_q_G_of_adjacent G₀ hG₀ n x ?_, ?_⟩
  · intro w hw z hz
    rw [hx, hHa w hw] at hz
    rw [strictStringDiagram_injective A G₀ hG₀ _ hz]
    exact hy
  · intro w hw
    rw [hx, hHa w hw]

end HABook

end FinalIntervalStrings

section AdjacentRestriction

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj jPoFiber inclPo0Fiber)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (adjacentIntervals adjacentIntervals_projection
  adjacentIntervals_enriched adjacentIntervals_constant stringFamily_iff diagramOfString_app)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial


namespace HABook

set_option maxHeartbeats 500000 in
private theorem exists_adjacentRestriction (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {n : DeltaOp.{u}} (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1) :
    let q := A.q_G G₀ hG₀
    ∃ r : strictFiber q (nerveVertex n) ⟶ strictFiber q (nerveVertex (deltaObj 1)),
      ∀ x, A.strictStringDiagram G₀ hG₀ (deltaObj 1) (r.app (op ⦋0⦌) x) =
        nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x := by
  let K := A.EnrichedStringFiber G₀ n
  let f := uncurry (A.stringDiagram G₀ n)
  let i := nerveMap (adjacentIntervals w hw).monotone.functor
  obtain ⟨hf, hfe, hd⟩ := (stringFamily_iff A G₀ f).1 ⟨𝟙 _, by
    rw [Category.id_comp, curry_uncurry]⟩
  have hc (x : K _⦋0⦌) : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ i ▷ K =
      i ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
  have hff : (i ▷ K ≫ f) ≫ A.p0 =
      CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber (deltaObj 1)) := by
    rw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      adjacentIntervals_projection]
  have hfe' (x : K _⦋0⦌) :
      A.IsEnrichedFiberDiagram (deltaObj 1) (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ i ▷ K ≫ f) := by
    rw [← Category.assoc, hc, Category.assoc]
    exact adjacentIntervals_enriched A w hw _ (by
      rw [Category.assoc, hf, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) (hfe x)
  obtain ⟨r, hr⟩ := (stringFamily_iff A G₀ (i ▷ K ≫ f)).2
    ⟨hff, hfe', adjacentIntervals_constant A w hw f G₀ hd⟩
  let en := A.strictFiberQGIso G₀ hG₀ n
  let e₁ := A.strictFiberQGIso G₀ hG₀ (deltaObj 1)
  let r' := en.hom ≫ r ≫ e₁.inv
  refine ⟨r', fun x ↦ ?_⟩
  let y := en.hom.app (op ⦋0⦌) x
  have hy : e₁.hom.app (op ⦋0⦌) (r'.app (op ⦋0⦌) x) = r.app (op ⦋0⦌) y := by
    change ((en.hom ≫ r ≫ e₁.inv) ≫ e₁.hom).app (op ⦋0⦌) x = _
    rw [Category.assoc, Category.assoc, e₁.inv_hom_id, Category.comp_id]
    rfl
  change A.diagramOfString (e₁.hom.app (op ⦋0⦌) (r'.app (op ⦋0⦌) x)) =
    i ≫ A.diagramOfString y
  have hD : A.diagramOfString y = CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫ f := by
    have h := diagramOfString_app A (𝟙 K) y
    change A.diagramOfString y = _ at h
    rw [Category.id_comp] at h
    exact h
  rw [hy, diagramOfString_app A r, hr, uncurry_curry, hD, ← Category.assoc, hc, Category.assoc]

end HABook

end AdjacentRestriction

section FinalSection

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (adjacentIntervals)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SubcategoryLimitClosureComplete (exists_edge_invStruct_of_isFinal isFinal_of_invStruct)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial


namespace HABook

private theorem finalRestriction_of_final (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {n : DeltaOp.{u}} {x x' : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌}
    (hx : IsFinal _ x) (hx' : IsFinal _ x')
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (hy : IsFinal _ y) (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
    (hxy : A.strictStringDiagram G₀ hG₀ (deltaObj 1) y =
      nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x) :
    ∃ y' : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌,
      IsFinal _ y' ∧ A.strictStringDiagram G₀ hG₀ (deltaObj 1) y' =
        nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x' := by
  let Q := A.q_G G₀ hG₀
  have : InnerFibration Q :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (A.isCocartesianFibration_q_G G₀ hG₀)).1
  have (d : DeltaOp.{u}) : (strictFiber Q (nerveVertex d)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := Q) _
  obtain ⟨r, hr⟩ := exists_adjacentRestriction A G₀ hG₀ w hw
  have he : r.app (op ⦋0⦌) x = y :=
    strictStringDiagram_injective A G₀ hG₀ _ ((hr x).trans hxy.symm)
  obtain ⟨e, ⟨k⟩⟩ := exists_edge_invStruct_of_isFinal hx hx'
  refine ⟨r.app (op ⦋0⦌) x', ?_, hr x'⟩
  exact isFinal_of_invStruct (he.symm ▸ hy) (e.map r) ⟨k.map r⟩

set_option maxHeartbeats 500000 in
private theorem exists_finalStringSection (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌) (hy : IsFinal _ y) :
    let Q := A.q_G G₀ hG₀
    ∃ s : nerve DeltaOp.{u} ⟶ A.EndOpG G₀ hG₀,
      s ≫ Q = 𝟙 _ ∧ (s.app (op ⦋0⦌) (nerveVertex (deltaObj 1)) =
        (pullback.fst Q (SSet.const (nerveVertex (deltaObj 1)))).app (op ⦋0⦌) y) ∧
      ∀ (n : DeltaOp.{u}) (x : (strictFiber Q (nerveVertex n)) _⦋0⦌),
        (pullback.fst Q (SSet.const (nerveVertex n))).app (op ⦋0⦌) x =
          s.app (op ⦋0⦌) (nerveVertex n) → IsFinal _ x ∧
        ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
          (z : (strictFiber Q (nerveVertex (deltaObj 1))) _⦋0⦌),
          A.strictStringDiagram G₀ hG₀ (deltaObj 1) z =
            nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x →
          IsFinal _ z := by
  let Q := A.q_G G₀ hG₀
  have finals (n : DeltaOp.{u}) := exists_finalIntervalString A G₀ hG₀ y hy n
  obtain ⟨s, hs, hsF, hsOne⟩ := exists_fiberFinalSection A G₀ hG₀ y hy
    (fun n ↦ let ⟨x, hx, _⟩ := finals n; ⟨x,hx⟩)
  refine ⟨s, hs, hsOne, fun n x hx ↦ ?_⟩
  have hp : Q.app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveVertex n)) = nerveVertex n :=
    ConcreteCategory.congr_hom (congr_app hs _) _
  have he : (pullback.fst Q (SSet.const (nerveVertex n))).app (op ⦋0⦌)
      (strictFiberVertex Q (s.app (op ⦋0⦌) (nerveVertex n)) hp) =
      s.app (op ⦋0⦌) (nerveVertex n) := strictFiberVertex_fst _ _ _
  have hxx : x = strictFiberVertex Q (s.app (op ⦋0⦌) (nerveVertex n)) hp := by
    have hm : Mono (pullback.fst Q (SSet.const (nerveVertex n))) :=
      ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    apply (CategoryTheory.mono_iff_injective
      ((pullback.fst Q (SSet.const (nerveVertex n))).app (op ⦋0⦌))).1
      ((NatTrans.mono_iff_mono_app _).1 hm _)
    exact hx.trans he.symm
  have hfin : IsFinal _ x := hxx.symm ▸ (isFiberFinal_iff Q hp).1 (hsF n)
  refine ⟨hfin, fun w hw z hz ↦ ?_⟩
  obtain ⟨v, hv, hd⟩ := finals n
  obtain ⟨z', hz', hzd⟩ :=
    finalRestriction_of_final A G₀ hG₀ hv hfin y hy w hw (hd w hw).symm
  have hzz := strictStringDiagram_injective A G₀ hG₀ _ (hzd.trans hz.symm)
  exact hzz ▸ hz'

end HABook

end FinalSection

section PlanarModuleSection

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp LMPlanar cutLM cutTrue cutFalse inclTrue inclFalse
  dropModNat LMPlanarHom)
open HABook.EndomorphismMonad (action actionIso actionIso_projection operatorIso planarBase
  fullCut cutBase inclTrue_fullCut)
open HASpec.BarrBeck
open HigherToposTheory.RelativeNerve
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open scoped Simplicial

namespace HABook

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def planarModuleDrop : planarBase.{u} ⋙ inclTrue ⟶ 𝟭 LMPlanar.{u} where
  app x := ⟨⟨fun _ ↦ rfl⟩, 𝟙 x.simplex⟩
  naturality _ _ _ := rfl

private abbrev planarActionMap (C D : SSet.{u}) :
    planarBase ⋙ (action C D).F0 ⟶ cutLM ⋙ (action C D).functor :=
  Functor.whiskerRight (Functor.whiskerRight planarModuleDrop cutLM) (action C D).functor

private def readPlanarModule {C D : SSet.{u}}
    (F : nerve DeltaOp.{u} ⟶ (action C D).M0)
    (hF : F ≫ (action C D).p0 = 𝟙 _) :
    nerve LMPlanar.{u} ⟶ ActFun C D :=
  let A := action C D
  let sq := isPullback_relativeNerveReindex planarBase A.F0
  sq.lift (nerveMap planarBase ≫ F) (𝟙 _)
    (by rw [Category.assoc, hF, Category.comp_id, Category.id_comp]) ≫
      relativeNerveMap (planarActionMap C D) ≫
      relativeNerveReindex cutLM A.functor ≫ (actionIso C D).inv

private theorem readPlanarModule_over {C D : SSet.{u}}
    (F : nerve DeltaOp.{u} ⟶ (action C D).M0) (hF : F ≫ (action C D).p0 = 𝟙 _) :
    readPlanarModule F hF ≫ ActFunProj C D = fullCut := by
  have hInv : (actionIso C D).inv ≫ ActFunProj C D =
      relativeNerveProjection (action C D).functor ≫ operatorIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, actionIso_projection, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [readPlanarModule, Category.assoc, Category.assoc, Category.assoc, hInv,
    ← Category.assoc (relativeNerveReindex cutLM _),
    (isPullback_relativeNerveReindex cutLM (action C D).functor).w, Category.assoc,
    ← Category.assoc (relativeNerveMap (planarActionMap C D)), relativeNerveMap_projection,
    ← Category.assoc, IsPullback.lift_snd, Category.id_comp]

private theorem restrict_planarActionMap_true (C D : SSet.{u}) :
    relativeNerveReindex inclTrue (planarBase ⋙ (action C D).F0) ≫
      relativeNerveMap (planarActionMap C D) ≫
      relativeNerveReindex cutLM (action C D).functor =
    relativeNerveReindex cutTrue (action C D).functor := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change Simplex (inclTrue ⋙ planarBase ⋙ (action C D).F0) d.unop.len at x
  apply RelativeNerve.Simplex.ext_value
  · rfl
  · intro i
    have hh (n : DeltaOp.{u}) : planarModuleDrop.app (inclTrue.obj n) = 𝟙 (inclTrue.obj n) := rfl
    change HEq ((x.value i) ≫ (action C D).functor.map
      (cutLM.map (planarModuleDrop.app (inclTrue.obj (x.base.obj i))))) (x.value i)
    have h : (action C D).functor.map (cutLM.map
        (planarModuleDrop.app (inclTrue.obj (x.base.obj i)))) = 𝟙 _ := by
      change (action C D).functor.map (cutLM.map (𝟙 (inclTrue.obj (x.base.obj i)))) = _
      exact ((congrArg (action C D).functor.map (cutLM.map_id _)).trans ((action C D).functor.map_id _))
    exact heq_of_eq ((congrArg (x.value i ≫ ·) h).trans (Category.comp_id _))

private theorem readPlanarModule_true {C D : SSet.{u}}
    (F : nerve DeltaOp.{u} ⟶ (action C D).M0) (hF : F ≫ (action C D).p0 = 𝟙 _) :
    nerveMap inclTrue ≫ readPlanarModule F hF ≫ (actionIso C D).hom =
      F ≫ relativeNerveReindex cutTrue (action C D).functor := by
  let A := action C D
  let sq := isPullback_relativeNerveReindex planarBase A.F0
  let F' := sq.lift (nerveMap planarBase ≫ F) (𝟙 _)
    (by rw [Category.assoc, hF, Category.comp_id, Category.id_comp])
  have hb : nerveMap inclTrue ≫ nerveMap planarBase = 𝟙 _ := rfl
  have hp : nerveMap inclTrue ≫ F' = F ≫ relativeNerveReindex inclTrue (planarBase ⋙ A.F0) := by
    apply sq.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, hb, Category.id_comp]
      have ht : relativeNerveReindex inclTrue (planarBase ⋙ A.F0) ≫
          relativeNerveReindex planarBase A.F0 = 𝟙 _ := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        exact RelativeNerve.Simplex.ext_value rfl (fun _ ↦ HEq.rfl)
      exact ((Category.assoc _ _ _).trans
        ((congrArg (F ≫ ·) ht).trans (Category.comp_id _))).symm
    · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id]
      exact ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·)
        (isPullback_relativeNerveReindex inclTrue (planarBase ⋙ A.F0)).w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap inclTrue) hF).trans
          (Category.id_comp _))))).symm
  change nerveMap inclTrue ≫
    (F' ≫ relativeNerveMap (planarActionMap C D) ≫
      relativeNerveReindex cutLM A.functor ≫ (actionIso C D).inv) ≫
      (actionIso C D).hom = _
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc (nerveMap inclTrue), hp, Category.assoc, restrict_planarActionMap_true]

end

end HABook

end PlanarModuleSection

section AmbientRestrictionBoundary

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open HigherAlgebra (FinitePointed)
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck (cutLM LMPlanar)
open HigherAlgebra.BarrBeck.CutReplacement
open HABook.WeakApproximationAlgebra (IsAlgebra)
open HASpec.BarrBeck
open HABook.EndomorphismMonad (fullCut replacedCut fullCut_fac fullCut_fib hasProjectionCut hasActiveCut
  isOperad_lm unaryCut)
open HigherToposTheory.SimplicialMap
open scoped Simplicial

namespace HABook

private theorem ambientRestrictionBoundary (X : SSet.{u}) [X.Quasicategory]
    (q : X ⟶ FinitePointed.nerve.{u}) (hq : IsInfinityOperad q) :
    let O := mapsOverSubcomplex lmMap q (IsOperadMap lmMap q)
    let R' := mapsOverSubcomplex (replacedCut ≫ lmMap) q (IsAlgebra lmMap replacedCut q)
    ∃ θ : (O : SSet.{u}) ⟶ (R' : SSet.{u}),
      θ ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre replacedCut).app X ∧
      categoricalEquivalences θ := by
  have hl := HasActiveCartesianLifts.hasContractibleInertFactorizations _ _ isOperad_lm.1 hasActiveCut
  have hunary : categoricalEquivalences (nerveFiberMap replacedCut (p := lmMap.{u}) rfl
      (FinitePointed.obj 1)) :=
    (FinitePointed.categoricalEquivalences_nerveFiberMap_one_comp_iff lmMap
      (i := nerveMap (incl cutLM)) (g := replacedCut) rfl
        (incl_nerve cutLM).categoricalEquivalences).1 (fullCut_fac.symm ▸ unaryCut)
  obtain ⟨θ, hθ, hθe, _⟩ := HABook.weakApproximationAlgebraEquivalence.{u}.1 _ _ lmMap q
    isOperad_lm hq _ replacedCut fullCut_fib hasProjectionCut hl
  exact ⟨θ, hθ, (hθe (IsCategoricalEquivalence.of_categoricalEquivalences _ hunary)).categoricalEquivalences⟩

end HABook

end AmbientRestrictionBoundary

section FixedAmbientDescent

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open HigherAlgebra (FinitePointed)
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck.CutReplacement (R)
open HABook.WeakApproximationAlgebra (IsAlgebra)
open HABook.EndomorphismMonad (replacedCut isOperad_lm actionFibration overMap_eq)
open HASpec.BarrBeck
open HigherToposTheory.SimplicialMap
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem isClosedUnderIsomorphisms_replacedAlgebra (X : SSet.{u}) [X.Quasicategory]
    (q : X ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms fun v :
      (FunOver (replacedCut.{u} ≫ lmMap) q).HomotopyCategory ↦
      IsAlgebra lmMap replacedCut q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv v)).left := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  have : (Over.mk q).left.Quasicategory := inferInstanceAs X.Quasicategory
  refine ⟨fun {a b} e ha ↦ ?_⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso
    (F := HomotopyCategory.objEquiv a) (G := HomotopyCategory.objEquiv b) e
  let W := (overMappingSpaceVertexEquiv (Over.mk (replacedCut.{u} ≫ lmMap)) (Over.mk q)
    (HomotopyCategory.objEquiv b))
  refine ⟨W.w, fun c N hN j g h₀ hg hc ↦ ⟨?_, ?_⟩⟩
  · refine ⟨_,_,FinitePointed.ρ N j, ?_, FinitePointed.isInert_ρ _ _⟩
    exact (Category.assoc g W.left q).trans ((congrArg (g ≫ ·) W.w).trans hg)
  · exact (isCocartesianEdge_comp_iff_of_homotopy (q := q) H hH g).1
      (ha.2 c N hN j g h₀ hg hc).2

set_option maxHeartbeats 1500000 in
private theorem fixedAmbientDescent (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    let p : ActFun C D ⟶ LM.{u} := ActFunProj C D
    let Q := IsOperadMap lmMap (p ≫ lmMap)
    let P := IsAlgebra lmMap replacedCut (p ≫ lmMap)
    ∃ θ : (mapsOverSubcomplex (𝟙 LM.{u}) p Q : SSet.{u}) ⟶
      (mapsOverSubcomplex replacedCut p P : SSet.{u}),
      θ ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre replacedCut).app (ActFun C D) ∧
      categoricalEquivalences θ := by
  dsimp only
  obtain ⟨ht,hAct⟩ := actionFibration C D
  have hp := hAct.1
  let p : ActFun C D ⟶ LM.{u} := ActFunProj C D
  let X := ActFun C D
  let q := p ≫ lmMap
  have : X.Quasicategory := ht
  have : InnerFibration lmMap.{u} := (innerFibration_nerve_iff_quasicategory lmMap.{u}).2 inferInstance
  have hOp : IsOperadMap q lmMap p := ⟨rfl, fun e h ↦
    ((isOperad_lm.1.isInertEdge_comp_iff hp).1 h).1⟩
  have ha : IsOperadMap lmMap lmMap (𝟙 LM.{u}) := IsOperadMap.id _
  have : ObjectProperty.IsClosedUnderIsomorphisms fun v :
      (FunOver (replacedCut.{u} ≫ lmMap) q).HomotopyCategory ↦
      IsAlgebra lmMap replacedCut q
        (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv v)).left :=
    isClosedUnderIsomorphisms_replacedAlgebra X q
  obtain ⟨f,hf,ef⟩ := ambientRestrictionBoundary X q (show IsInfinityOperad q from hAct.2.1)
  obtain ⟨g,hg,eg⟩ := ambientRestrictionBoundary LM lmMap isOperad_lm
  have hh (a : LM.{u} ⟶ LM.{u}) (ha : a = 𝟙 _) :
      ∃ θ : (mapsOverSubcomplex a p (IsOperadMap lmMap q) : SSet.{u}) ⟶
        (mapsOverSubcomplex (replacedCut ≫ a) p (IsAlgebra lmMap replacedCut q) : SSet.{u}),
          θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre replacedCut).app X ∧
          categoricalEquivalences θ := by
    subst a
    have aux {a : LM.{u} ⟶ FinitePointed.nerve.{u}}
        {a' : nerve R.{u} ⟶ FinitePointed.nerve.{u}}
        (h : a = lmMap) (h' : a' = replacedCut ≫ lmMap) :
        ∃ f' : (mapsOverSubcomplex a q (IsOperadMap lmMap q) : SSet.{u}) ⟶
          (mapsOverSubcomplex a' q (IsAlgebra lmMap replacedCut q) : SSet.{u}),
          f' ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre replacedCut).app X ∧
          categoricalEquivalences f' := by
      subst a; subst a'
      exact ⟨f,hf,ef⟩
    have aux' {a : LM.{u} ⟶ FinitePointed.nerve.{u}}
        {b : nerve R.{u} ⟶ FinitePointed.nerve.{u}}
        (h : a = lmMap) (h' : b = replacedCut ≫ lmMap) :
        ∃ g' : (mapsOverSubcomplex a lmMap (IsOperadMap lmMap lmMap) : SSet.{u}) ⟶
          (mapsOverSubcomplex b lmMap (IsAlgebra lmMap replacedCut lmMap) : SSet.{u}),
          g' ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre replacedCut).app LM ∧
          categoricalEquivalences g' := by
      subst a; subst b
      exact ⟨g,hg,eg⟩
    have h₁ : 𝟙 LM.{u} ≫ lmMap = lmMap := Category.id_comp _
    have h₂ : (replacedCut.{u} ≫ 𝟙 _) ≫ lmMap = replacedCut ≫ lmMap :=
      congrArg (fun f : nerve R.{u} ⟶ LM.{u} ↦ f ≫ lmMap.{u}) (Category.comp_id replacedCut.{u})
    obtain ⟨f',hf',ef'⟩ := aux h₁ h₂
    obtain ⟨g',hg',eg'⟩ := aux' h₁ h₂
    have hQ (F : LM.{u} ⟶ X) (hF : IsOperadMap lmMap q F) :
        IsOperadMap lmMap lmMap (F ≫ p) := hF.comp hOp
    have hP (F : nerve R.{u} ⟶ X) (hF : IsAlgebra lmMap replacedCut q F) :
        IsAlgebra lmMap replacedCut lmMap (F ≫ p) :=
      ⟨(Category.assoc _ _ _).trans hF.1, fun c N hN j e h₀ h₁' he ↦
        (Category.assoc e F p) ▸ hOp.2 (e ≫ F) (hF.2 c N hN j e h₀ h₁' he)⟩
    have I₁ : ObjectProperty.IsClosedUnderIsomorphisms fun z :
        (FunOver (𝟙 LM.{u} ≫ lmMap) q).HomotopyCategory ↦
        IsOperadMap lmMap q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv z)).left := by
      generalize h : 𝟙 LM.{u} ≫ lmMap = k
      rw [← h, Category.id_comp]
      exact isClosedUnderIsomorphisms_operadMapProperty
    have I₂ : ObjectProperty.IsClosedUnderIsomorphisms fun z :
        (FunOver ((replacedCut.{u} ≫ 𝟙 _) ≫ lmMap) q).HomotopyCategory ↦
        IsAlgebra lmMap replacedCut q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv z)).left := by
      generalize h : (replacedCut.{u} ≫ 𝟙 _) ≫ lmMap = k
      rw [← h, Category.comp_id]
      exact isClosedUnderIsomorphisms_replacedAlgebra X q
    exact exists_categoricalEquivalences_mapsOverRestriction
      ((isCategoricalFibration_iff_categoricalFibrations p).2 hp.categoricalFibrations)
      replacedCut hQ hP ha hf' hg' ef' eg'
  obtain ⟨m,hm,em⟩ := hh (𝟙 _) rfl
  have h (b : nerve R.{u} ⟶ LM.{u}) (hb : b = replacedCut ≫ 𝟙 _) :
      ∃ θ : (mapsOverSubcomplex (𝟙 LM.{u}) p (IsOperadMap lmMap q) : SSet.{u}) ⟶
        (mapsOverSubcomplex b p (IsAlgebra lmMap replacedCut q) : SSet.{u}),
        θ ≫ mapsOverInclusion _ _ _ =
          mapsOverInclusion _ _ _ ≫ (pre replacedCut).app X ∧ categoricalEquivalences θ := by
    subst b
    exact ⟨m,hm,em⟩
  exact h replacedCut (Category.comp_id _).symm

end HABook

end FixedAmbientDescent

section PrescribedAmbientModule

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra (FinitePointed)
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck (DeltaOp LMPlanar cutLM deltaObj inclTrue)
open HigherAlgebra.BarrBeck.CutReplacement (R incl)
open HABook.WeakApproximationAlgebra (IsAlgebra)
open HABook.EndomorphismMonad (replacedCut fullCut fullCut_fac actionFibration cutBase cutBase_zero
  inclTrue_fullCut overMap_eq)
open HASpec.BarrBeck
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open HigherToposTheory.SimplicialMap
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private abbrev moduleColor : (Δ[0] : SSet.{u}) ⟶ LM.{u} :=
  SSet.const (nerveEquiv.symm objM)

private noncomputable abbrev moduleColorCut : (Δ[0] : SSet.{u}) ⟶ nerve R.{u} :=
  SSet.const (nerveVertex ((incl cutLM).obj (inclTrue.obj (deltaObj 0))))

private theorem moduleColorCut_over : moduleColorCut.{u} ≫ replacedCut = moduleColor := by
  let f : (Δ[0] : SSet.{u}) ⟶ nerve DeltaOp.{u} := SSet.const (nerveVertex (deltaObj 0))
  have h₁ : moduleColorCut.{u} = (f ≫ nerveMap inclTrue) ≫ nerveMap (incl cutLM) := by
    rw [show moduleColorCut.{u} = _ from rfl]
    change _ = (SSet.const (nerveVertex (deltaObj.{u} 0)) ≫ nerveMap inclTrue) ≫ _
    rw [SSet.const_comp, SSet.const_comp]
    rfl
  calc
    moduleColorCut.{u} ≫ replacedCut = (f ≫ nerveMap inclTrue) ≫
        (nerveMap (incl cutLM) ≫ replacedCut) :=
      (congrArg (· ≫ replacedCut) h₁).trans (Category.assoc _ _ _)
    _ = f ≫ cutBase := by rw [fullCut_fac, Category.assoc, inclTrue_fullCut]
    _ = moduleColor := (SSet.const_comp _ _).trans (congrArg SSet.const cutBase_zero)

private theorem fixedModuleAmbientRestriction (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (t : (Δ[0] : SSet.{u}) ⟶ ActFun C D) (ht : t ≫ ActFunProj C D = moduleColor) :
    let p := ActFunProj C D
    let Q := IsOperadMap lmMap (p ≫ lmMap)
    let P := IsAlgebra lmMap replacedCut (p ≫ lmMap)
    let d := mapsOverInclusion (𝟙 LM.{u}) p Q
    let d' := mapsOverInclusion replacedCut p P
    let T := pullback (d ≫ (pre moduleColor).app _) (functionSpaceDiagramPoint t)
    let T' := pullback (d' ≫ (pre moduleColorCut).app _) (functionSpaceDiagramPoint t)
    ∃ m : T ⟶ T', m ≫ pullback.fst _ _ ≫ d' =
      pullback.fst _ _ ≫ d ≫ (pre replacedCut).app _ ∧ categoricalEquivalences m := by
  dsimp only
  obtain ⟨θ,hθ,eθ⟩ := fixedAmbientDescent C D
  obtain ⟨htot,hp,_,_⟩ := actionFibration C D
  let p := ActFunProj C D
  let X := ActFun C D
  let q := p ≫ lmMap
  let i := moduleColor.{u}
  let i' := moduleColorCut.{u}
  let Q := IsOperadMap lmMap q
  let P := IsAlgebra lmMap replacedCut q
  have : X.Quasicategory := htot
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have : Mono i' := stdSimplex.isTerminalObj₀.mono_from i'
  have hi : i ≫ 𝟙 _ = i := Category.comp_id _
  have hi' : i' ≫ replacedCut = i := moduleColorCut_over
  have : ObjectProperty.IsClosedUnderIsomorphisms fun a :
      (FunOver (𝟙 LM.{u}) p).HomotopyCategory ↦
      Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv a)).left := by
    have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    have : (FunOver (𝟙 LM.{u}) p).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
    have : ObjectProperty.IsClosedUnderIsomorphisms fun a :
        (FunOver lmMap.{u} q).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv a)).left :=
      isClosedUnderIsomorphisms_operadMapProperty
    have h := isClosedUnderIsomorphisms_mapsOver_comp (g := 𝟙 X) (a := 𝟙 LM.{u}) (p := p)
      (c := lmMap) (b := lmMap) (Category.id_comp _) (Category.id_comp _) (Q := Q)
    exact (congrArg ObjectProperty.IsClosedUnderIsomorphisms
      (funext fun _ ↦ congrArg Q (Category.comp_id _))).mp h
  have : ObjectProperty.IsClosedUnderIsomorphisms fun a :
      (FunOver replacedCut p).HomotopyCategory ↦
      P (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv a)).left := by
    have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    have : (FunOver replacedCut p).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
    have := isClosedUnderIsomorphisms_replacedAlgebra X q
    have h := isClosedUnderIsomorphisms_mapsOver_comp (g := 𝟙 X) (a := replacedCut) (p := p)
      (c := lmMap) rfl (Category.id_comp _) (Q := IsAlgebra lmMap replacedCut q)
    exact (congrArg ObjectProperty.IsClosedUnderIsomorphisms
      (funext fun _ ↦ congrArg P (Category.comp_id _))).mp h
  let V := mapsOverSubcomplex i p (fun _ ↦ True)
  have hV : (𝟙 (V : SSet.{u})) ≫ mapsOverInclusion i p (fun _ ↦ True) =
      mapsOverInclusion i p (fun _ ↦ True) ≫ (pre (𝟙 (Δ[0] : SSet.{u}))).app X := by
    rw [Category.id_comp, pre_id]
    exact (Category.comp_id _).symm
  have hcomm : i' ≫ replacedCut = 𝟙 (Δ[0] : SSet.{u}) ≫ i := hi'.trans (Category.id_comp _).symm
  obtain ⟨m,hm,em⟩ := exists_categoricalEquivalences_precompositionFibers
    hp.categoricalFibrations i i' (𝟙 _) replacedCut hcomm hi hi'
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    hθ hV eθ (categoricalEquivalences.id_mem _) t ht trivial
  have aux {t' : (Δ[0] : SSet.{u}) ⟶ X} (h : t' = 𝟙 _ ≫ t) :
      ∃ m : pullback (mapsOverInclusion (𝟙 LM.{u}) p Q ≫ (pre i).app X)
          (functionSpaceDiagramPoint t) ⟶
        pullback (mapsOverInclusion replacedCut p P ≫ (pre i').app X)
          (functionSpaceDiagramPoint t'),
        m ≫ pullback.fst _ _ ≫ mapsOverInclusion replacedCut p P =
        pullback.fst _ _ ≫ mapsOverInclusion (𝟙 LM.{u}) p Q ≫ (pre replacedCut).app X ∧
        categoricalEquivalences m := by subst t'; exact ⟨m,hm,em⟩
  exact aux (Category.id_comp _).symm

end HABook

end PrescribedAmbientModule

section PlanarUnaryProjection

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open HigherAlgebra (FinitePointed)
open HigherAlgebra.BarrBeck (DeltaOp LMPlanar cutLM cutLMList cutTrue cutFalse deltaObj
  lmForget lmToAssoc)
open HABook.EndomorphismMonad (planarBase)
open HigherAlgebra.BarrBeck.CutUnary (target_proj start_proj word_proj)
open scoped Simplicial

namespace HABook

private theorem planarProjection_shape {x y : LMPlanar.{u}} (f : x ⟶ y)
    (j : ULift.{u} (Fin ((cutLM ⋙ lmForget).obj x).arity))
    (hf : ComposableArrows.mk₁ ((cutLM ⋙ lmForget).map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ ((cutLM ⋙ lmForget).obj x) j)) :
    (y.isMod = true ∧ y.simplex = deltaObj 0 ∧
      ∀ k, (f.hom.down k).val = x.simplex.len.down + k.val) ∨
    (y.isMod = false ∧ y.simplex = deltaObj 1 ∧
      ∀ k, (f.hom.down k).val = j.down.val + k.val) := by
  have hy := target_proj (f := cutLM.map f) (i := j) hf
  have he (i : ULift.{u} (Fin ((cutLM ⋙ lmForget).obj y).arity)) :
      cutLMList f i = [j] := by
    exact HigherAlgebra.BarrBeck.CutUnary.proj_list (f := cutLM.map f) (i := j) hf i
  have hs := start_proj (i := j) hf
  have hary : ((cutLM ⋙ lmForget).obj y).arity = 1 :=
    congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦ (a.obj 1).arity) hf
  rcases x with ⟨X,a⟩
  rcases y with ⟨Y,b⟩
  cases Y
  · have hb : b.len.down = 1 := hary
    have he' : b = deltaObj 1 := by
      cases b with | mk n => exact congrArg HigherAlgebra.BarrBeck.DeltaOp.mk (ULift.down_injective hb)
    subst b
    refine .inr ⟨rfl,rfl,fun k ↦ ?_⟩
    have hstart : (f.hom.down 0).val = j.down.val := hs
    let i : ULift.{u} (Fin 1) := ⟨0⟩
    have hl := congrArg List.length (he i)
    cases X
    · change (HigherAlgebra.BarrBeck.finRangeIco a.len.down (f.hom.down 0).val (f.hom.down 1).val (by have h := (f.hom.down 1).isLt; exact Nat.le_of_lt_succ h)).length = 1 at hl
      rw [HigherAlgebra.BarrBeck.length_finRangeIco] at hl
      have hm := f.hom.down.monotone (show (0 : Fin 2) ≤ 1 by decide)
      fin_cases k
      · exact hstart.trans (Nat.add_zero _).symm
      · change (f.hom.down 1).val = j.down.val + 1
        have hm' := Fin.le_iff_val_le_val.1 hm
        omega
    · change (HigherAlgebra.BarrBeck.finRangeIco (a.len.down + 1) (f.hom.down 0).val (f.hom.down 1).val (by
        have h := (f.hom.down 1).isLt
        change (f.hom.down 1).val < a.len.down + 1 at h
        exact (Nat.le_of_lt h))).length = 1 at hl
      rw [HigherAlgebra.BarrBeck.length_finRangeIco] at hl
      have hm := f.hom.down.monotone (show (0 : Fin 2) ≤ 1 by decide)
      fin_cases k
      · exact hstart.trans (Nat.add_zero _).symm
      · change (f.hom.down 1).val = j.down.val + 1
        have hm' := Fin.le_iff_val_le_val.1 hm
        omega
  · have hb : b.len.down + 1 = 1 := hary
    have hb' : b.len.down = 0 := Nat.add_right_cancel hb
    have he' : b = deltaObj 0 := by
      cases b with
      | mk n =>
        exact congrArg HigherAlgebra.BarrBeck.DeltaOp.mk (ULift.down_injective hb')
    subst b
    refine .inl ⟨rfl,rfl,fun k ↦ ?_⟩
    have hX : X = true := f.colorLe.down rfl
    subst X
    let i : ULift.{u} (Fin 1) := ⟨0⟩
    have hl := congrArg List.length (he i)
    change (HigherAlgebra.BarrBeck.finRangeIco (a.len.down + 1) (f.hom.down 0).val (a.len.down + 1) (le_refl _)).length = 1 at hl
    rw [HigherAlgebra.BarrBeck.length_finRangeIco] at hl
    have hk : k = 0 := by
      apply Fin.ext
      have h := k.isLt
      change k.val < 1 at h
      change k.val = 0
      omega
    subst k
    change (f.hom.down 0).val = a.len.down + 0
    have hi := (f.hom.down 0).isLt
    omega

end HABook

end PlanarUnaryProjection

section ReplacedPlanarAlgebra

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open HomotopicalAlgebra
open HigherAlgebra (FinitePointed isEquivalenceEdge_iff_nonempty_invStruct)
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck (cutLM LMPlanar)
open HigherAlgebra.BarrBeck.CutReplacement
open HABook.WeakApproximationAlgebra (IsAlgebra)
open HABook.EndomorphismMonad (fullCut replacedCut fullCut_fac opInv isOperadMap_iso isOperad_lm)
open HASpec.BarrBeck
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
private theorem extends_over_replacedCut {X : SSet.{u}} (p : X ⟶ LM.{u})
    (hp : IsCocartesianFibration p) (F : nerve LMPlanar.{u} ⟶ X) (hF : F ≫ p = fullCut) :
    ∃ H : nerve R.{u} ⟶ X, H ≫ p = replacedCut ∧ nerveMap (incl cutLM) ≫ H = F := by
  let i := nerveMap (incl cutLM.{u})
  have : Mono i := by
    exact ReedyStage.mono_nerveMap_of_obj_injective (incl cutLM) (fun _ _ h ↦ congrArg Relabel.src h)
  let : ModelCategory SSet.{u} := joyalModelCategory
  have htriv : trivialCofibrations SSet.{u} i := by
    apply (mem_trivialCofibrations_iff i).2
    rw [cofibration_iff, weakEquivalence_iff, joyalModelCategory_classes.1,
      joyalModelCategory_classes.2.1]
    exact ⟨inferInstance, (incl_nerve cutLM).categoricalEquivalences⟩
  have hp' := hp.categoricalFibrations
  rw [← joyalModelCategory_classes.2.2, ← trivialCofibrations_rlp] at hp'
  let sq : CommSq F i p replacedCut := ⟨hF.trans fullCut_fac.symm⟩
  have hl : sq.HasLift := (hp' i htriv).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

set_option maxHeartbeats 1500000 in
private theorem isAlgebra_replacedCut_of_planar {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ LM.{u}) (hp : IsCocartesianFibration p)
    (F : nerve LMPlanar.{u} ⟶ X)
    (H : nerve R.{u} ⟶ X) (hH : H ≫ p = replacedCut)
    (hHF : nerveMap (incl cutLM) ≫ H = F)
    (hproj : ∀ {x y : LMPlanar.{u}} (g : x ⟶ y)
      (j : ULift.{u} (Fin ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).obj x).arity)),
      ComposableArrows.mk₁ ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).map g) =
        ComposableArrows.mk₁ (FinitePointed.ρ ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).obj x) j) →
      IsCocartesianEdge p (nerveEdge g ≫ F)) :
    IsAlgebra lmMap replacedCut (p ≫ lmMap) H := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have hop : replacedCut ≫ lmMap = nerveMap V := by
    rw [replacedCut, Category.assoc, opInv]
    rfl
  refine ⟨(Category.assoc _ _ _).symm.trans (congrArg (· ≫ lmMap) hH), ?_⟩
  intro c N hN j e hs hb hc
  obtain ⟨x,y,f,rfl⟩ := repr e
  have hx : c = nerveVertex x := by
    rw [δ_one_nerveEdge] at hs
    exact const_vertex_injective hs.symm
  subst c
  have hNx : V.obj x = N := by
    rw [hop] at hN
    exact congrArg (fun t : (nerve FinitePointed.{u}) _⦋0⦌ ↦ t.obj 0) hN
  subst N
  have hq' : ComposableArrows.mk₁ (V.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ (V.obj x) j) := by
    rw [hop, nerveEdge_comp_nerveMap] at hb
    exact (SSet.yonedaEquiv (X := nerve FinitePointed.{u}) (n := ⦋1⦌)).symm.injective hb
  have hy : (V.obj y).arity = 1 :=
    congrArg (fun t : ComposableArrows FinitePointed.{u} 1 ↦ (t.obj 1).arity) hq'
  obtain ⟨y',rfl⟩ := unary_canonical y hy
  let s : x ≅ (incl cutLM).obj x.src := by
    refine ⟨𝟙 x.src, 𝟙 x.src, ?_, ?_⟩ <;>
      change 𝟙 x.src ≫ 𝟙 x.src = 𝟙 x.src <;>
      exact Category.id_comp _

  let g : x.src ⟶ y' := f
  have hf : s.hom ≫ (incl cutLM).map g = f := by
    change 𝟙 x.src ≫ g = f
    exact Category.id_comp _
  let σ := HigherAlgebra.BarrBeck.lmForget.mapIso x.lab
  obtain ⟨k,hk⟩ := rho_relabel σ j
  have hρ : ComposableArrows.mk₁ ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).map g) =
      ComposableArrows.mk₁ (FinitePointed.ρ _ k) := by
    have hg := hq'
    change ComposableArrows.mk₁ (HigherAlgebra.BarrBeck.lmForget.map
      (x.lab.hom ≫ cutLM.map g ≫ 𝟙 _)) =
        ComposableArrows.mk₁ (FinitePointed.ρ (HigherAlgebra.BarrBeck.lmForget.obj x.dst) j) at hg
    rw [Category.comp_id, CategoryTheory.Functor.map_comp, ← hk] at hg
    have aux {A B C E : FinitePointed.{u}} (h : A ≅ B) (u : B ⟶ C) (v : B ⟶ E)
        (he : ComposableArrows.mk₁ (h.hom ≫ u) = ComposableArrows.mk₁ (h.hom ≫ v)) :
        ComposableArrows.mk₁ u = ComposableArrows.mk₁ v := by
      have hw : C = E := congrArg (fun z ↦ z.obj 1) he
      subst E
      exact congrArg ComposableArrows.mk₁ ((cancel_epi h.hom).1 (edge_eq _ _ he))
    exact aux σ _ _ hg
  have hpg : IsCocartesianEdge p (nerveEdge ((incl cutLM).map g) ≫ H) := by
    rw [← nerveEdge_comp_nerveMap, Category.assoc, hHF]
    exact hproj g k hρ
  have hps : IsCocartesianEdge p (nerveEdge s.hom ≫ H) := by
    have : IsIso s.hom := s.isIso_hom
    let g' := (nerve.edgeMk s.hom).map H
    have : IsIso (SSet.HomotopyCategory.homMk g') := isIso_homMk_edgeMk_map H s.hom
    change IsCocartesianEdge p (nerveEdge s.hom ≫ H)
    rw [← symm_edgeMk_map H s.hom]
    exact isCocartesianEdge_of_isIso_homMk p g'
  have hpc : IsCocartesianEdge p (nerveEdge f ≫ H) := by
    obtain ⟨τ⟩ := nonempty_compStruct_map H hf
    have h₁ := (symm_edgeMk_map H s.hom).symm ▸ hps
    have h₂ := (symm_edgeMk_map H ((incl cutLM).map g)).symm ▸ hpg
    rw [← symm_edgeMk_map H f]
    exact (isCocartesianEdge_iff_of_compStruct τ h₁).1 h₂
  have hb' : (nerveEdge f ≫ H) ≫ (p ≫ lmMap) = nerveEdge (FinitePointed.ρ (V.obj x) j) := by
    rw [Category.assoc, ← Category.assoc H, hH]
    exact hb
  have hin : FinitePointed.IsInert (V.map f) := by
    have aux {A B E : FinitePointed.{u}} (g : A ⟶ B) (g' : A ⟶ E)
        (hh : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g')
        (hi : FinitePointed.IsInert g') : FinitePointed.IsInert g := by
      have he : B = E := congrArg (fun s ↦ s.obj 1) hh
      subst E
      rwa [edge_eq _ _ hh]
    exact aux _ _ hq' (FinitePointed.isInert_ρ _ _)
  have ha : IsInertEdge HigherAlgebra.BarrBeck.lmMap (nerveEdge (U.map f)) := by
    let : HigherAlgebra.BarrBeck.lmForget.IsStronglyCocartesian
        (HigherAlgebra.BarrBeck.lmForget.map (U.map f)) (U.map f) :=
      HigherAlgebra.BarrBeck.isStronglyCocartesian_lm_of_inert (U.map f) hin
    refine ⟨⟨_,_,_,nerveEdge_comp_nerveMap _ _,hin⟩, ?_⟩
    exact isCocartesianEdge_nerveMap HigherAlgebra.BarrBeck.lmForget (U.map f)
  have hip : IsInertEdge lmMap (nerveEdge f ≫ H ≫ p) := by
    rw [hH, replacedCut, ← Category.assoc, nerveEdge_comp_nerveMap]
    exact (isOperadMap_iso HigherAlgebra.BarrBeck.lmMap lmMap
      HABook.EndomorphismMonad.operatorIso.symm opInv).2 _ ha
  exact (isOperad_lm.1.isInertEdge_comp_iff hp).2 ⟨hip,hpc⟩

end HABook

end ReplacedPlanarAlgebra

section IntervalPullbackCylinder

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp PoOp PoFiber πPo πPo0 jPo poFiberToPo jPoFiber poCartObj poCartLift Po0Fiber
  inclPo0 inclPo0Fiber po0FiberToPo0 po0FiberToPo0_comp_inclPo0 po0CartLift)
open HigherAlgebra.Nerve (nerveNatTransCylinder_comp_nerveMap nerveNatTransCylinder_eqToHom)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap cylinderEdge_nerveNatTransCylinder)
open scoped Simplicial

namespace HABook

noncomputable section

private def restrictIntervals {a b : DeltaOp.{u}} (α : a ⟶ b) : PoFiber b →o PoFiber a where
  toFun v := ⟨α.down v.lo, α.down v.hi, α.down.monotone v.le⟩
  monotone' := fun _ _ h ↦ ⟨α.down.monotone h.1, α.down.monotone h.2⟩

private def intervalPullbackNat {a b : DeltaOp.{u}} (α : a ⟶ b) :
    (restrictIntervals α).monotone.functor ⋙ poFiberToPo a ⟶ poFiberToPo b where
  app v := poCartLift ((poFiberToPo b).obj v) α
  naturality _ _ _ := Subtype.ext rfl

private theorem lengthOfIntervalPullback {a b : DeltaOp.{u}} (α : a ⟶ b) (c : ℕ)
    (hα : ∀ k, (α.down k).val = c + k.val) (v : PoFiber b) :
    jPo.obj (poCartObj ((poFiberToPo b).obj v) α) = jPo.obj ((poFiberToPo b).obj v) := by
  change HigherAlgebra.BarrBeck.deltaObj ((α.down v.hi).val - (α.down v.lo).val) =
    HigherAlgebra.BarrBeck.deltaObj (v.hi.val - v.lo.val)
  rw [hα, hα, Nat.add_sub_add_left]

private theorem lengthOfIntervalPullbackMap {a b : DeltaOp.{u}} (α : a ⟶ b) (c : ℕ)
    (hα : ∀ k, (α.down k).val = c + k.val) (v : PoFiber b) :
    jPo.map (poCartLift ((poFiberToPo b).obj v) α) =
      eqToHom (lengthOfIntervalPullback α c hα v) := by
  have he {m n : DeltaOp.{u}} (f g : m ⟶ n)
      (h : ∀ k, (f.down k).val = (g.down k).val) : f = g := by
    exact congrArg HigherAlgebra.BarrBeck.DeltaOpHom.mk
      (OrderHom.ext f.down g.down (funext fun k ↦ Fin.ext (h k)))
  apply he
  intro k
  rw [HigherAlgebra.BarrBeck.SimplicialMonoidAction.deltaOp_eqToHom_val]
  change (α.down ⟨v.lo.val + k.val, _⟩).val - (α.down v.lo).val = k.val
  rw [hα, hα]
  change c + (v.lo.val + k.val) - (c + v.lo.val) = k.val
  omega

private theorem intervalPullbackNat_cart {a b : DeltaOp.{u}} (α : a ⟶ b) (v : PoFiber b) :
    IsCartesianEdge (nerveMap πPo) (nerveEdge ((intervalPullbackNat α).app v)) :=
  (isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo _).2
    (HigherAlgebra.BarrBeck.poCartLift_isStronglyCartesian _ _)

private theorem intervalPullbackNat_projection {a b : DeltaOp.{u}} (α : a ⟶ b) :
    nerveNatTransCylinder (intervalPullbackNat α) ≫ nerveMap πPo =
      CartesianMonoidalCategory.snd (nerve (PoFiber b)) Δ[1] ≫ nerveEdge α := by
  let D := ULift.{u} (Fin 2)
  let p : D ⥤ Fin 2 := (show Monotone (ULift.down : D → Fin 2) from fun _ _ h ↦ h).functor
  let G : D ⥤ DeltaOp.{u} := p ⋙ ComposableArrows.mk₁ α
  have h : natTransCylinderFunctor (intervalPullbackNat α) ⋙ πPo =
      CategoryTheory.Prod.snd (PoFiber b) D ⋙ G := by
    refine CategoryTheory.Functor.ext (fun ⟨_,⟨j⟩⟩ ↦ by fin_cases j <;> rfl) ?_
    rintro ⟨x,⟨j⟩⟩ ⟨y,⟨k⟩⟩ ⟨f,g⟩
    have hle : j ≤ k := g.down.down
    fin_cases j <;> fin_cases k
    · change (𝟙 a ≫ 𝟙 a) = eqToHom _ ≫ 𝟙 a ≫ eqToHom _
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
    · change (𝟙 a ≫ α) = eqToHom _ ≫ α ≫ eqToHom _
      erw [eqToHom_refl, eqToHom_refl, Category.comp_id]
    · exact absurd hle (by decide)
    · change (𝟙 b ≫ 𝟙 b) = eqToHom _ ≫ 𝟙 b ≫ eqToHom _
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  have hg : (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap G = nerveEdge α := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  rw [nerveNatTransCylinder_eq, Category.assoc, Category.assoc, nerveMap_comp_nerveMap, h,
    ← nerveMap_comp_nerveMap, ← Category.assoc, ← Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) hg)

private theorem intervalPullbackNat_length {a b : DeltaOp.{u}} (α : a ⟶ b) (c : ℕ)
    (hα : ∀ k, (α.down k).val = c + k.val) :
    nerveNatTransCylinder (intervalPullbackNat α) ≫ nerveMap jPo =
      CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber b) := by
  let F := ((restrictIntervals α).monotone.functor ⋙ poFiberToPo a) ⋙ jPo
  let G := jPoFiber b
  let θ : F ⟶ G := Functor.whiskerRight (intervalPullbackNat α) jPo
  have hp (v : PoFiber b) : θ.app v = eqToHom (lengthOfIntervalPullback α c hα v) :=
    lengthOfIntervalPullbackMap α c hα v
  have he : F = G := CategoryTheory.Functor.ext (lengthOfIntervalPullback α c hα) fun x y f ↦ by
    have h := θ.naturality f
    rw [hp, hp] at h
    exact (comp_eqToHom_iff _ _ _).1 h
  have hθ : θ = eqToHom he := by
    ext v
    rw [eqToHom_app]
    exact hp v
  rw [nerveNatTransCylinder_comp_nerveMap, show Functor.whiskerRight (intervalPullbackNat α) jPo = θ from rfl,
    hθ, nerveNatTransCylinder_eqToHom]
  exact congrArg (fun K ↦ CartesianMonoidalCategory.fst _ _ ≫ nerveMap K) he

private def restrictIntervalsZero {a b : DeltaOp.{u}} (α : a ⟶ b) : Po0Fiber b ⥤ Po0Fiber a :=
  Discrete.functor fun v ↦ ⟨⟨α.down v.down⟩⟩

private def intervalPullbackNatZero {a b : DeltaOp.{u}} (α : a ⟶ b) :
    restrictIntervalsZero α ⋙ po0FiberToPo0 a ⟶ po0FiberToPo0 b where
  app v := po0CartLift ((po0FiberToPo0 b).obj v) α
  naturality x y f := by
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
    have : f = 𝟙 x := Subsingleton.elim _ _
    rw [this]
    exact congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _) |>.trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))

private theorem intervalPullbackNat_diagonal {a b : DeltaOp.{u}} (α : a ⟶ b) :
    nerveMap (inclPo0Fiber b) ▷ Δ[1] ≫ nerveNatTransCylinder (intervalPullbackNat α) =
      nerveNatTransCylinder (intervalPullbackNatZero α) ≫ nerveMap inclPo0 := by
  rw [HigherAlgebra.Nerve.nerveMap_whiskerRight_nerveNatTransCylinder,
    nerveNatTransCylinder_comp_nerveMap]
  let P := inclPo0Fiber b ⋙ ((restrictIntervals α).monotone.functor ⋙ poFiberToPo a)
  let P' := (restrictIntervalsZero α ⋙ po0FiberToPo0 a) ⋙ inclPo0
  let Q := inclPo0Fiber b ⋙ poFiberToPo b
  let Q' := po0FiberToPo0 b ⋙ inclPo0
  have he : P = P' := Discrete.functor_ext (fun _ ↦ rfl)
  have he' : Q = Q' := (po0FiberToPo0_comp_inclPo0 b).symm
  let η : P ⟶ Q := (inclPo0Fiber b).whiskerLeft (intervalPullbackNat α)
  let η' : P' ⟶ Q' := Functor.whiskerRight (intervalPullbackNatZero α) inclPo0
  have hη : η = eqToHom he ≫ η' ≫ eqToHom he'.symm := by
    ext v
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    change (intervalPullbackNat α).app ((inclPo0Fiber b).obj v) = _
    apply Subtype.ext
    exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  have aux {A B C D : Po0Fiber b ⥤ PoOp.{u}} (e : A = C) (e' : B = D)
      (t : A ⟶ B) (t' : C ⟶ D) (h : t = eqToHom e ≫ t' ≫ eqToHom e'.symm) :
      nerveNatTransCylinder t = nerveNatTransCylinder t' := by
    subst C D
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at h
    rw [h]
  exact aux he he' η η' hη

end

end HABook

end IntervalPullbackCylinder

section CompatibleStringLift

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp SimplicialMonoidAction deltaObj)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction
  (exists_triangle_of_innerFibration isCocartesianEdge_last_iff_long isCocartesianEdge_of_comp)
open HigherAlgebra.Quasicategory (exists_invStruct_of_isCocartesianEdge)
open HigherAlgebra (isEquivalenceEdge_iff_nonempty_invStruct)
set_option backward.isDefEq.respectTransparency false
open scoped Simplicial

namespace HABook

private theorem adjust_cocartesianLift {X Y S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] [Y.Quasicategory]
    (r : X ⟶ Y) (q : Y ⟶ S) [InnerFibration q]
    (hr : SSet.categoricalFibrations r)
    (g : (Δ[1] : SSet.{u}) ⟶ Y) (k : (Δ[1] : SSet.{u}) ⟶ X)
    (hsrc : stdSimplex.δ 1 ≫ k ≫ r = stdSimplex.δ 1 ≫ g)
    (hbase : k ≫ r ≫ q = g ≫ q)
    (hc : IsCocartesianEdge q (k ≫ r)) (hg : IsCocartesianEdge q g) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ τ = k ∧ (stdSimplex.δ 1 ≫ τ) ≫ r = g ∧
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ τ) := by
  let ek := Edge.mk' (SSet.yonedaEquiv (k ≫ r))
  let eg := Edge.mk' (SSet.yonedaEquiv g)
  let a := Y.δ (1 : Fin 2) (SSet.yonedaEquiv (k ≫ r))
  let b := Y.δ (0 : Fin 2) (SSet.yonedaEquiv (k ≫ r))
  let c := Y.δ (0 : Fin 2) (SSet.yonedaEquiv g)
  have hs : a = Y.δ (1 : Fin 2) (SSet.yonedaEquiv g) := by
    dsimp only [a]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hsrc]
  let e : Edge a b := ek
  let e' : Edge a c := Edge.mk eg.edge hs.symm rfl
  have he : SSet.yonedaEquiv.symm e.edge = k ≫ r := Equiv.symm_apply_apply _ _
  have he' : SSet.yonedaEquiv.symm e'.edge = g := Equiv.symm_apply_apply _ _
  have hq : q.app (op ⦋1⦌) e.edge = q.app (op ⦋1⦌) e'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, he, he', Category.assoc, hbase]
  obtain ⟨l, hl, ⟨t⟩, _⟩ := exists_invStruct_of_isCocartesianEdge (p := q) e e'
    (he.symm ▸ hc) (he'.symm ▸ hg) hq
  let σ := SSet.yonedaEquiv.symm t.simplex
  have h₂ : stdSimplex.δ 2 ≫ σ = k ≫ r := by
    rw [show σ = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, he]
  have h₁ : stdSimplex.δ 1 ≫ σ = g := by
    rw [show σ = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, he']
  have h₀ : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm l.edge := by
    rw [show σ = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  have hi := (SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).1 hr
  obtain ⟨hir, hlift⟩ :=
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges
      r).1 hi
  have : InnerFibration r := hir
  obtain ⟨u, hu, hur, huI⟩ := hlift (stdSimplex.δ 0 ≫ k) (stdSimplex.δ 0 ≫ σ)
    (by
      rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc]
      congr 1
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl)
    (by
      rw [h₀, Equiv.apply_symm_apply]
      obtain ⟨v⟩ := hl
      exact ⟨v.ofEq rfl⟩)
  obtain ⟨τ, hτ₂, hτ₀, hτr⟩ := exists_triangle_of_innerFibration r hu.symm σ h₂ hur.symm
  exact ⟨τ, hτ₂, by rw [Category.assoc, hτr, h₁], hτ₀.symm ▸
    (isEquivalenceEdge_iff_nonempty_invStruct _).2 huI⟩

set_option maxHeartbeats 1500000 in
private theorem exists_compatibleStringLift (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (f : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u})
    (x : (Δ[0] : SSet.{u}) ⟶ A.EndOpG G₀ hG₀)
    (hx : x ≫ A.q_G G₀ hG₀ = stdSimplex.δ 1 ≫ f) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ A.EndOpG G₀ hG₀,
      stdSimplex.δ 1 ≫ e = x ∧ e ≫ A.q_G G₀ hG₀ = f ∧
      IsCocartesianEdge (A.q_G G₀ hG₀) e ∧
      IsCocartesianEdge A.q_all
        (e ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι) := by
  have : InnerFibration A.q_0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_q_0).1
  have : InnerFibration A.q_en := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_q_en).1
  have : InnerFibration A.q_all := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_q_all).1
  have : A.StrM_0.Quasicategory := quasicategory_of_innerFibration A.q_0
  have : (A.StrM_en : SSet.{u}).Quasicategory := quasicategory_of_innerFibration A.q_en
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  have hrest := A.categoricalFibrations_restEn
  let ι := pullback.fst A.restEn (A.constStr0 G₀ hG₀)
  let x' := x ≫ ι
  have hq : A.restEn ≫ A.q_0 = A.q_en := by
    rw [SimplicialMonoidAction.restEn, Category.assoc, A.restAll_comp_q_0]
  have hx' : x' ≫ A.q_en = stdSimplex.δ 1 ≫ f := by
    rw [show x' = _ from rfl, Category.assoc, ← hq, ← Category.assoc ι, pullback.condition,
      Category.assoc, A.constStr0_comp_q_0, Category.comp_id]
    exact hx
  obtain ⟨k, hk₀, hk, hkc, hka⟩ := A.exists_isCocartesianLift_q_en f x' hx'
  have hs : stdSimplex.δ 1 ≫ k ≫ A.restEn =
      stdSimplex.δ 1 ≫ f ≫ A.constStr0 G₀ hG₀ := by
    rw [← Category.assoc, hk₀, show x' = _ from rfl, Category.assoc, pullback.condition,
      ← Category.assoc, hx, Category.assoc]
  have hbase : k ≫ A.restEn ≫ A.q_0 = (f ≫ A.constStr0 G₀ hG₀) ≫ A.q_0 := by
    rw [hq, hk, Category.assoc, A.constStr0_comp_q_0, Category.comp_id]
  have hc : IsCocartesianEdge A.q_0 (k ≫ A.restEn) := by
    rw [SimplicialMonoidAction.restEn, ← Category.assoc]
    exact A.isCocartesianEdge_comp_restAll hka
  have hg := A.isCocartesianEdge_comp_constStr0 G₀ hG₀ f
  obtain ⟨τ, hτ₂, hτ₁, hτ₀⟩ := adjust_cocartesianLift A.restEn A.q_0 hrest _ _ hs hbase hc hg
  let k' := stdSimplex.δ (1 : Fin 3) ≫ τ
  have hkc' : IsCocartesianEdge A.q_en k' :=
    (isCocartesianEdge_last_iff_long A.q_en τ (hτ₂.symm ▸ hkc)).1
      (HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge
        (q := A.q_en) hτ₀)
  have hka' : IsCocartesianEdge A.q_all (k' ≫ A.StrM_en.ι) := by
    have hτ₂' : stdSimplex.δ 2 ≫ τ ≫ A.StrM_en.ι = k ≫ A.StrM_en.ι := by
      rw [← Category.assoc, hτ₂]
    have hτ₀' : IsEquivalenceEdge (stdSimplex.δ 0 ≫ τ ≫ A.StrM_en.ι) := by
      rw [← Category.assoc]
      apply (isEquivalenceEdge_iff_nonempty_invStruct _).2
      obtain ⟨inv⟩ := (isEquivalenceEdge_iff_nonempty_invStruct _).1 hτ₀
      refine ⟨(inv.map A.StrM_en.ι).ofEq ?_⟩
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      rfl
    rw [show k' = _ from rfl, Category.assoc]
    exact (isCocartesianEdge_last_iff_long A.q_all (τ ≫ A.StrM_en.ι) (hτ₂'.symm ▸ hka)).1
      (HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge hτ₀')
  have hr : InnerFibration A.restEn :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      ((SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).1 hrest)).1
  let e := pullback.lift k' f hτ₁
  have he₁ : e ≫ ι = k' := pullback.lift_fst _ _ _
  have he₂ : e ≫ A.q_G G₀ hG₀ = f := pullback.lift_snd _ _ _
  refine ⟨e, ?_, he₂, ?_, by rw [← Category.assoc, he₁]; exact hka'⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, he₁, show k' = _ from rfl, ← Category.assoc]
      have hs' : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ 1 =
          stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) := by
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
        rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
        congr 1; ext i; fin_cases i; rfl
      rw [hs', Category.assoc, hτ₂, hk₀]
    · change stdSimplex.δ 1 ≫ e ≫ A.q_G G₀ hG₀ = x ≫ A.q_G G₀ hG₀
      rw [he₂]
      exact hx.symm
  · apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback A.restEn (A.constStr0 G₀ hG₀))
    rw [he₁]
    exact isCocartesianEdge_of_comp A.restEn A.q_0 (hq.symm ▸ hkc') (hτ₁ ▸ hg)

end HABook

end CompatibleStringLift

section StringIntervalEvaluation

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj jPoFiber
  πPo πPo0 poFiberToPo nervePoFiberTensorIso)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HABook.EndomorphismMonad (strictDiagram_all sectionAtVertex)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
private theorem strictStringIntervalEvaluation (A : SimplicialMonoidAction.{u})
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {K : SSet.{u}} (z : K ⟶ A.StrM_all) (v : K _⦋0⦌) (n : DeltaOp.{u})
    (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌)
    (hx : (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
          pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι).app (op ⦋0⦌) x =
      z.app (op ⦋0⦌) v)
    (i : nerve (PoFiber n) ⟶ pullback (nerveMap πPo) (z ≫ A.q_all))
    (hi : i ≫ pullback.fst _ _ = nerveMap (poFiberToPo n))
    (hi' : i ≫ pullback.snd _ _ = SSet.const v) :
    i ≫ A.strAllTranspose z = A.strictStringDiagram G₀ hG₀ n x := by
  let P := nerve (PoFiber n)
  obtain ⟨y, hy, hxy⟩ := strictDiagram_all A G₀ hG₀ n x
  let f := pullback.fst A.q_all (SSet.const (nerveVertex n) : (Δ[0] : SSet.{u}) ⟶ _)
  let g : P ⟶ A.StrM_all := SSet.const v ≫ z
  have hgy : (SSet.const y : P ⟶ _) ≫ f = g := by
    dsimp only [g]
    rw [SSet.const_comp, hy, hx, SSet.const_comp]
  have hp : nerveMap (poFiberToPo n) ≫ nerveMap πPo = 𝟙 P ≫ g ≫ A.q_all := by
    rw [Category.id_comp, show g = _ from rfl, Category.assoc, ← hi, Category.assoc,
      pullback.condition, ← Category.assoc, hi']
  let j := pullback.lift (nerveMap (poFiberToPo n)) (𝟙 P) hp
  have h := A.strAllTranspose_precomp_eq (SSet.const y : P ⟶ _) f g hgy
  let k := pullback.map (nerveMap πPo) (g ≫ A.q_all)
    (nerveMap πPo) (z ≫ A.q_all) (𝟙 _) (SSet.const v) (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]; rfl)
  have hj : j ≫ k = i := by
    apply pullback.hom_ext
    · simp [j, k, pullback.map, hi]
    · simp [j, k, pullback.map, hi']
  calc
    i ≫ A.strAllTranspose z = j ≫ A.strAllTranspose g := by
      have hi'': A.strAllTranspose g = k ≫ A.strAllTranspose z :=
        A.strAllTranspose_precomp_eq _ z g rfl
      rw [hi'', ← Category.assoc, hj]
    _ = A.strictStringDiagram G₀ hG₀ n x := by
      rw [hxy, sectionAtVertex, h]
      dsimp only [SimplicialMonoidAction.strictFiberQAllIso]
      rw [Equiv.apply_symm_apply]
      dsimp only
      simp only [← Category.assoc]
      apply congrArg (· ≫ A.strAllTranspose f)
      let S := strictFiber A.q_all (nerveVertex n)
      let V := (nervePoFiberTensorIso n S).hom
      let W := pullback.map (nerveMap πPo) (SSet.const (nerveVertex n) : S ⟶ _)
        (nerveMap πPo) (f ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, Category.id_comp, show f = _ from rfl, pullback.condition, SSet.comp_const])
      let U := pullback.map (nerveMap πPo) (g ≫ A.q_all) (nerveMap πPo) (f ≫ A.q_all)
        (𝟙 _) (SSet.const y) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, ← Category.assoc, hgy])
      change j ≫ U = CartesianMonoidalCategory.lift (𝟙 P) (SSet.const y) ≫ V ≫ W
      have hV₀ : V ≫ pullback.fst _ _ = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (poFiberToPo n) :=
        pullback.lift_fst _ _ _
      have hV₁ : V ≫ pullback.snd _ _ = CartesianMonoidalCategory.snd _ _ := pullback.lift_snd _ _ _
      have hW₀ : W ≫ pullback.fst _ _ = pullback.fst _ _ :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      have hW₁ : W ≫ pullback.snd _ _ = pullback.snd _ _ :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hU₀ : U ≫ pullback.fst _ _ = pullback.fst _ _ :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      have hU₁ : U ≫ pullback.snd _ _ = pullback.snd _ _ ≫ SSet.const y := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, hU₀, pullback.lift_fst, Category.assoc,
          Category.assoc V, hW₀, hV₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · rw [Category.assoc, hU₁, pullback.lift_snd_assoc, Category.id_comp,
          Category.assoc, Category.assoc V, hW₁, hV₁, CartesianMonoidalCategory.lift_snd]

private theorem strAll_fixedDiagonal (A : SimplicialMonoidAction.{u})
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {K : SSet.{u}} (z : K ⟶ A.StrM_all)
    (hz : z ≫ A.restAll = (z ≫ A.q_all) ≫ A.constStr0 G₀ hG₀) :
    SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) ≫ A.strAllTranspose z = SSet.const G₀ := by
  have h := A.str0Transpose_precomp_eq (z ≫ A.q_all) (A.constStr0 G₀ hG₀)
    (z ≫ A.restAll) hz.symm
  rw [A.str0Transpose_comp_restAll] at h
  unfold SimplicialMonoidAction.constStr0 at h
  rw [A.str0Transpose_str0Lift, SSet.comp_const, SSet.comp_const] at h
  -- The two base-change maps are inverse after composition, since their components are identities.
  let u := pullback.map (nerveMap πPo0) (z ≫ A.q_all)
    (nerveMap πPo0) ((z ≫ A.restAll) ≫ A.q_0) (𝟙 _) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, Category.id_comp, Category.assoc, A.restAll_comp_q_0])
  have hl := congrArg (u ≫ ·) h
  rw [SSet.comp_const, ← Category.assoc, ← Category.assoc] at hl
  let t := pullback.map (nerveMap πPo0) ((z ≫ A.restAll) ≫ A.q_0)
    (nerveMap πPo0) (z ≫ A.q_all) (𝟙 _) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, Category.id_comp, Category.assoc, A.restAll_comp_q_0])
  have he : u ≫ t = 𝟙 (pullback (nerveMap πPo0) (z ≫ A.q_all)) := by
    apply pullback.hom_ext <;>
      simp only [u, t, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.id_comp, Category.comp_id]
  change ((u ≫ t) ≫ _) ≫ _ = _ at hl
  rw [he, Category.id_comp] at hl
  exact hl

end HABook

end StringIntervalEvaluation

section StringFamilyEquivalence

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.BarrBeck (PoFiber DeltaOp SimplicialMonoidAction inclPo0Fiber jPoFiber)
open HigherAlgebra.Quasicategory (isIso_homMk_of_isPullback_point mapsOverInclusion mapsOverSubcomplex
  quasicategory_mapsOverSubcomplex innerFibration_fullSubcategory_ι_comp functionSpaceVertexEquiv_symm_fst)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem isIso_of_enrichedString_edge (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (HigherAlgebra.BarrBeck.deltaObj 0))
    (n : DeltaOp.{u}) {x y : (A.EnrichedStringFiber G₀ n) _⦋0⦌} (g : Edge x y)
    (hg : IsIso (homMk (g.map (A.stringDiagram G₀ n)))) :
    IsIso (homMk g) := by
  let P := nerve (PoFiber n)
  let p := nerveMap (jPoFiber n)
  let i := nerveMap (inclPo0Fiber n)
  let E := A.EnrichedFiberMaps n
  let B := overMappingSpace (Over.mk p) (Over.mk A.p0)
  let C := overMappingSpace (Over.mk (i ≫ p)) (Over.mk A.p0)
  let j := pullback.fst ((ihom P).map A.p0) (functionSpaceDiagramPoint p)
  let j' := pullback.fst ((ihom _).map A.p0) (functionSpaceDiagramPoint (i ≫ p))
  let r : B ⟶ C := sectionSpaceRestrictTo A.p0 i rfl
  let ρ := E.ι ≫ r
  let f : A.EnrichedStringFiber G₀ n ⟶ (E : SSet.{u}) := pullback.fst _ _
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hp := A.isCocartesianFibration_p0
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have : Mono i := by
    have h : (inclPo0Fiber n).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    exact ReedyStage.mono_nerveMap_of_obj_injective _ (fun _ _ e ↦ by
      apply Discrete.ext
      apply ULift.down_injective
      exact congrArg PoFiber.lo e)
  have : (overMappingSpace (Over.mk p) (Over.mk A.p0)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration A.p0 p
  have : C.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration A.p0 (i ≫ p)
  have hr : categoricalFibrations r := categoricalFibrations_sectionSpaceRestrictTo
    hp.categoricalFibrations i rfl
  have : InnerFibration r :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      ((SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).1 hr)).1
  have : InnerFibration ρ := innerFibration_fullSubcategory_ι_comp
  have hρ : ρ ≫ j' = mapsOverInclusion p A.p0 (A.IsEnrichedFiberDiagram n) ≫ (pre i).app A.M0 := by
    change (E.ι ≫ r) ≫ j' = _
    rw [Category.assoc]
    change E.ι ≫ sectionSpaceRestrictTo A.p0 i (rfl : _ = i ≫ p) ≫
      pullback.fst ((ihom _).map A.p0) (functionSpaceDiagramPoint (i ≫ p)) = _
    rw [sectionSpaceRestrictTo_fst]
    rfl
  have hc : A.constFiber0Map G₀ n ≫ A.p0 = i ≫ p := by
    rw [A.constFiber0Map_over G₀ hG₀ n]
    exact (HigherToposTheory.WeakExponentialLimit.nerveMap_comp_nerveMap _ _).symm
  let c := (overMappingSpaceVertexEquiv (Over.mk (i ≫ p)) (Over.mk A.p0)).symm
    (Over.homMk (A.constFiber0Map G₀ n) hc)
  have hj : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ j' =
      functionSpaceDiagramPoint (A.constFiber0Map G₀ n) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    apply (functionSpaceVertexEquiv _ _).symm.injective
    change _ = (functionSpaceVertexEquiv _ _).symm
      (functionSpaceVertexEquiv _ _ (A.constFiber0Map G₀ n))
    rw [Equiv.symm_apply_apply]
    exact (functionSpaceVertexEquiv_symm_fst c).trans (by
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
      rfl)
  have hj'm : Mono j' :=
    ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have sb : IsPullback f (pullback.snd _ _) (ρ ≫ j') (SSet.const c ≫ j') := by
    rw [hρ, hj]
    exact IsPullback.of_hasPullback _ _
  have sq : IsPullback f (pullback.snd _ _) ρ (SSet.const c) :=
    IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _ j' _ _ rfl rfl _ sb.isLimit)
  have : ((ihom P).obj A.M0).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom P).obj (nerve DeltaOp.{u})).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration ((ihom P).map A.p0) := inferInstance

  have : (E : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex p A.p0 _
  have : (HigherToposTheory.PresentableFibrations.strictFiber ρ c).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := ρ) c
  have : (A.EnrichedStringFiber G₀ n).Quasicategory :=
    HigherToposTheory.quasicategory_of_iso sq.isoPullback
  have h₁ : IsIso (homMk ((g.map f).map E.ι |>.map j)) := by
    exact isIso_homMk_of_edge_eq (g.map (A.stringDiagram G₀ n)) _ rfl hg
  have : (pullback ((ihom P).map A.p0) (functionSpaceDiagramPoint p)).Quasicategory :=
    inferInstanceAs B.Quasicategory
  have h₂ := isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback ((ihom P).map A.p0)
    (functionSpaceDiagramPoint p)) ((g.map f).map E.ι)
  let h₃ : IsIso ((mapHomotopyCategory E.ι).map (homMk (g.map f))) :=
    (mapHomotopyCategory_map_homMk _ _).symm ▸ h₂
  let : (mapHomotopyCategory E.ι).ReflectsIsomorphisms :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some.reflectsIsomorphisms
  let h₄ : IsIso (homMk (g.map f)) := isIso_of_reflects_iso (homMk (g.map f)) (mapHomotopyCategory E.ι)
  exact isIso_homMk_of_isPullback_point sq g

end HABook

end StringFamilyEquivalence

section FiberFinalEdgeComparison

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.Quasicategory (exists_edge_of_isCocartesianEdge isCocartesianEdge_iff_of_compStruct
  quasicategory_strictFiber)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HABook

private theorem fiberFinalEdgeComparison {X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] {a b c : X _⦋0⦌}
    (e : Edge a b) (e' : Edge a c) (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hbase : p.app (op ⦋1⦌) e.edge = p.app (op ⦋1⦌) e'.edge)
    (hb : IsFiberFinal p b) (hc : IsFiberFinal p c) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e'.edge) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨k, ⟨τ⟩, hk⟩ := exists_edge_of_isCocartesianEdge (p := p) e e' he hbase
  let t := p.app (op ⦋0⦌) b
  have hp : p.app (op ⦋0⦌) c = t := by
    exact (congrArg (p.app (op ⦋0⦌)) e'.tgt_eq).symm.trans
      ((SSet.δ_naturality_apply p 0 e'.edge).trans
        ((congrArg (S.δ 0) hbase).symm.trans
          ((SSet.δ_naturality_apply p 0 e.edge).symm.trans (congrArg (p.app (op ⦋0⦌)) e.tgt_eq))))
  let y := strictFiberVertex p b (rfl : p.app (op ⦋0⦌) b = t)
  let z := strictFiberVertex p c hp
  have hy : LeanFormalizations.Quasicategories.IsFinal _ y := (isFiberFinal_iff p rfl).1 hb
  have hz : LeanFormalizations.Quasicategories.IsFinal _ z := (isFiberFinal_iff p hp).1 hc
  have hproj : SSet.yonedaEquiv.symm k.edge ≫ p = SSet.const t := by
    rw [SSet.yonedaEquiv_symm_comp, hk, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let i := pullback.fst p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ _)
  let g := pullback.lift (SSet.yonedaEquiv.symm k.edge) (stdSimplex.isTerminalObj₀.from _)
    (hproj.trans (SSet.comp_const _ _).symm)
  have hg : g ≫ i = SSet.yonedaEquiv.symm k.edge := pullback.lift_fst _ _ _
  have hgi : i.app (op ⦋1⦌) (SSet.yonedaEquiv g) = k.edge := by
    rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  have hmono : Mono i :=
    ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hi := (CategoryTheory.mono_iff_injective (i.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app _).1 hmono _)
  let v : Edge y z := Edge.mk (SSet.yonedaEquiv g)
    (hi ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hgi).trans
      (k.src_eq.trans (strictFiberVertex_fst p _ _).symm))))
    (hi ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hgi).trans
      (k.tgt_eq.trans (strictFiberVertex_fst p _ _).symm))))
  have : (strictFiber p t).Quasicategory := quasicategory_strictFiber t
  obtain ⟨hy'⟩ := (SimplicialMap.isHFinal_of_isFinal hy).isTerminal_homotopyCategory
  obtain ⟨hz'⟩ := (SimplicialMap.isHFinal_of_isFinal hz).isTerminal_homotopyCategory
  let j := hy'.uniqueUpToIso hz'
  have hv : IsIso (homMk v) := (hz'.hom_ext j.hom (homMk v)) ▸ inferInstance
  have kv : IsIso (homMk k) := isIso_homMk_of_edge_eq (v.map i) k hgi (by
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory i).map_isIso (homMk v))
  apply (isCocartesianEdge_iff_of_compStruct τ he).1
  exact HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk p k

end HABook

end FiberFinalEdgeComparison

section AdjacentTransport

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj jPoFiber
  πPo πPo0 jPo inclPo0 inclPo0Fiber poFiberToPo)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (stringFamily_iff diagramOfString_app)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SubcategoryLimitClosureComplete (isFinal_of_invStruct)
open LeanFormalizations.Quasicategories (IsFinal)
open HigherAlgebra (isEquivalenceEdge_iff_nonempty_invStruct)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem isIso_of_curriedCylinder {P X : SSet.{u}} [X.Quasicategory]
    (H : P ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ v : P _⦋0⦌, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H)) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (curry H)))) := by
  apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro v
  have he : curry H ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation P X v = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H := by
    have he' : H = (P ◁ curry H) ≫ (ihom.ev P).app X := by
      rw [← uncurry_eq, uncurry_curry]
    conv => rhs; rw [he']
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation, ← Category.assoc, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerLeft,
      SSet.comp_const, Category.comp_id, Category.id_comp]
  exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H))) _
      (by rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, he]) (h v)

set_option maxHeartbeats 900000 in
private theorem final_of_equivalentString {A : SimplicialMonoidAction.{u}}
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (n : DeltaOp.{u}) {x y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌}
    (hx : IsFinal _ x)
    (H : nerve (PoFiber n) ⊗ (Δ[1] : SSet.{u}) ⟶ A.M0)
    (h₀ : SSet.ι₀ ≫ H = A.strictStringDiagram G₀ hG₀ n x)
    (h₁ : SSet.ι₁ ≫ H = A.strictStringDiagram G₀ hG₀ n y)
    (hp : H ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber n))
    (hd : nerveMap (inclPo0Fiber n) ▷ Δ[1] ≫ H = SSet.const G₀)
    (hi : ∀ v : (nerve (PoFiber n)) _⦋0⦌,
      IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H)) :
    IsFinal _ y := by
  let e := A.strictFiberQGIso G₀ hG₀ n
  let z₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let z₁ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have hx' : A.IsEnrichedFiberDiagram n (SSet.ι₀ ≫ H) := by
    rw [h₀]
    exact ((strictStringDiagram_iff A G₀ hG₀ n _).1 ⟨x,rfl⟩).2.1
  have hy' : A.IsEnrichedFiberDiagram n (SSet.ι₁ ≫ H) := by
    rw [h₁]
    exact ((strictStringDiagram_iff A G₀ hG₀ n _).1 ⟨y,rfl⟩).2.1
  obtain ⟨g, hg⟩ := (A.stringFamily_iff G₀ H).2 ⟨hp, fun v ↦ by
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j
    · exact hx'
    · exact hy', hd⟩
  have he₀ : g.app (op ⦋0⦌) z₀ = e.hom.app (op ⦋0⦌) x := by
    have h := A.mono_stringDiagram G₀ n
    apply (CategoryTheory.mono_iff_injective ((A.stringDiagram G₀ n).app (op ⦋0⦌))).1 inferInstance
    apply (functionSpaceVertexEquiv _ _).symm.injective
    change A.diagramOfString (g.app (op ⦋0⦌) z₀) = _
    rw [diagramOfString_app A g, hg, uncurry_curry]
    exact h₀
  have he₁ : g.app (op ⦋0⦌) z₁ = e.hom.app (op ⦋0⦌) y := by
    have h := A.mono_stringDiagram G₀ n
    apply (CategoryTheory.mono_iff_injective ((A.stringDiagram G₀ n).app (op ⦋0⦌))).1 inferInstance
    apply (functionSpaceVertexEquiv _ _).symm.injective
    change A.diagramOfString (g.app (op ⦋0⦌) z₁) = _
    rw [diagramOfString_app A g, hg, uncurry_curry]
    exact h₁
  let l : Edge (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) :=
    Edge.mk (SSet.yonedaEquiv g)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; exact he₀)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; exact he₁)
  have : A.M0.Quasicategory := A.quasicategory_M0
  have hl : IsIso (homMk (l.map (A.stringDiagram G₀ n))) := by
    exact isIso_homMk_of_edge_eq _ _ (by
      change SSet.yonedaEquiv (curry H) =
        (A.stringDiagram G₀ n).app (op ⦋1⦌) (SSet.yonedaEquiv g)
      rw [← SSet.yonedaEquiv_comp, hg])
      (isIso_of_curriedCylinder H hi)
  have hc : InnerFibration (A.q_G G₀ hG₀) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
      (A.isCocartesianFibration_q_G G₀ hG₀)).1
  have : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber _
  have : (A.EnrichedStringFiber G₀ n).Quasicategory := quasicategory_of_iso e.symm
  have hl' := isIso_of_enrichedString_edge A G₀ hG₀ n l hl
  have hh := ((isFinal_of_invStruct (hx.map_iso e) l
    ((isIso_homMk_iff_nonempty_invStruct l).1 hl')).map_iso e.symm)
  have he := ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) y
  change e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y at he
  exact he ▸ hh

private theorem cocartesian_over_const_isEquivalence {X S : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCocartesianEdge p e)
    (s : S _⦋0⦌) (hp : e ≫ p = SSet.const s) : IsEquivalenceEdge e := by
  let g := Edge.mk' (SSet.yonedaEquiv e)
  have hg : SSet.yonedaEquiv.symm g.edge = e := Equiv.symm_apply_apply _ _
  have h : Nonempty (g.map p).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId s).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hp,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
    rfl
  exact (HigherAlgebra.isEquivalenceEdge_iff_nonempty_invStruct e).2
    (HigherAlgebra.Quasicategory.nonempty_invStruct_of_isCocartesianEdge g (hg.symm ▸ he) h)

private theorem nervePoFiber_over_vertex (a : DeltaOp.{u}) :
    nerveMap (poFiberToPo a) ≫ nerveMap πPo = SSet.const (nerveVertex a) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  refine ComposableArrows.ext (fun _ ↦ rfl) fun j hj ↦ ?_
  change 𝟙 a = (𝟙 a ≫ 𝟙 a) ≫ 𝟙 a
  rw [Category.id_comp, Category.id_comp]

private theorem const_nerveEdge_source {K : SSet.{u}} {a b : DeltaOp.{u}} (f : a ⟶ b) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : K ⟶ Δ[1]) ≫
      nerveEdge f = SSet.const (nerveVertex a) := by
  let u := stdSimplex.isTerminalObj₀.from K
  have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      nerveEdge f = SSet.const (nerveVertex a) := by
    rw [← stdSimplex.δ_one_eq_const, HigherAlgebra.Quasicategory.δ_one_nerveEdge]
  exact (congrArg (· ≫ nerveEdge f) (SSet.comp_const u _).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h₀).trans (SSet.comp_const _ _)))

set_option maxHeartbeats 1500000 in
private theorem exists_intervalTransportDiagram (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    {a b : DeltaOp.{u}} (α : a ⟶ b) (c : ℕ) (hα : ∀ k, (α.down k).val = c + k.val)
    (k : (Δ[1] : SSet.{u}) ⟶ A.EndOpG G₀ hG₀)
    (hk : k ≫ A.q_G G₀ hG₀ = nerveEdge α)
    (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex a)) _⦋0⦌)
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex b)) _⦋0⦌)
    (hx : (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex a))).app (op ⦋0⦌) x =
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (hy : (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex b))).app (op ⦋0⦌) y =
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    (hkc : IsCocartesianEdge A.q_all
      (k ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι)) :
    ∃ H : nerve (PoFiber b) ⊗ (Δ[1] : SSet.{u}) ⟶ A.M0,
      SSet.ι₀ ≫ H = nerveMap (restrictIntervals α).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ a x ∧
      SSet.ι₁ ≫ H = A.strictStringDiagram G₀ hG₀ b y ∧
      H ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber b) ∧
      nerveMap (inclPo0Fiber b) ▷ Δ[1] ≫ H = SSet.const G₀ ∧
      ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H) := by
  let u := pullback.fst A.restEn (A.constStr0 G₀ hG₀)
  let z := k ≫ u ≫ A.StrM_en.ι
  have hr : z ≫ A.restAll = (k ≫ A.q_G G₀ hG₀) ≫ A.constStr0 G₀ hG₀ := by
    rw [show z = _ from rfl, Category.assoc k, Category.assoc u]
    change k ≫ u ≫ A.restEn = _
    rw [show u = _ from rfl, pullback.condition, ← Category.assoc]
  have hz : z ≫ A.q_all = nerveEdge α := by
    rw [← A.restAll_comp_q_0, ← Category.assoc, hr, Category.assoc, A.constStr0_comp_q_0,
      Category.comp_id, hk]
  let P := nerve (PoFiber b)
  let N := nerveNatTransCylinder (intervalPullbackNat α)
  let t : P ⊗ Δ[1] ⟶ pullback (nerveMap πPo) (z ≫ A.q_all) :=
    pullback.lift N (CartesianMonoidalCategory.snd _ _) ((intervalPullbackNat_projection α).trans (congrArg (_ ≫ ·) hz.symm))
  have ht : t ≫ pullback.fst _ _ = N := pullback.lift_fst _ _ _
  have ht' : t ≫ pullback.snd _ _ = CartesianMonoidalCategory.snd _ _ := pullback.lift_snd _ _ _
  let H := t ≫ A.strAllTranspose z
  have hHp : H ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber b) := by
    rw [show H = _ from rfl, Category.assoc, A.strAllTranspose_over, ← Category.assoc t,
      pullback.lift_fst, intervalPullbackNat_length α c hα]
  have hH₁ : SSet.ι₁ ≫ H = A.strictStringDiagram G₀ hG₀ b y := by
    rw [show H = _ from rfl, ← Category.assoc]
    apply strictStringIntervalEvaluation A G₀ hG₀ z (stdSimplex.obj₀Equiv.symm 1) b y
    · exact congrArg (fun v ↦ (u ≫ A.StrM_en.ι).app (op ⦋0⦌) v) hy
    · rw [Category.assoc, pullback.lift_fst, ι₁_nerveNatTransCylinder]
    · rw [Category.assoc, pullback.lift_snd, SSet.ι₁_snd]
  have hH₀ : SSet.ι₀ ≫ H =
      nerveMap (restrictIntervals α).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ a x := by
    let t₀ : nerve (PoFiber a) ⟶ pullback (nerveMap πPo) (z ≫ A.q_all) :=
      pullback.lift (nerveMap (poFiberToPo a)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        ((nervePoFiber_over_vertex a).trans ((const_nerveEdge_source α).symm.trans
          (congrArg (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ ·) hz.symm)))
    have ht₀ : SSet.ι₀ ≫ t = nerveMap (restrictIntervals α).monotone.functor ≫ t₀ := by
      apply pullback.hom_ext
      · have ht₀' : t₀ ≫ pullback.fst _ _ = nerveMap (poFiberToPo a) := pullback.lift_fst _ _ _
        calc
          (SSet.ι₀ ≫ t) ≫ pullback.fst _ _ = SSet.ι₀ ≫ N := (Category.assoc _ _ _).trans
            (congrArg (SSet.ι₀ ≫ ·) ht)
          _ = nerveMap (restrictIntervals α).monotone.functor ≫ nerveMap (poFiberToPo a) := by
            rw [show N = _ from rfl, ι₀_nerveNatTransCylinder, nerveMap_comp_nerveMap]
          _ = _ := (congrArg (_ ≫ ·) ht₀'.symm).trans (Category.assoc _ _ _).symm
      · have ht₀' : t₀ ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
          pullback.lift_snd _ _ _
        calc
          (SSet.ι₀ ≫ t) ≫ pullback.snd _ _ = SSet.ι₀ ≫ CartesianMonoidalCategory.snd _ _ := (Category.assoc _ _ _).trans
            (congrArg (SSet.ι₀ ≫ ·) ht')
          _ = nerveMap (restrictIntervals α).monotone.functor ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
            rw [SSet.ι₀_snd, SSet.comp_const]
          _ = _ := (congrArg (_ ≫ ·) ht₀'.symm).trans (Category.assoc _ _ _).symm
    rw [show H = _ from rfl, ← Category.assoc, ht₀, Category.assoc]
    apply congrArg (nerveMap (restrictIntervals α).monotone.functor ≫ ·)
    exact strictStringIntervalEvaluation A G₀ hG₀ z _ a x
      (congrArg (fun v ↦ (u ≫ A.StrM_en.ι).app (op ⦋0⦌) v) hx) t₀
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hv (v : P _⦋0⦌) : IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H) := by
    let e := CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ t
    have hcart : IsCartesianEdge (nerveMap πPo) (e ≫ pullback.fst _ _) := by
      rw [show e = _ from rfl, Category.assoc, pullback.lift_fst]
      have he : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ N = nerveEdge ((intervalPullbackNat α).app (v.obj 0)) := by
        apply SSet.yonedaEquiv.injective
        change HigherToposTheory.cylinderEdge (nerveNatTransCylinder (intervalPullbackNat α)) v =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((intervalPullbackNat α).app (v.obj 0))))
        rw [Equiv.apply_symm_apply]
        exact HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _
      exact he.symm ▸ intervalPullbackNat_cart α (v.obj 0)
    have hco := (A.isCocartesianEdge_q_all_iff z).1 hkc e hcart
    have hdeg : (e ≫ A.strAllTranspose z) ≫ A.p0 =
        SSet.const (nerveVertex ((jPoFiber b).obj (v.obj 0))) := by
      change ((CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ t) ≫ A.strAllTranspose z) ≫ A.p0 = _
      rw [Category.assoc, Category.assoc, ← Category.assoc t]
      change CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ (H ≫ A.p0) = _
      rw [hHp, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
      A.isCocartesianFibration_p0).1
    have : A.M0.Quasicategory := A.quasicategory_M0
    have hr : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H = e ≫ A.strAllTranspose z :=
      (Category.assoc _ _ _).symm
    exact hr.symm ▸ cocartesian_over_const_isEquivalence A.p0 _ hco _ hdeg
  have hd : nerveMap (inclPo0Fiber b) ▷ Δ[1] ≫ H = SSet.const G₀ := by
    let N₀ := nerveNatTransCylinder (intervalPullbackNatZero α)
    have hπ : N₀ ≫ nerveMap πPo0 = CartesianMonoidalCategory.snd _ _ ≫ (z ≫ A.q_all) := by
      change N₀ ≫ nerveMap (inclPo0 ⋙ πPo) = _
      rw [← HigherToposTheory.WeakExponentialLimit.nerveMap_comp_nerveMap,
        ← Category.assoc, ← intervalPullbackNat_diagonal,
        Category.assoc, intervalPullbackNat_projection, hz,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
    let j := pullback.lift N₀ (CartesianMonoidalCategory.snd _ _) hπ
    have hj₁ : j ≫ pullback.fst _ _ = N₀ := pullback.lift_fst _ _ _
    have hj₂ : j ≫ pullback.snd _ _ = CartesianMonoidalCategory.snd _ _ := pullback.lift_snd _ _ _
    have hj : nerveMap (inclPo0Fiber b) ▷ Δ[1] ≫ t =
        j ≫ SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) := by
      have hp₁ : SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ nerveMap inclPo0 := pullback.lift_fst _ _ _
      have hp₂ : SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) ≫ pullback.snd _ _ =
          pullback.snd _ _ := pullback.lift_snd _ _ _
      let v := nerveMap (inclPo0Fiber b) ▷ (Δ[1] : SSet.{u})
      let m := SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all)
      change v ≫ t = j ≫ m
      apply pullback.hom_ext
      · rw [Category.assoc v t, Category.assoc j m, ht, hp₁, ← Category.assoc j, hj₁]
        exact intervalPullbackNat_diagonal α
      · rw [Category.assoc v t, Category.assoc j m, ht', hp₂, hj₂]
        exact CartesianMonoidalCategory.whiskerRight_snd _ _
    rw [show H = _ from rfl, ← Category.assoc, hj, Category.assoc,
      strAll_fixedDiagonal A G₀ hG₀ z (hr.trans (congrArg (· ≫ A.constStr0 G₀ hG₀)
        (hk.trans hz.symm))), SSet.comp_const]
  exact ⟨H, hH₀, hH₁, hHp, hd, hv⟩

end HABook

end AdjacentTransport

section FinalSectionInert

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (adjacentIntervals adjacentIndex
  isCocartesianEdge_last_iff_long)
open HigherAlgebra.Quasicategory (δ_one_nerveEdge δ_zero_nerveEdge exists_invStruct_of_isCocartesianEdge
  isCocartesianEdge_iff_of_compStruct)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem isCocartesianEdge_map_of_compatibleLift {X Z S : SSet.{u}}
    [S.Quasicategory] [Z.Quasicategory] (p : X ⟶ S) [InnerFibration p] (r : X ⟶ Z) (q : Z ⟶ S)
    [InnerFibration q] (a b : (Δ[1] : SSet.{u}) ⟶ X)
    (h₀ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b)
    (hp : a ≫ p = b ≫ p) (ha : IsCocartesianEdge p a) (hb : IsCocartesianEdge p b)
    (h : IsCocartesianEdge q (a ≫ r)) : IsCocartesianEdge q (b ≫ r) := by
  let ea := Edge.mk' (SSet.yonedaEquiv a)
  have hs : X.δ (1 : Fin 2) (SSet.yonedaEquiv b) = X.δ (1 : Fin 2) (SSet.yonedaEquiv a) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₀]
  let eb : Edge (X.δ (1 : Fin 2) (SSet.yonedaEquiv a)) (X.δ (0 : Fin 2) (SSet.yonedaEquiv b)) :=
    Edge.mk (SSet.yonedaEquiv b) hs rfl
  have he₁ : SSet.yonedaEquiv.symm ea.edge = a := Equiv.symm_apply_apply _ _
  have he₂ : SSet.yonedaEquiv.symm eb.edge = b := Equiv.symm_apply_apply _ _
  have hbase : p.app (op ⦋1⦌) ea.edge = p.app (op ⦋1⦌) eb.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, he₁, he₂, hp]
  obtain ⟨k, ⟨hk⟩, ⟨τ⟩, _⟩ := exists_invStruct_of_isCocartesianEdge ea eb
    (he₁.symm ▸ ha) (he₂.symm ▸ hb) hbase
  have hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm (ea.map r).edge) := by
    exact ((SSet.yonedaEquiv_symm_comp ea.edge r).symm.trans
      (congrArg (· ≫ r) he₁)).symm ▸ h
  have : IsIso (SSet.HomotopyCategory.homMk (k.map r)) :=
    (isIso_homMk_iff_nonempty_invStruct (k.map r)).2 ⟨hk.map r⟩
  have hl : IsCocartesianEdge q (SSet.yonedaEquiv.symm (k.map r).edge) :=
    HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk q (k.map r)
  have he := (isCocartesianEdge_iff_of_compStruct (τ.map r) hc).1 hl
  exact ((SSet.yonedaEquiv_symm_comp eb.edge r).symm.trans (congrArg (· ≫ r) he₂)) ▸ he

private theorem restrictionOfConsecutiveOne {a : DeltaOp.{u}} (f : a ⟶ deltaObj 1) (c : ℕ)
    (hf : ∀ k, (f.down k).val = c + k.val) :
    ∃ (w : PoFiber a) (hw : w.hi.val = w.lo.val + 1), restrictIntervals f = adjacentIntervals w hw := by
  let w : PoFiber a := ⟨f.down 0, f.down 1, f.down.monotone (Fin.zero_le 1)⟩
  have hw : w.hi.val = w.lo.val + 1 := by change (f.down 1).val = (f.down 0).val + 1; rw [hf,hf]; rfl
  refine ⟨w, hw, OrderHom.ext _ _ (funext fun v ↦ ?_)⟩
  have h (k : Fin 2) : f.down k = adjacentIndex w hw k := by
    apply Fin.ext
    rw [hf]
    change c + k.val = (f.down 0).val + k.val
    have h₀ : (f.down 0).val = c := (hf 0).trans (Nat.add_zero _)
    exact congrArg (· + k.val) h₀.symm
  have hh {l l' r r' : Fin (a.len.down + 1)}
      (h₁ : l = l') (h₂ : r = r') (w : l ≤ r) (w' : l' ≤ r') :
      (⟨l,r,w⟩ : PoFiber a) = ⟨l',r',w'⟩ := by subst l'; subst r'; rfl
  exact hh (h v.lo) (h v.hi) _ _

set_option maxHeartbeats 750000 in
private theorem finalSection_coCartesian_image (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (s : nerve DeltaOp.{u} ⟶ A.EndOpG G₀ hG₀) (hs : s ≫ A.q_G G₀ hG₀ = 𝟙 _)
    (hfib : ∀ n : DeltaOp.{u}, IsFiberFinal (A.q_G G₀ hG₀) (s.app (op ⦋0⦌) (nerveVertex n)))
    {a b : DeltaOp.{u}} (f : a ⟶ b) (c : ℕ) (hf : ∀ k, (f.down k).val = c + k.val)
    (hb : b = deltaObj 0 ∨ b = deltaObj 1)
    (hadj : ∀ (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex a)) _⦋0⦌),
      (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex a))).app (op ⦋0⦌) x =
        s.app (op ⦋0⦌) (nerveVertex a) →
      ∀ (w : PoFiber a) (hw : w.hi.val = w.lo.val + 1)
        (z : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌),
        A.strictStringDiagram G₀ hG₀ (deltaObj 1) z =
          nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ a x →
        IsFinal _ z) :
    IsCocartesianEdge A.q_all
      (nerveEdge f ≫ s ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι) := by
  let Q := A.q_G G₀ hG₀
  have : InnerFibration Q :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (A.isCocartesianFibration_q_G G₀ hG₀)).1
  have : InnerFibration A.q_all := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_q_all).1
  have : A.StrM_all.Quasicategory := quasicategory_of_innerFibration A.q_all
  let e := nerveEdge f ≫ s
  have hQ : e ≫ Q = nerveEdge f := by rw [show e = _ from rfl, Category.assoc, hs, Category.comp_id]
  obtain ⟨l, hl₀, hlp, hlQ, hlA⟩ := exists_compatibleStringLift A G₀ hG₀ (nerveEdge f)
    (stdSimplex.δ 1 ≫ e) (by rw [Category.assoc, hQ])
  let x₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let x₁ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have he₀ : e.app (op ⦋0⦌) x₀ = s.app (op ⦋0⦌) (nerveVertex a) := by
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      ← stdSimplex.δ_one_eq_const, show e = _ from rfl, ← Category.assoc, δ_one_nerveEdge,
      SSet.const_comp]
  have he₁ : e.app (op ⦋0⦌) x₁ = s.app (op ⦋0⦌) (nerveVertex b) := by
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      ← stdSimplex.δ_zero_eq_const, show e = _ from rfl, ← Category.assoc,
      HigherAlgebra.Quasicategory.δ_zero_nerveEdge, SSet.const_comp]
  have hL₀ : l.app (op ⦋0⦌) x₀ = s.app (op ⦋0⦌) (nerveVertex a) := by
    have h := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ _ ↦ SSet.yonedaEquiv g) hl₀
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h
    exact h.trans he₀
  have hfe₁ : IsFiberFinal Q (e.app (op ⦋0⦌) x₁) := he₁.symm ▸ hfib b
  have hfl₁ : IsFiberFinal Q (l.app (op ⦋0⦌) x₁) := by
    have hp₁ : Q.app (op ⦋0⦌) (l.app (op ⦋0⦌) x₁) = nerveVertex b := by
      have h := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hlp
      rw [← Category.assoc, stdSimplex.δ_zero_eq_const,
        SSet.const_comp, SSet.const_comp] at h
      exact HigherAlgebra.Quasicategory.const_vertex_injective
        (h.trans ((congrArg (· ≫ nerveEdge f) (stdSimplex.δ_zero_eq_const).symm).trans
          (HigherAlgebra.Quasicategory.δ_zero_nerveEdge f)))
    apply (isFiberFinal_iff Q hp₁).2
    rcases hb with rfl | rfl
    · exact A.isFinal_strictFiber_q_G_zero G₀ hG₀ _
    · have hp₀ : Q.app (op ⦋0⦌) (l.app (op ⦋0⦌) x₀) = nerveVertex a :=
        hL₀.symm ▸ ConcreteCategory.congr_hom (congr_app hs _) _
      let x := strictFiberVertex Q (l.app (op ⦋0⦌) x₀) hp₀
      let y := strictFiberVertex Q (l.app (op ⦋0⦌) x₁) hp₁
      have hx' := strictFiberVertex_fst Q _ hp₀
      have hy' := strictFiberVertex_fst Q _ hp₁
      obtain ⟨w,hw,hw'⟩ := restrictionOfConsecutiveOne f c hf
      obtain ⟨r, hr⟩ := exists_adjacentRestriction A G₀ hG₀ w hw
      let v := r.app (op ⦋0⦌) x
      have hv : A.strictStringDiagram G₀ hG₀ (deltaObj 1) v =
          nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ a x := hr x
      have hvF := hadj x (hx'.trans hL₀) w hw v hv
      obtain ⟨H,hH₀,hH₁,hHp,hHd,hHi⟩ := exists_intervalTransportDiagram A G₀ hG₀ f c hf l hlp
        x y hx' hy' hlA
      rw [hw', ← hv] at hH₀
      exact final_of_equivalentString G₀ hG₀ _ hvF H hH₀ hH₁ hHp hHd hHi
  have heQ : IsCocartesianEdge Q e := by
    let el := Edge.mk' (SSet.yonedaEquiv l)
    have hsrc : (A.EndOpG G₀ hG₀).δ 1 (SSet.yonedaEquiv e) =
        (A.EndOpG G₀ hG₀).δ 1 (SSet.yonedaEquiv l) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hl₀]
    let ee := Edge.mk (SSet.yonedaEquiv e) hsrc rfl
    have hl' : SSet.yonedaEquiv.symm el.edge = l := Equiv.symm_apply_apply _ _
    have he' : SSet.yonedaEquiv.symm ee.edge = e := Equiv.symm_apply_apply _ _
    have hbase : Q.app (op ⦋1⦌) el.edge = Q.app (op ⦋1⦌) ee.edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, hl', he', hlp, hQ]
    rw [← he']
    exact fiberFinalEdgeComparison Q el ee (hl'.symm ▸ hlQ) hbase
      (by
        change IsFiberFinal Q ((A.EndOpG G₀ hG₀).δ 0 (SSet.yonedaEquiv l))
        rwa [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
      (by
        change IsFiberFinal Q ((A.EndOpG G₀ hG₀).δ 0 (SSet.yonedaEquiv e))
        rwa [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
  rw [← Category.assoc (nerveEdge f)]
  exact isCocartesianEdge_map_of_compatibleLift Q _ A.q_all l e hl₀ (hlp.trans hQ.symm)
    hlQ heQ hlA

end HABook

end FinalSectionInert

section ReadWholeInert

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj πPo sPo poFiberToPo
  poCartObj poCartLift poCartLift_isStronglyCartesian)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction
  (nerveTriangle δ_comp_nerveTriangle nerveTriangle_comp_nerveMap isCocartesianEdge_last_iff_long)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap δ_one_nerveEdge)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HABook.EndomorphismMonad (readWhole readWhole_precomp)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
private theorem readWhole_comp_inert (A : SimplicialMonoidAction.{u}) [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (s : nerve DeltaOp.{u} ⟶ A.EndOpG G₀ hG₀) (hs : s ≫ A.q_G G₀ hG₀ = 𝟙 _)
    {a b : DeltaOp.{u}} (α : a ⟶ b)
    (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex a)) _⦋0⦌)
    (hx : (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex a))).app (op ⦋0⦌) x =
      s.app (op ⦋0⦌) (nerveVertex a))
    (hc : IsCocartesianEdge A.q_all
      (nerveEdge α ≫ s ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι)) :
    let z := s ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι
    IsCocartesianEdge A.pE (nerveEdge α ≫ readWhole A z ≫ A.L_E) ∧
      (α.down (Fin.last b.len.down) = Fin.last a.len.down →
        IsCocartesianEdge A.p0 (nerveEdge α ≫ readWhole A z)) := by
  intro z
  let q := A.q_G G₀ hG₀
  let i := pullback.fst A.restEn (A.constStr0 G₀ hG₀)
  let e := nerveEdge α ≫ z
  have hz : z ≫ A.q_all = 𝟙 _ := by
    change (s ≫ i ≫ A.StrM_en.ι) ≫ A.q_all = _
    rw [Category.assoc, Category.assoc, ← A.restAll_comp_q_0, ← Category.assoc A.StrM_en.ι]
    change s ≫ i ≫ A.restEn ≫ A.q_0 = _
    rw [← Category.assoc i, pullback.condition, Category.assoc, A.constStr0_comp_q_0,
      Category.comp_id]
    exact hs
  have he : e ≫ A.q_all = nerveEdge α := by
    rw [show e = _ from rfl, Category.assoc, hz, Category.comp_id]
  have hM := A.quasicategory_M0
  have hE := A.quasicategory_ME
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_p0).1
  have : InnerFibration A.pE := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_pE).1
  let lo : Fin (a.len.down + 1) := α.down 0
  let hi : Fin (a.len.down + 1) := α.down (Fin.last b.len.down)
  have hmid : lo ≤ hi := α.down.monotone (Fin.zero_le _)
  let U : PoFiber a := ⟨0,Fin.last _,Fin.zero_le _⟩
  let W : PoFiber a := ⟨lo,hi,hmid⟩
  let f : U ⟶ W := homOfLE ⟨Fin.zero_le _, Fin.le_last _⟩
  let f' := (poFiberToPo a).map f
  let g := poCartLift (sPo.obj b) α
  have hfg : f' ≫ g = sPo.map α := Subtype.ext (Category.id_comp α)
  let σ := nerveTriangle f' g
  let c := (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1])
  have hσp : σ ≫ nerveMap πPo = c ≫ e ≫ A.q_all := by
    rw [he, show σ = _ from rfl, nerveTriangle_comp_nerveMap]
    change nerveTriangle (𝟙 a) α = stdSimplex.σ (0 : Fin 2) ≫ nerveEdge α
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_σ_comp]
    unfold nerveTriangle nerveEdge
    rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
    refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
    · change 𝟙 a = 𝟙 a ≫ 𝟙 a ≫ 𝟙 a
      rw [Category.id_comp, Category.id_comp]
    · change α = 𝟙 a ≫ α ≫ 𝟙 b
      rw [Category.comp_id, Category.id_comp]
  let t := pullback.lift σ c hσp
  have ht : t ≫ pullback.fst _ _ = σ := pullback.lift_fst _ _ _
  have ht' : t ≫ pullback.snd _ _ = c := pullback.lift_snd _ _ _
  let τ := t ≫ A.strAllTranspose e
  let D := A.strictStringDiagram G₀ hG₀ a x
  obtain ⟨_, hDe, _⟩ := (strictStringDiagram_iff A G₀ hG₀ a D).1 ⟨x,rfl⟩
  have hσ₂ : stdSimplex.δ 2 ≫ τ = nerveEdge f ≫ D := by
    let x₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
    let t₀ : nerve (PoFiber a) ⟶ pullback (nerveMap πPo) (e ≫ A.q_all) :=
      pullback.lift (nerveMap (poFiberToPo a)) (SSet.const x₀)
        (by
          rw [he, SSet.const_comp]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro v
          refine ComposableArrows.ext (fun _ ↦ rfl) fun j hj ↦ ?_
          change 𝟙 _ = _
          rfl)
    have ht₀ : t₀ ≫ A.strAllTranspose e = D := by
      apply strictStringIntervalEvaluation A G₀ hG₀ e x₀ a x
      · change _ = ((nerveEdge α ≫ s ≫ i ≫ A.StrM_en.ι).app (op ⦋0⦌)) x₀
        change (A.StrM_en.ι.app (op ⦋0⦌)) (i.app (op ⦋0⦌)
          ((pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex a))).app (op ⦋0⦌) x)) =
          (A.StrM_en.ι.app (op ⦋0⦌)) (i.app (op ⦋0⦌)
            (s.app (op ⦋0⦌) ((nerveEdge α).app (op ⦋0⦌) x₀)))
        exact congrArg (fun y ↦ (A.StrM_en.ι.app (op ⦋0⦌)) (i.app (op ⦋0⦌) y)) hx
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    rw [show τ = _ from rfl, ← Category.assoc]
    have heq : stdSimplex.δ (2 : Fin 3) ≫ t = nerveEdge f ≫ t₀ := by
      have ht₀' : t₀ ≫ pullback.fst _ _ = nerveMap (poFiberToPo a) := pullback.lift_fst _ _ _
      have ht₀'' : t₀ ≫ pullback.snd _ _ = SSet.const x₀ := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · calc
          _ = stdSimplex.δ 2 ≫ σ := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht)
          _ = nerveEdge f ≫ nerveMap (poFiberToPo a) :=
            (δ_comp_nerveTriangle f' g).1.trans (nerveEdge_comp_nerveMap _ _).symm
          _ = _ := (congrArg (_ ≫ ·) ht₀'.symm).trans (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht').trans
          ((show stdSimplex.δ (2 : Fin 3) ≫ c = SSet.const x₀ from by
            change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = _
            decide).trans
            (((SSet.comp_const (nerveEdge f) x₀).symm.trans
              (congrArg (nerveEdge f ≫ ·) ht₀''.symm)).trans (Category.assoc _ _ _).symm)))
    rw [heq, Category.assoc, ht₀]
  have hσ₀ : IsCocartesianEdge A.p0 (stdSimplex.δ 0 ≫ τ) := by
    rw [show τ = _ from rfl, ← Category.assoc]
    apply (A.isCocartesianEdge_q_all_iff e).1 hc
    rw [Category.assoc, ht, (δ_comp_nerveTriangle f' g).2.1]
    exact (isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo g).2
      (poCartLift_isStronglyCartesian _ _)
  have hσ₁ : stdSimplex.δ 1 ≫ τ = nerveEdge α ≫ readWhole A z := by
    rw [← readWhole_precomp]
    change stdSimplex.δ 1 ≫ (t ≫ A.strAllTranspose e) = readWhole A e
    rw [← Category.assoc, readWhole]
    apply congrArg (· ≫ A.strAllTranspose e)
    apply pullback.hom_ext
    · calc
        _ = stdSimplex.δ 1 ≫ σ := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht)
        _ = (e ≫ A.q_all) ≫ nerveMap sPo := by
          rw [show σ = _ from rfl, (δ_comp_nerveTriangle f' g).2.2, hfg, he]
          exact (nerveEdge_comp_nerveMap _ _).symm
        _ = _ := (pullback.lift_fst _ _ _).symm
    · have hc₁ : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ c =
          𝟙 (Δ[1] : SSet.{u}) := stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
      calc
        _ = stdSimplex.δ 1 ≫ c := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht')
        _ = 𝟙 (Δ[1] : SSet.{u}) := hc₁
        _ = _ := (pullback.lift_snd _ _ _).symm
  refine ⟨?_, fun hlast ↦ ?_⟩
  · have hfl : IsCocartesianEdge A.pE (stdSimplex.δ 2 ≫ τ ≫ A.L_E) := by
      rw [← Category.assoc, hσ₂, Category.assoc]
      exact hDe.2 _ _ _ _ (Fin.zero_le _) hmid (Fin.le_last _)
    have hgl : IsCocartesianEdge A.pE (stdSimplex.δ 0 ≫ τ ≫ A.L_E) := by
      rw [← Category.assoc]
      exact A.isCocartesianEdge_comp_LE hσ₀
    rw [← Category.assoc, ← hσ₁, Category.assoc]
    exact (isCocartesianEdge_last_iff_long A.pE (τ ≫ A.L_E) hfl).1 hgl
  · have hf' : IsCocartesianEdge A.p0 (nerveEdge f ≫ D) := by
      have h := (enrichedFiberDiagram_edges A D hDe).1 U W f
      exact h hlast.symm
    rw [← hσ₁]
    exact (isCocartesianEdge_last_iff_long A.p0 τ (hσ₂.symm ▸ hf')).1 hσ₀

end HABook

end ReadWholeInert

section PlanarProjectionCocartesian

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.BarrBeck (DeltaOp LMPlanar cutLM cutTrue cutFalse inclTrue inclFalse
  deltaObj lmForget SimplicialMonoidAction)
open HABook.EndomorphismMonad (action actionIso actionIso_projection operatorIso planarBase
  fullCut cutBase)
open HigherAlgebra (FinitePointed)
open HASpec.BarrBeck
open HigherToposTheory.RelativeNerve
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem targetValue_reindex {I J : Type u} [SmallCategory I] [SmallCategory J]
    (P : I ⥤ J) (F : J ⥤ SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (P ⋙ F)) :
    HEq (edgeTargetValue e) (edgeTargetValue (e ≫ relativeNerveReindex P F)) := by
  rw [edgeTargetValue, edgeTargetValue, SSet.yonedaEquiv_comp]
  rfl

private theorem targetValue_transport {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {a b : I} (f : a ⟶ b) {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F}
    (h : e ≫ relativeNerveProjection F = nerveEdge f) :
    ∃ z : (Δ[1] : SSet.{u}) ⟶ F.obj b, HEq (edgeTargetValue e) z := by
  have h₀ := (projection_comp e).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans
      ((SSet.yonedaEquiv (X := nerve I) (n := ⦋1⦌)).apply_symm_apply _))
  have h₁ := congrArg (fun p : ComposableArrows I 1 ↦ p.obj 1) h₀
  revert h
  cases h₁
  exact fun _ ↦ ⟨edgeTargetValue e, HEq.rfl⟩

set_option maxHeartbeats 900000 in
private theorem readPlanarModule_projection {C D : SSet.{u}} [C.Quasicategory]
    (F : nerve DeltaOp.{u} ⟶ (action C D).M0) (hF : F ≫ (action C D).p0 = 𝟙 _)
    {x y : LMPlanar.{u}} (g : x ⟶ y)
    (hc : (y.isMod = true → IsCocartesianEdge (action C D).p0 (nerveEdge g.hom ≫ F)) ∧
      (y.isMod = false → IsCocartesianEdge (action C D).pE (nerveEdge g.hom ≫ F ≫ (action C D).L_E))) :
    IsCocartesianEdge (ActFunProj C D) (nerveEdge g ≫ readPlanarModule F hF) := by
  let A := action C D
  have : A.E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : A.M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  let pb := isPullback_relativeNerveReindex planarBase A.F0
  let r := pb.lift (nerveMap planarBase ≫ F) (𝟙 _)
    (by rw [Category.assoc, hF, Category.comp_id, Category.id_comp])
  let e := nerveEdge g ≫ r
  let t := e ≫ relativeNerveMap (planarActionMap C D)
  have he : e ≫ relativeNerveProjection (planarBase ⋙ A.F0) = nerveEdge g := by
    rw [show e = _ from rfl, Category.assoc, IsPullback.lift_snd, Category.comp_id]
  have he₀ : e ≫ relativeNerveReindex planarBase A.F0 = nerveEdge g.hom ≫ F := by
    rw [show e = _ from rfl, Category.assoc, IsPullback.lift_fst, ← Category.assoc,
      nerveEdge_comp_nerveMap]
    rfl
  have ht : t ≫ relativeNerveProjection (cutLM ⋙ A.functor) = nerveEdge g := by
    rw [show t = _ from rfl, Category.assoc, relativeNerveMap_projection, he]
  obtain ⟨z,hz⟩ := targetValue_transport g he
  have hz₀ : HEq (edgeTargetValue (nerveEdge g.hom ≫ F)) z := by
    rw [← he₀]
    exact (targetValue_reindex _ _ _).symm.trans hz
  have hzp : (nerveEdge g.hom ≫ F) ≫ A.p0 = nerveEdge g.hom := by
    rw [Category.assoc, hF, Category.comp_id]
  have hzE := targetValue_map A.πE g.hom hzp z hz₀
  have hzt := targetValue_map (planarActionMap C D) g he z hz
  have hc' : IsCocartesianEdge (relativeNerveProjection (cutLM ⋙ A.functor)) t := by
    apply isCocartesianEdge_of_isEquivalenceInTarget (fun b ↦ A.quasicategory_fiberObj (cutLM.obj b))
    apply (invStruct_targetValue_iff g ht _ hzt).2
    rcases y with ⟨b,n⟩
    cases b
    · have h : ((nerveEdge g.hom ≫ F) ≫ A.L_E) ≫ A.pE = nerveEdge g.hom := by
        rw [Category.assoc, A.L_E_comp_pE, hzp]
      have ha := (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_FE _).1
        (show IsCocartesianEdge A.pE ((nerveEdge g.hom ≫ F) ≫ A.L_E) from
          (Category.assoc (nerveEdge g.hom) F A.L_E).symm ▸ hc.2 rfl)
      exact (invStruct_targetValue_iff g.hom h _ hzE).1 ha
    · have hη : (planarActionMap C D).app ⟨true,n⟩ = 𝟙 _ := by
        change A.functor.map (cutLM.map (𝟙 (inclTrue.obj n))) = _
        exact ((congrArg A.functor.map (cutLM.map_id _)).trans (A.functor.map_id _))
      rw [hη, Category.comp_id]
      exact (invStruct_targetValue_iff g.hom hzp _ hz₀).1
        ((isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_F0 _).1 (hc.1 rfl))
  have hc'' := (HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.isCocartesianEdge_relativeNerveReindex cutLM
    A.quasicategory_fiberObj t).1 hc'
  let a := actionIso C D
  let b := operatorIso.{u}
  have h : a.inv ≫ ActFunProj C D = relativeNerveProjection A.functor ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, actionIso_projection, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have sq : IsPullback a.hom (ActFunProj C D) (relativeNerveProjection A.functor) b.hom :=
    IsPullback.of_horiz_isIso ⟨actionIso_projection (C := C) (D := D)⟩
  apply isCocartesianEdge_of_isPullback sq
  change IsCocartesianEdge (relativeNerveProjection A.functor)
    ((nerveEdge g ≫ readPlanarModule F hF) ≫ a.hom)
  rw [readPlanarModule, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  have hf : t ≫ relativeNerveReindex cutLM A.functor =
      nerveEdge g ≫ r ≫ relativeNerveMap (planarActionMap C D) ≫ relativeNerveReindex cutLM A.functor := by
    change ((nerveEdge g ≫ r) ≫ relativeNerveMap (planarActionMap C D)) ≫ _ = _
    simp only [Category.assoc]
  exact hf ▸ hc''

end HABook

end PlanarProjectionCocartesian

section ReadSectionDegreeOne

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp DeltaOpHom PoFiber PoOp Po0Fiber SimplicialMonoidAction
  deltaObj πPo jPo sPo jPoFiber poFiberToPo inclPo0 inclPo0Fiber po0FiberToPo0 πPo0
  poCartObj poCartLift poCartLift_isStronglyCartesian po0CartLift
  po0FiberToPo0_comp_inclPo0)
open HigherAlgebra.Nerve (nerveNatTransCylinder_comp_nerveMap nerveNatTransCylinder_eqToHom
  nerveMap_whiskerRight_nerveNatTransCylinder)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap cylinderEdge_nerveNatTransCylinder)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HABook.EndomorphismMonad (readWhole readWhole_precomp)
open scoped Simplicial

namespace HABook

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def intervalInclusion {n : DeltaOp.{u}} (v : PoFiber n) : n ⟶ (jPoFiber n).obj v :=
  ⟨⟨fun k ↦ ⟨v.lo.val + k.val, by
      have hk := k.isLt
      have hl := v.le
      have hh := v.hi.isLt
      change k.val < v.hi.val - v.lo.val + 1 at hk
      change v.lo.val ≤ v.hi.val at hl
      omega⟩,
    fun _ _ h ↦ Nat.add_le_add_left h _⟩⟩

private theorem poCartObj_intervalInclusion {n : DeltaOp.{u}} (v : PoFiber n) :
    poCartObj (sPo.obj ((jPoFiber n).obj v)) (intervalInclusion v) =
      (poFiberToPo n).obj v := by
  rcases v with ⟨l,h,hl⟩
  have he (a a' b b' : Fin (n.len.down + 1)) (h₁ : a = a') (h₂ : b = b')
      (w : a ≤ b) (w' : a' ≤ b') : (⟨n,a,b,w⟩ : PoOp.{u}) = ⟨n,a',b',w'⟩ := by
    subst a'; subst b'; rfl
  apply he
  · apply Fin.ext
    exact Nat.add_zero _
  · apply Fin.ext
    change l.val + (h.val - l.val) = h.val
    omega

private def intervalToWholeNat (n : DeltaOp.{u}) :
    poFiberToPo n ⟶ jPoFiber n ⋙ sPo where
  app v := ⟨intervalInclusion v, by
    constructor
    · apply Fin.le_iff_val_le_val.2
      change v.lo.val ≤ v.lo.val + 0
      exact Nat.le_refl _
    · apply Fin.le_iff_val_le_val.2
      change v.lo.val + (v.hi.val - v.lo.val) ≤ v.hi.val
      have hv : v.lo.val ≤ v.hi.val := v.le
      omega⟩
  naturality v w f := by
    apply Subtype.ext
    change intervalInclusion w = intervalInclusion v ≫ (jPoFiber n).map f
    apply congrArg DeltaOpHom.mk
    ext k
    change w.lo.val + k.val = v.lo.val + (w.lo.val + k.val - v.lo.val)
    have h := (leOfHom f).1
    change v.lo.val ≤ w.lo.val at h
    omega

private theorem intervalToWholeNat_cart {n : DeltaOp.{u}} (v : PoFiber n) :
    IsCartesianEdge (nerveMap πPo) (nerveEdge ((intervalToWholeNat n).app v)) := by
  let Y := sPo.obj ((jPoFiber n).obj v)
  let α := intervalInclusion v
  let u := poCartObj Y α
  let w := (poFiberToPo n).obj v
  have h : u = w := poCartObj_intervalInclusion v
  have key {u' : PoOp.{u}} (h' : u = u') :
      IsCartesianEdge (nerveMap πPo)
        (nerveEdge (eqToHom h'.symm ≫ poCartLift Y α)) := by
    subst u'
    rw [eqToHom_refl, Category.id_comp]
    exact (isCartesianEdge_nerveMap_iff_isStronglyCartesian πPo _).2
      (poCartLift_isStronglyCartesian _ _)
  have he : (intervalToWholeNat n).app v = eqToHom h.symm ≫ poCartLift Y α := by
    apply Subtype.ext
    change α = πPo.map (eqToHom h.symm ≫ poCartLift Y α)
    rw [CategoryTheory.Functor.map_comp, eqToHom_map]
    exact (Category.id_comp α).symm
  rw [he]
  exact key h

private theorem intervalToWholeNat_length (n : DeltaOp.{u}) :
    nerveNatTransCylinder (intervalToWholeNat n) ≫ nerveMap jPo =
      CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber n) := by
  let F := jPoFiber n
  let G := (jPoFiber n ⋙ sPo) ⋙ jPo
  let θ : F ⟶ G := Functor.whiskerRight (intervalToWholeNat n) jPo
  have ho (v : PoFiber n) : F.obj v = G.obj v := rfl
  have hp (v : PoFiber n) : θ.app v = eqToHom (ho v) := by
    change jPo.map ((intervalToWholeNat n).app v) = _
    apply congrArg DeltaOpHom.mk
    ext k
    change v.lo.val + (0 + k.val) - v.lo.val = k.val
    omega
  have e : F = G := CategoryTheory.Functor.ext ho fun x y f ↦ by
    have h := θ.naturality f
    rw [hp,hp] at h
    exact (comp_eqToHom_iff _ _ _).1 h
  have hθ : θ = eqToHom e := by
    ext v
    rw [eqToHom_app]
    exact hp v
  rw [nerveNatTransCylinder_comp_nerveMap, show Functor.whiskerRight (intervalToWholeNat n) jPo = θ from rfl,
    hθ, nerveNatTransCylinder_eqToHom]

private def wholeZeroFunctor (n : DeltaOp.{u}) : Po0Fiber n ⥤ HigherAlgebra.BarrBeck.Po0Op.{u} :=
  Discrete.functor (fun _ ↦ ⟨deltaObj 0,0⟩)

private def intervalToWholeNatZero (n : DeltaOp.{u}) :
    po0FiberToPo0 n ⟶ wholeZeroFunctor n where
  app v := ⟨⟨⟨fun _ ↦ v.as.down, fun _ _ _ ↦ le_rfl⟩⟩, rfl⟩
  naturality x y f := by
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    rw [hf, CategoryTheory.Functor.map_id (po0FiberToPo0 n),
      CategoryTheory.Functor.map_id (wholeZeroFunctor n), Category.id_comp, Category.comp_id]

private theorem intervalToWholeNat_diagonal (n : DeltaOp.{u}) :
    nerveMap (inclPo0Fiber n) ▷ Δ[1] ≫ nerveNatTransCylinder (intervalToWholeNat n) =
      nerveNatTransCylinder (intervalToWholeNatZero n) ≫ nerveMap inclPo0 := by
  rw [nerveMap_whiskerRight_nerveNatTransCylinder, nerveNatTransCylinder_comp_nerveMap]
  let B := Po0Fiber n
  let F := inclPo0Fiber n ⋙ poFiberToPo n
  let F' := po0FiberToPo0 n ⋙ inclPo0
  let G := inclPo0Fiber n ⋙ (jPoFiber n ⋙ sPo)
  let G' := wholeZeroFunctor n ⋙ inclPo0
  let θ := (inclPo0Fiber n).whiskerLeft (intervalToWholeNat n)
  let θ' := Functor.whiskerRight (intervalToWholeNatZero n) inclPo0
  have hF : F = F' := (po0FiberToPo0_comp_inclPo0 n).symm
  have hG : G = G' := Discrete.functor_ext fun x ↦ by
    change sPo.obj (deltaObj (x.down.val - x.down.val)) = _
    rw [Nat.sub_self]
    rfl
  have hθ : θ = eqToHom hF ≫ θ' ≫ eqToHom hG.symm := by
    ext v
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    apply Subtype.ext
    let e₁ := congrArg (fun T : B ⥤ PoOp.{u} ↦ T.obj v) hF
    let e₂ := congrArg (fun T : B ⥤ PoOp.{u} ↦ T.obj v) hG.symm
    change intervalInclusion ((inclPo0Fiber n).obj v) =
      πPo.map (eqToHom e₁ ≫ θ'.app v ≫ eqToHom e₂)
    have he₁ : πPo.map (eqToHom e₁) = 𝟙 (πPo.obj (F.obj v)) := by
      rw [eqToHom_map,
        show congrArg πPo.obj e₁ = (rfl : πPo.obj (F.obj v) = _) from Subsingleton.elim _ _,
        eqToHom_refl]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he₁]
    erw [Category.id_comp]
    apply congrArg DeltaOpHom.mk
    ext k
    change v.as.down.val + k.val = v.as.down.val
    have hk : k.val = 0 := by
      have h := k.isLt
      change k.val < v.as.down.val - v.as.down.val + 1 at h
      omega
    exact (congrArg (v.as.down.val + ·) hk).trans (Nat.add_zero _)
  have aux {F F' G G' : B ⥤ PoOp.{u}} (e : F = F') (e' : G = G')
      (t : F ⟶ G) (t' : F' ⟶ G') (h : t = eqToHom e ≫ t' ≫ eqToHom e'.symm) :
      nerveNatTransCylinder t = nerveNatTransCylinder t' := by
    subst F' G'
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at h
    rw [h]
  exact aux hF hG θ θ' hθ

end

end HABook

end ReadSectionDegreeOne

section ReadSectionDegreeOneTransport

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp PoFiber PoOp SimplicialMonoidAction deltaObj πPo πPo0
  jPo sPo jPoFiber poFiberToPo inclPo0 inclPo0Fiber poFiber_one_cases)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap cylinderEdge_nerveNatTransCylinder)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HABook.EndomorphismMonad (readWhole readWhole_precomp)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000 in
private theorem readWhole_degreeOne_cylinder (A : SimplicialMonoidAction.{u})
    [A.E.Quasicategory] [A.M.Quasicategory]
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (z : nerve DeltaOp.{u} ⟶ A.StrM_all)
    (hz : z ≫ A.q_all = 𝟙 _)
    (hd : z ≫ A.restAll = (z ≫ A.q_all) ≫ A.constStr0 G₀ hG₀)
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (hy : (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex (deltaObj 1))) ≫
          pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι).app (op ⦋0⦌) y =
      z.app (op ⦋0⦌) (nerveVertex (deltaObj 1)))
    (hcart : ∀ v : PoFiber (deltaObj 1),
      IsCocartesianEdge A.q_all (nerveEdge (intervalInclusion v) ≫ z)) :
    ∃ H : nerve (PoFiber (deltaObj.{u} 1)) ⊗ (Δ[1] : SSet.{u}) ⟶ A.M0,
      SSet.ι₀ ≫ H = A.strictStringDiagram G₀ hG₀ (deltaObj 1) y ∧
      SSet.ι₁ ≫ H = nerveMap (jPoFiber (deltaObj 1)) ≫ readWhole A z ∧
      H ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber (deltaObj 1)) ∧
      nerveMap (inclPo0Fiber (deltaObj 1)) ▷ Δ[1] ≫ H = SSet.const G₀ ∧
      ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H) := by
  let n := deltaObj.{u} 1
  let θ := intervalToWholeNat n
  let P := nerve (PoFiber n)
  let N := nerveNatTransCylinder θ
  let t : P ⊗ Δ[1] ⟶ pullback (nerveMap πPo) (z ≫ A.q_all) :=
    pullback.lift N (N ≫ nerveMap πPo) (by rw [hz, Category.comp_id])
  have ht : t ≫ pullback.fst _ _ = N := pullback.lift_fst _ _ _
  have ht' : t ≫ pullback.snd _ _ = N ≫ nerveMap πPo := pullback.lift_snd _ _ _
  let H := t ≫ A.strAllTranspose z
  have hp : H ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ nerveMap (jPoFiber n) := by
    change t ≫ A.strAllTranspose z ≫ A.p0 = _
    erw [Category.assoc, A.strAllTranspose_over, ← Category.assoc, ht]
    exact intervalToWholeNat_length n
  have h₀ : SSet.ι₀ ≫ H = A.strictStringDiagram G₀ hG₀ n y := by
    change (SSet.ι₀ ≫ (t ≫ A.strAllTranspose z)) = _
    rw [← Category.assoc]
    apply strictStringIntervalEvaluation A G₀ hG₀ z (nerveVertex n) n y hy
    · exact (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) ht).trans
        (ι₀_nerveNatTransCylinder θ))
    · rw [Category.assoc, ht', ← Category.assoc, show N = _ from rfl, ι₀_nerveNatTransCylinder]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro v
      refine ComposableArrows.ext (fun _ ↦ rfl) fun j hj ↦ ?_
      change 𝟙 n = (𝟙 n ≫ 𝟙 n) ≫ 𝟙 n
      rw [Category.id_comp, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ H = nerveMap (jPoFiber n) ≫ readWhole A z := by
    rw [show H = _ from rfl, ← Category.assoc, readWhole, ← Category.assoc]
    apply congrArg (· ≫ A.strAllTranspose z)
    have hN₁ : SSet.ι₁ ≫ N = nerveMap (jPoFiber n) ≫ nerveMap sPo :=
      (ι₁_nerveNatTransCylinder θ).trans (nerveMap_comp_nerveMap _ _).symm
    apply pullback.hom_ext
    · rw [Category.assoc SSet.ι₁ t, Category.assoc (nerveMap (jPoFiber n)), ht, hN₁,
        pullback.lift_fst]
      exact (congrArg (nerveMap (jPoFiber n) ≫ ·) ((Category.assoc z A.q_all _).symm.trans
        ((congrArg (· ≫ nerveMap sPo) hz).trans (Category.id_comp _)))).symm
    · rw [Category.assoc SSet.ι₁ t, Category.assoc (nerveMap (jPoFiber n)), ht',
        ← Category.assoc SSet.ι₁, hN₁,
        pullback.lift_snd, Category.comp_id, Category.assoc]
      rfl
  have hd' : nerveMap (inclPo0Fiber n) ▷ Δ[1] ≫ H = SSet.const G₀ := by
    let k := nerveMap (inclPo0Fiber n) ▷ (Δ[1] : SSet.{u})
    let N₀ := nerveNatTransCylinder (intervalToWholeNatZero n)
    let t₀ : _ ⟶ pullback (nerveMap πPo0) (z ≫ A.q_all) :=
      pullback.lift N₀ (N₀ ≫ nerveMap πPo0) (by rw [hz, Category.comp_id])
    have ht₀ : t₀ ≫ pullback.fst _ _ = N₀ := pullback.lift_fst _ _ _
    have ht₀' : t₀ ≫ pullback.snd _ _ = N₀ ≫ nerveMap πPo0 := pullback.lift_snd _ _ _
    have hkN : k ≫ N = N₀ ≫ nerveMap inclPo0 := intervalToWholeNat_diagonal n
    have hk : k ≫ t = t₀ ≫ SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) := by
      have hπ := nerveMap_comp_nerveMap inclPo0 πPo
      let m := SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all)
      change k ≫ t = t₀ ≫ m
      apply pullback.hom_ext
      · have hcomp : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap inclPo0 :=
          pullback.lift_fst _ _ _
        rw [Category.assoc k t, Category.assoc t₀ m, ht, hkN, hcomp, ← Category.assoc t₀, ht₀]
      · have hcomp : SimplicialMonoidAction.po0ToPoPullback (z ≫ A.q_all) ≫
            pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
        rw [Category.assoc k t, Category.assoc t₀ m, ht', ← Category.assoc k N, hkN,
          Category.assoc, hπ, hcomp, ht₀']
        rfl
    change k ≫ (t ≫ A.strAllTranspose z) = _
    rw [← Category.assoc, hk, Category.assoc, strAll_fixedDiagonal A G₀ hG₀ z hd, SSet.comp_const]
  refine ⟨H,h₀,h₁,hp,hd', fun v ↦ ?_⟩
  let a := v.obj 0
  let e := CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ t
  have he : e ≫ pullback.fst _ _ = nerveEdge (θ.app a) := by
    rw [show e = _ from rfl, Category.assoc, ht]
    apply SSet.yonedaEquiv.injective
    rw [show nerveEdge (θ.app a) = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (θ.app a)) from rfl,
      Equiv.apply_symm_apply]
    exact cylinderEdge_nerveNatTransCylinder θ v
  have hp' : nerveEdge (θ.app a) ≫ nerveMap πPo = nerveEdge (intervalInclusion a) := by
    rw [nerveEdge_comp_nerveMap]
    congr 1
  have he' : e ≫ pullback.snd _ _ = nerveEdge (intervalInclusion a) := by
    let k := CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))
    calc
      _ = k ≫ (N ≫ nerveMap πPo) := (Category.assoc _ _ _).trans (congrArg (k ≫ ·) ht')
      _ = (e ≫ pullback.fst _ _) ≫ nerveMap πPo :=
        (Category.assoc k N _).symm.trans
          (congrArg (· ≫ nerveMap πPo) ((congrArg (k ≫ ·) ht.symm).trans (Category.assoc _ _ _).symm))
      _ = _ := (congrArg (· ≫ nerveMap πPo) he).trans hp'
  let g := nerveEdge (intervalInclusion a)
  let z' := g ≫ z
  let e' : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap πPo) (z' ≫ A.q_all) :=
    pullback.lift (nerveEdge (θ.app a)) (𝟙 _) (by
      rw [Category.id_comp, show z' = _ from rfl, Category.assoc, hz, Category.comp_id, hp'])
  have hc := (A.isCocartesianEdge_q_all_iff z').1 (hcart a) e'
    (by rw [show e' = _ from rfl, pullback.lift_fst]; exact intervalToWholeNat_cart a)
  have heq : e' ≫ A.strAllTranspose z' = e ≫ A.strAllTranspose z := by
    let k := pullback.map (nerveMap πPo) (z' ≫ A.q_all)
      (nerveMap πPo) (z ≫ A.q_all) (𝟙 _) g (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp])
      (by rw [Category.comp_id, show z' = _ from rfl, Category.assoc])
    have hk : A.strAllTranspose z' = k ≫ A.strAllTranspose z :=
      A.strAllTranspose_precomp_eq g z z' rfl
    rw [hk, ← Category.assoc]
    apply congrArg (· ≫ A.strAllTranspose z)
    have hk₀ : k ≫ pullback.fst _ _ = pullback.fst _ _ :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hk₁ : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hk₀, he]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hk₁, ← Category.assoc e', he']
      rw [show e' = _ from rfl, pullback.lift_snd, Category.id_comp]
  have heq' : e ≫ A.strAllTranspose z = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H :=
    Category.assoc _ _ _
  have hc' : IsCocartesianEdge A.p0 (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H) :=
    (heq.trans heq') ▸ hc
  have hdeg : (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H) ≫ A.p0 =
      SSet.const (nerveVertex ((jPoFiber n).obj a)) := by
    rw [Category.assoc, hp, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    A.isCocartesianFibration_p0).1
  have : A.M0.Quasicategory := A.quasicategory_M0
  exact cocartesian_over_const_isEquivalence A.p0 _ hc' _ hdeg

end HABook

end ReadSectionDegreeOneTransport

section ReadAmbientModule

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck (DeltaOp LMPlanar cutLM inclTrue deltaObj)
open HigherAlgebra.BarrBeck.CutReplacement (R incl)
open HABook.WeakApproximationAlgebra (IsAlgebra)
open HABook.EndomorphismMonad (action actionFibration fullCut fullCut_fac replacedCut cutBase cutBase_zero
  cutTotal cutPullback moduleIn mono_moduleIn moduleMap moduleMap_zero modulePlanar modulePlanar_cut
  overMap_eq cutAll_vertex inclTrue_fullCut)
open HASpec.BarrBeck
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint
  exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.SimplicialMap
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem uncurried_eq_at_endpoint {P X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ (ihom P).obj X)
    (i : Fin 2) :
    CartesianMonoidalCategory.lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry e =
      (functionSpaceVertexEquiv P X).symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  exact (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app e
    (stdSimplex.obj₀Equiv.symm i)).symm

private def moduleComparisonHomotopy {P X : SSet.{u}} {f g : P ⟶ X}
    (H : P ⊗ (Δ[1] : SSet.{u}) ⟶ X) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := ((SSet.Subcomplex.isInitialBot (X := P)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem uncurried_map_vertex {P X : SSet.{u}} (f : P ⟶ X)
    {a : SSet.{u}} (h : a ⟶ (Δ[0] : SSet.{u})) :
    uncurry (h ≫ functionSpaceDiagramPoint f) = CartesianMonoidalCategory.fst P a ≫ f := by
  rw [stdSimplex.isTerminalObj₀.hom_ext h (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
  exact uncurry_functionSpaceDiagramPoint f a

private theorem quasicategory_fixedRestriction {P I X S : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ S) (hp : categoricalFibrations p) {a : P ⟶ S}
    (i : I ⟶ P) [Mono i] {Q : (P ⟶ X) → Prop}
    (t : I ⟶ X) (ht : t ≫ p = i ≫ a) :
    (pullback (mapsOverInclusion a p Q ≫ (pre i).app X) (functionSpaceDiagramPoint t)).Quasicategory := by
  let U := mapsOverSubcomplex a p Q
  let V := FunOver (i ≫ a) p
  let j := pullback.fst ((ihom I).map p) (functionSpaceDiagramPoint (i ≫ a))
  have : Mono j := mono_fst _ _
  obtain ⟨r,hr,hfr⟩ := exists_overMappingSpace_precomp (p := p) i (rfl : i ≫ a = i ≫ a)
  let v := (overMappingSpaceVertexEquiv (Over.mk (i ≫ a)) (Over.mk p)).symm (Over.homMk t ht)
  let b : (Δ[0] : SSet.{u}) ⟶ V := SSet.const v
  have hb : b ≫ j = functionSpaceDiagramPoint t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    apply (functionSpaceVertexEquiv I X).symm.injective
    change _ = (functionSpaceVertexEquiv I X).symm (functionSpaceVertexEquiv I X t)
    rw [Equiv.symm_apply_apply]
    exact (functionSpaceVertexEquiv_symm_fst v).trans (by
      dsimp only [v]
      rw [Equiv.apply_symm_apply]
      rfl)
  have hR : (U.ι ≫ r) ≫ j = mapsOverInclusion a p Q ≫ (pre i).app X := by
    exact (Category.assoc _ _ _).trans ((congrArg (U.ι ≫ ·) hr).trans (Category.assoc _ _ _).symm)
  have sq := restrictionPullback (U.ι ≫ r) b j hR hb
  have : InnerFibration r := ((quasicategoryIsofibrations_iff r).1
    (categoricalFibrations_le_quasicategoryIsofibrations r (hfr inferInstance hp))).1
  have : InnerFibration (U.ι ≫ r) := innerFibration_fullSubcategory_ι_comp
  have hs : InnerFibration (pullback.snd (mapsOverInclusion a p Q ≫ (pre i).app X)
      (functionSpaceDiagramPoint t)) :=
    (SSet.innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations _))
  exact quasicategory_of_innerFibration
    (pullback.snd (mapsOverInclusion a p Q ≫ (pre i).app X) (functionSpaceDiagramPoint t))

set_option maxHeartbeats 1000000 in
private theorem exists_ambientModule_homotopy (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (J : nerve R.{u} ⟶ ActFun C D) (hJ : J ≫ ActFunProj C D = replacedCut)
    (hA : IsAlgebra lmMap replacedCut (ActFunProj C D ≫ lmMap) J) :
    ∃ x : (LModFun C D : SSet.{u}) _⦋0⦌,
      ∃ H : SSet.Homotopy J (replacedCut ≫ overMap x.1),
        H.h ≫ ActFunProj C D = CartesianMonoidalCategory.fst _ _ ≫ replacedCut ∧
        moduleColorCut ▷ Δ[1] ≫ H.h = CartesianMonoidalCategory.fst _ _ ≫ moduleColorCut ≫ J ∧
        ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H.h) := by
  let X := ActFun C D
  let p := ActFunProj C D
  let q := p ≫ lmMap
  let S := mapsOverSubcomplex (𝟙 LM.{u}) p (IsOperadMap lmMap q)
  let S' := mapsOverSubcomplex replacedCut p (IsAlgebra lmMap replacedCut q)
  let d := mapsOverInclusion (𝟙 LM.{u}) p (IsOperadMap lmMap q)
  let d' := mapsOverInclusion replacedCut p (IsAlgebra lmMap replacedCut q)
  let a := moduleColorCut.{u} ≫ J
  have ha : a ≫ p = moduleColor := by rw [show a = _ from rfl, Category.assoc, hJ, moduleColorCut_over]
  let z := functionSpaceDiagramPoint a
  let B := pullback (d ≫ (pre moduleColor).app X) z
  let B' := pullback (d' ≫ (pre moduleColorCut).app X) z
  let r : B ⟶ S := pullback.fst _ _
  let r' : B' ⟶ S' := pullback.fst _ _
  obtain ⟨m,hm,em⟩ := fixedModuleAmbientRestriction C D a ha
  obtain ⟨j,hj,hj'⟩ := exists_mapsOverInclusion_app_eq J hJ hA
  let j₀ : (Δ[0] : SSet.{u}) ⟶ S' := SSet.const j
  have hj₀ : j₀ ≫ d' = functionSpaceDiagramPoint J := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hj]
    exact (Equiv.apply_symm_apply _ _).symm
  have hJ₀ : j₀ ≫ (d' ≫ (pre moduleColorCut).app X) = 𝟙 _ ≫ z := by
    rw [← Category.assoc, hj₀, Category.id_comp]
    change functionSpaceDiagramPoint J ≫ (pre moduleColorCut).app X =
      functionSpaceDiagramPoint (moduleColorCut ≫ J)
    change SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ J) ≫ (pre moduleColorCut).app X =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (moduleColorCut ≫ J))
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact functionSpaceVertexEquiv_pre _ _
  let j' : B' _⦋0⦌ := SSet.yonedaEquiv (pullback.lift j₀ (𝟙 _) hJ₀)
  have hj'₀ : r'.app (op ⦋0⦌) j' = j := by
    rw [← SSet.yonedaEquiv_comp, show r' = _ from rfl, pullback.lift_fst, SSet.yonedaEquiv_const]
  obtain ⟨hX,hp,_,_⟩ := actionFibration C D
  have : (ActFun C D).Quasicategory := hX
  have : Mono moduleColorCut := stdSimplex.isTerminalObj₀.mono_from _
  have : B'.Quasicategory := quasicategory_fixedRestriction p hp.categoricalFibrations
    moduleColorCut a (ha.trans moduleColorCut_over.symm)
  have hmq := IsCategoricalEquivalence.of_categoricalEquivalences m em
  have hmc := (isGeometricEquivalence_iff m).1 hmq
  obtain ⟨k,⟨i⟩⟩ := hmc.2.mem_essImage (HomotopyCategory.mk j')
  let k' : B _⦋0⦌ := HomotopyCategory.objEquiv k
  let x₀ := r.app (op ⦋0⦌) k'
  let x : (LModFun C D : SSet.{u}) _⦋0⦌ := ⟨x₀.val, by
    have h := prop_of_mapsOverSubcomplex x₀
    rw [functionSpaceVertexEquiv_symm_mapsOverInclusion, ← overMap_eq] at h
    change x₀.val ∈ (AlgOver lmMap (𝟙 LM.{u}) p).obj (op ⦋0⦌)
    unfold AlgOver
    exact (mem_fullSubcategory_obj_zero
      (fun z : (FunOver (𝟙 LM.{u}) p).HomotopyCategory ↦
        IsOperadMap (𝟙 LM.{u} ≫ lmMap) q (overMap (HomotopyCategory.objEquiv z)))
      x₀.val).2 (by
        change IsOperadMap (𝟙 LM.{u} ≫ lmMap) q (overMap x₀.val)
        rwa [Category.id_comp])⟩
  have hx : (overMappingSpaceVertexEquiv _ _ x₀.val).left = overMap x.1 :=
    (overMap_eq _).symm
  have hi : HomotopyCategory.mk j' ≅ HomotopyCategory.mk (m.app (op ⦋0⦌) k') := by
    change HomotopyCategory.mk j' ≅ (mapHomotopyCategory m).obj (HomotopyCategory.mk k')
    rw [show HomotopyCategory.mk k' = k from HomotopyCategory.objEquiv.symm_apply_apply _]
    exact i.symm
  obtain ⟨l,hl⟩ := exists_edge_of_homotopyCategory_hom hi.hom
  have hlI : IsIso (SSet.HomotopyCategory.homMk l) := by rw [hl]; infer_instance
  let b : (Δ[1] : SSet.{u}) ⟶ B' := SSet.yonedaEquiv.symm l.edge
  have hb₀ : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = j' := by
    calc
      _ = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ b) := by
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      _ = _ := by
        rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv b = l.edge from
          Equiv.apply_symm_apply _ _]
        exact l.src_eq.trans (Equiv.apply_symm_apply _ _)
  have hb₁ : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = m.app (op ⦋0⦌) k' := by
    calc
      _ = SSet.yonedaEquiv (stdSimplex.δ 0 ≫ b) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      _ = _ := by
        rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv b = l.edge from
          Equiv.apply_symm_apply _ _]
        exact l.tgt_eq.trans (Equiv.apply_symm_apply _ _)
  let e := b ≫ r' ≫ d'
  let K := uncurry e
  have hk : IsEquivalenceEdge e := by
    let j := (l.map r').map d'
    have : IsIso (SSet.HomotopyCategory.homMk j) := by
      change IsIso (SSet.HomotopyCategory.homMk ((l.map r').map d'))
      rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk]
      infer_instance
    apply isIso_homMk_of_edge_eq j (Edge.mk' (SSet.yonedaEquiv e)) ?_ inferInstance
    change (r' ≫ d').app (op ⦋1⦌) l.edge = SSet.yonedaEquiv (b ≫ (r' ≫ d'))
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv b = l.edge from Equiv.apply_symm_apply _ _]
  have hk₀ : SSet.ι₀ ≫ K = J := by
    change CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry e = _
    rw [uncurried_eq_at_endpoint]
    have h₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        d'.app (op ⦋0⦌) j :=
      congrArg (d'.app (op ⦋0⦌)) ((congrArg (r'.app (op ⦋0⦌)) hb₀).trans hj'₀)
    rw [h₀, hj, Equiv.symm_apply_apply]
  have hk₁ : SSet.ι₁ ≫ K = replacedCut ≫ overMap x.1 := by
    change CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ uncurry e = _
    rw [uncurried_eq_at_endpoint]
    have h₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (m ≫ r' ≫ d').app (op ⦋0⦌) k' := congrArg ((r' ≫ d').app (op ⦋0⦌)) hb₁
    have hm' : m ≫ r' ≫ d' = r ≫ d ≫ (pre replacedCut).app X := hm
    rw [h₁, hm']
    change (functionSpaceVertexEquiv _ _).symm
      (((pre replacedCut).app X).app (op ⦋0⦌) (d.app (op ⦋0⦌) x₀)) = _
    rw [functionSpaceVertexEquiv_symm_pre, show d = _ from rfl,
      functionSpaceVertexEquiv_symm_mapsOverInclusion]
    exact congrArg (replacedCut ≫ ·) hx
  refine ⟨x, moduleComparisonHomotopy K hk₀ hk₁, ?_, ?_, (isEquivalenceEdge_iff_pointwise e).1 hk⟩
  · change uncurry e ≫ p = _
    rw [← uncurry_natural_right]
    have hp' : d' ≫ (ihom (nerve R.{u})).map p =
        stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint replacedCut :=
      mapsOverInclusion_comp_map replacedCut p (IsAlgebra lmMap replacedCut q)
    have he' : e ≫ (ihom (nerve R.{u})).map p =
        ((b ≫ r') ≫ stdSimplex.isTerminalObj₀.from _) ≫ functionSpaceDiagramPoint replacedCut := by
      change (b ≫ r' ≫ d') ≫ _ = _
      rw [Category.assoc b, Category.assoc r', hp', ← Category.assoc b, ← Category.assoc]
    rw [he']
    exact uncurried_map_vertex replacedCut _
  · change moduleColorCut ▷ Δ[1] ≫ uncurry e = _
    have h := pullback.condition (f := d' ≫ (pre moduleColorCut).app X) (g := z)
    have he : e ≫ (pre moduleColorCut).app X = (b ≫ pullback.snd _ _) ≫ z := by
      change (b ≫ r' ≫ d') ≫ (pre moduleColorCut).app X = _
      rw [Category.assoc b, Category.assoc r', show r' = _ from rfl, h, ← Category.assoc]
    calc
      _ = uncurry (e ≫ (pre moduleColorCut).app X) := by
        apply curry_injective
        rw [← curry_pre_app, curry_uncurry, curry_uncurry]
      _ = _ := by rw [he, uncurried_map_vertex a]

end HABook

end ReadAmbientModule

section LiftMixedModuleHomotopy

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp SimplicialMonoidAction cutLM inclTrue deltaObj)
open HigherAlgebra.BarrBeck.CutReplacement (incl)
open HigherAlgebra.Quasicategory
open HABook.EndomorphismMonad (action actionFibration fullCut fullCut_fac replacedCut cutBase cutBase_zero
  cutTotal cutPullback moduleIn mono_moduleIn moduleMap moduleMap_zero modulePlanar modulePlanar_cut
  overMap_eq actionIso inclTrue_fullCut)
open HASpec.BarrBeck
open HABook.WeakApproximationAlgebra (IsAlgebra)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem mixed_ι₀_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      SSet.ι₀_fst, Category.id_comp, Category.assoc, SSet.ι₀_fst, Category.comp_id]
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, SSet.ι₀_snd,
      Category.assoc, SSet.ι₀_snd, SSet.comp_const]

private theorem mixed_ι₁_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      SSet.ι₁_fst, Category.id_comp, Category.assoc, SSet.ι₁_fst, Category.comp_id]
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, SSet.ι₁_snd,
      Category.assoc, SSet.ι₁_snd, SSet.comp_const]

private theorem mixed_ι₁_constantCylinder {K X : SSet.{u}} (v : K _⦋0⦌)
    (Y : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (g : X _⦋0⦌)
    (h : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ Y = SSet.const g) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ≫ (SSet.ι₁ ≫ Y) = SSet.const g := by
  rw [← Category.assoc, ← mixed_ι₁_whiskerRight, Category.assoc]
  have hq : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ Δ[1] =
      CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
  rw [hq, Category.assoc (CartesianMonoidalCategory.snd _ _), h, SSet.comp_const, SSet.comp_const]

set_option maxHeartbeats 1800000 in
private theorem moduleOfPlanarAtZero {C D : SSet.{u}}
    (x : (LModFun C D : SSet.{u}) _⦋0⦌) (g : ((ihom D).obj C) _⦋0⦌)
    (h : (SSet.const (nerveVertex (deltaObj 0)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ modulePlanar x =
      SSet.const ((moduleIn (action C D)).app (op ⦋0⦌) g)) :
    (forgetFun C D).app (op ⦋0⦌) x = g := by
  let A := action C D
  let z : (nerve DeltaOp.{u}) _⦋0⦌ := nerveVertex (deltaObj 0)
  let G₀ := (moduleIn A).app (op ⦋0⦌) g
  let pb := cutPullback (C := C) (D := D)
  have h' := congrArg (· ≫ cutTotal C D) h
  rw [Category.assoc, modulePlanar_cut, ← Category.assoc, SSet.const_comp, cutBase_zero] at h'
  have hm : Mono (moduleIn A) := mono_moduleIn A
  have hzero := ConcreteCategory.congr_hom (congr_app (moduleMap_zero (C := C) (D := D))
    (op ⦋0⦌)) x
  have hx₁ : ((moduleMap C D).app (op ⦋0⦌) x) =
      functionSpaceVertexEquiv _ _ (overMap x.1) :=
    (Equiv.symm_apply_eq _).1 (functionSpaceVertexEquiv_symm_fst x.1 |>.trans
      (overMap_eq x.1).symm)
  change (evalAtVertex (nerveEquiv.symm objM) (ActFun C D)).app (op ⦋0⦌)
      ((moduleMap C D).app (op ⦋0⦌) x) =
    (cutTotal C D).app (op ⦋0⦌)
      ((moduleIn A).app (op ⦋0⦌) ((forgetFun C D).app (op ⦋0⦌) x)) at hzero
  rw [hx₁, evalAtVertex_app_functionSpaceVertexEquiv] at hzero
  have hc := congrArg SSet.yonedaEquiv h'
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hc
  have hv : moduleIn A ≫ A.p0 = SSet.const z := by
    rw [moduleIn, Category.assoc, SimplicialMonoidAction.p0,
      (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).w, SSet.comp_const]
    rfl
  have hp₀ (g' : A.M _⦋0⦌) :
      (SSet.const ((moduleIn A).app (op ⦋0⦌) g') : (Δ[0] : SSet.{u}) ⟶ A.M0) ≫ A.p0 =
        SSet.const z := by
    let j : (Δ[0] : SSet.{u}) ⟶ A.M := SSet.const g'
    have hj : j ≫ moduleIn A = SSet.const ((moduleIn A).app (op ⦋0⦌) g') := SSet.const_comp g' (moduleIn A)
    rw [← hj, Category.assoc, hv, SSet.comp_const]
  have hV : (SSet.const ((moduleIn A).app (op ⦋0⦌) ((forgetFun C D).app (op ⦋0⦌) x)) :
      (Δ[0] : SSet.{u}) ⟶ A.M0) = SSet.const G₀ := by
    apply pb.hom_ext
    · rw [SSet.const_comp, SSet.const_comp, ← hzero, hc]
    · exact (hp₀ _).trans (hp₀ g).symm
  exact (CategoryTheory.mono_iff_injective ((moduleIn A).app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app _).1 hm _) (const_vertex_injective hV)

set_option maxHeartbeats 1200000 in
private theorem mixedModuleHomotopy {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : nerve DeltaOp.{u} ⟶ (action C D).M0) (hF : F ≫ (action C D).p0 = 𝟙 _)
    (G : D ⟶ C)
    (hF₀ : (SSet.const (nerveVertex (deltaObj 0)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ F =
      SSet.const ((moduleIn (action C D)).app (op ⦋0⦌) (functionSpaceVertexEquiv D C G)))
    (hp : ∀ {x y : HigherAlgebra.BarrBeck.LMPlanar.{u}} (f : x ⟶ y)
      (j : ULift.{u} (Fin ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).obj x).arity)),
      ComposableArrows.mk₁ ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).map f) =
        ComposableArrows.mk₁ (HigherAlgebra.FinitePointed.ρ
          ((cutLM ⋙ HigherAlgebra.BarrBeck.lmForget).obj x) j) →
      IsCocartesianEdge (ActFunProj C D) (nerveEdge f ≫ readPlanarModule F hF)) :
    ∃ x : (LModFun C D : SSet.{u}) _⦋0⦌,
      (forgetFun C D).app (op ⦋0⦌) x = functionSpaceVertexEquiv D C G ∧
      ∃ H : SSet.Homotopy F (modulePlanar x),
        H.h ≫ (action C D).p0 = CartesianMonoidalCategory.fst _ _ ∧
        CartesianMonoidalCategory.lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ H.h =
          SSet.const ((moduleIn (action C D)).app (op ⦋0⦌) (functionSpaceVertexEquiv D C G)) ∧
        ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H.h) := by
  let A := action C D
  have : A.E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : A.M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  have : A.M0.Quasicategory := A.quasicategory_M0
  have : InnerFibration A.p0 := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 A.isCocartesianFibration_p0).1
  let L := nerve DeltaOp.{u}
  let p := ActFunProj C D
  let z := nerveVertex (deltaObj.{u} 0)
  let g := functionSpaceVertexEquiv D C G
  let G₀ := (moduleIn A).app (op ⦋0⦌) g
  let I := nerveMap inclTrue.{u} ≫ nerveMap (incl cutLM)
  let B := readPlanarModule F hF
  obtain ⟨hX,hp',_,_⟩ := actionFibration C D
  have : (ActFun C D).Quasicategory := hX
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp').1
  have hB : B ≫ p = fullCut := readPlanarModule_over F hF
  obtain ⟨J,hJ,hJB⟩ := extends_over_replacedCut p hp' B hB
  have hJ' : IsAlgebra lmMap replacedCut (p ≫ lmMap) J :=
    isAlgebra_replacedCut_of_planar p hp' B J hJ hJB hp
  obtain ⟨x,H,hH,hH₀,hHi⟩ := exists_ambientModule_homotopy C D J hJ hJ'
  have hI : I ≫ replacedCut = cutBase := by
    rw [show I = _ from rfl, Category.assoc, fullCut_fac, inclTrue_fullCut]
  have hIx : (I.app (op ⦋0⦌)) z = nerveVertex ((incl cutLM).obj (inclTrue.obj (deltaObj 0))) := rfl
  have ht : F ≫ cutTotal C D = I ≫ J := by
    have h := readPlanarModule_true F hF
    have h' := congrArg (· ≫ (actionIso C D).inv) h
    rw [Category.assoc, Category.assoc (readPlanarModule F hF), Iso.hom_inv_id,
      Category.comp_id, Category.assoc] at h'
    rw [show I = _ from rfl, Category.assoc, hJB]
    exact h'.symm
  let K := I ▷ (Δ[1] : SSet.{u}) ≫ H.h
  have hK : K ≫ p = CartesianMonoidalCategory.fst _ _ ≫ cutBase := by
    rw [show K = _ from rfl, Category.assoc, hH,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, hI]
  let pb := cutPullback (C := C) (D := D)
  let Y := pb.lift K (CartesianMonoidalCategory.fst L (Δ[1] : SSet.{u})) hK
  have hY : Y ≫ cutTotal C D = K := pb.lift_fst _ _ _
  have hY' : Y ≫ A.p0 = CartesianMonoidalCategory.fst _ _ := pb.lift_snd _ _ _
  have ht₀ : SSet.ι₀ ≫ Y = F := by
    apply pb.hom_ext
    · rw [Category.assoc, hY, show K = _ from rfl, ← Category.assoc,
        mixed_ι₀_whiskerRight, Category.assoc, H.h₀, ht]
    · rw [Category.assoc, hY', SSet.ι₀_fst, hF]
  have ht₁ : SSet.ι₁ ≫ Y = modulePlanar x := by
    apply pb.hom_ext
    · rw [Category.assoc, hY, show K = _ from rfl, ← Category.assoc,
        mixed_ι₁_whiskerRight, Category.assoc, H.h₁, ← Category.assoc, hI, modulePlanar_cut]
    · rw [Category.assoc, hY', SSet.ι₁_fst, EndomorphismMonad.modulePlanar_over]
  have hyt : CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _) ≫ Y = SSet.const G₀ := by
    have hI₀ : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ L) ≫ I = moduleColorCut := by
      rw [SSet.const_comp, hIx]
    have he : CartesianMonoidalCategory.lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ I ▷ Δ[1] =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ moduleColorCut ▷ Δ[1] := by
      rw [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp, SSet.const_comp, hIx]
      rfl
    apply pb.hom_ext
    · rw [Category.assoc, hY, show K = _ from rfl, ← Category.assoc, he, Category.assoc,
        hH₀, CartesianMonoidalCategory.lift_fst_assoc]
      have h : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ L) ≫ (I ≫ J) = SSet.const (G₀) ≫ cutTotal C D := by
        rw [← ht, ← Category.assoc, hF₀]
      rw [← hI₀, Category.assoc (SSet.const z), h, ← Category.assoc, SSet.comp_const]
    · rw [Category.assoc, hY', CartesianMonoidalCategory.lift_fst]
      have hf := congrArg (· ≫ A.p0) hF₀
      rw [Category.assoc, hF, Category.comp_id] at hf
      let v : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
      have h := congrArg (v ≫ ·) hf
      rw [SSet.comp_const, ← Category.assoc, SSet.comp_const] at h
      exact h
  have hG : (forgetFun C D).app (op ⦋0⦌) x = g := by
    have h := mixed_ι₁_constantCylinder z Y G₀ hyt
    rw [ht₁] at h
    exact moduleOfPlanarAtZero x g h
  refine ⟨x,hG,moduleComparisonHomotopy Y ht₀ ht₁,hY',hyt,fun v ↦ ?_⟩
  let e := CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ Y
  have hep : e ≫ A.p0 = SSet.const v := by
    rw [show e = _ from rfl, Category.assoc, hY', CartesianMonoidalCategory.lift_fst]
  have heq : e ≫ cutTotal C D = CartesianMonoidalCategory.lift (SSet.const (I.app (op ⦋0⦌) v)) (𝟙 _) ≫ H.h := by
    rw [show e = _ from rfl, Category.assoc, hY, show K = _ from rfl,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  have he : IsCocartesianEdge p (e ≫ cutTotal C D) := heq.symm ▸
    HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge (hHi _)
  exact cocartesian_over_const_isEquivalence A.p0 e (isCocartesianEdge_of_isPullback pb e he) v hep

end HABook

end LiftMixedModuleHomotopy

section AssembleEndomorphismMonad

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.BarrBeck (DeltaOp PoFiber SimplicialMonoidAction deltaObj deltaFace0 jPoFiber
  jPoFiber_po1_u0 inclPo0Fiber jPo0Fiber poFiber_one_cases po1_01 po1_00 po1_11)
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open HABook.EndomorphismMonad (action moduleIn readWhole readWhole_over readWhole_precomp readWhole_zero
  modulePlanar modulePlanar_over modulePlanar_enriched)
open HASpec.BarrBeck
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

private theorem mixedModuleVertex (A : SimplicialMonoidAction.{u}) (G : A.M _⦋0⦌) :
    ∃ h : A.p0.app (op ⦋0⦌) ((moduleIn A).app (op ⦋0⦌) G) = ComposableArrows.mk₀ (deltaObj 0),
      A.m0ZeroVertex ((moduleIn A).app (op ⦋0⦌) G) h = G := by
  let e := A.f0ZeroIso
  let x := e.inv.app (op ⦋0⦌) G
  let i := relativeNerveFiberInclusion A.F0 (deltaObj 0)
  have hm : Mono i := by
    constructor
    intro T f g e
    exact (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).hom_ext e
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h := ConcreteCategory.congr_hom
    (congr_app (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).w (op ⦋0⦌)) x
  change A.p0.app (op ⦋0⦌) (i.app (op ⦋0⦌) x) = ComposableArrows.mk₀ (deltaObj 0) at h
  refine ⟨h, ?_⟩
  have h' : A.m0ZeroFib ((moduleIn A).app (op ⦋0⦌) G) h = x := by
    apply (CategoryTheory.mono_iff_injective (i.app (op ⦋0⦌))).1
      ((NatTrans.mono_iff_mono_app _).1 hm _)
    exact A.relativeNerveFiberInclusion_m0ZeroFib _ _
  unfold SimplicialMonoidAction.m0ZeroVertex
  rw [h']
  exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) G

private theorem restrictMixedHomotopy {A : SimplicialMonoidAction.{u}}
    {F G : nerve DeltaOp.{u} ⟶ A.M0}
    (H : SSet.Homotopy F G) (hH : H.h ≫ A.p0 = CartesianMonoidalCategory.fst _ _)
    (G₀ : A.M0 _⦋0⦌)
    (h₀ : CartesianMonoidalCategory.lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ H.h = SSet.const G₀)
    (hI : ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H.h)) :
    let P := nerve (PoFiber (deltaObj.{u} 1))
    let j := nerveMap (jPoFiber (deltaObj.{u} 1))
    ∃ H' : P ⊗ (Δ[1] : SSet.{u}) ⟶ A.M0,
      SSet.ι₀ ≫ H' = j ≫ F ∧ SSet.ι₁ ≫ H' = j ≫ G ∧
      H' ≫ A.p0 = CartesianMonoidalCategory.fst _ _ ≫ j ∧
      nerveMap (inclPo0Fiber (deltaObj 1)) ▷ Δ[1] ≫ H' = SSet.const G₀ ∧
      ∀ v, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ H') := by
  dsimp only
  let j := nerveMap (jPoFiber (deltaObj.{u} 1))
  let d := nerveMap (inclPo0Fiber (deltaObj.{u} 1))
  let K := j ▷ (Δ[1] : SSet.{u}) ≫ H.h
  refine ⟨K, ?_, ?_, ?_, ?_, fun v ↦ ?_⟩
  · rw [show K = _ from rfl, ← Category.assoc, mixed_ι₀_whiskerRight, Category.assoc, H.h₀]
  · rw [show K = _ from rfl, ← Category.assoc, mixed_ι₁_whiskerRight, Category.assoc, H.h₁]
  · rw [show K = _ from rfl, Category.assoc, hH, CartesianMonoidalCategory.whiskerRight_fst]
  · have hd : d ≫ j = SSet.const (nerveVertex (deltaObj 0)) := by
      rw [show d ≫ j = _ from nerveMap_comp_nerveMap _ _]
      have h : jPo0Fiber (deltaObj.{u} 1) = (Functor.const _).obj (deltaObj 0) :=
        Discrete.functor_ext fun x ↦ by
          change deltaObj (x.down.val - x.down.val) = _
          rw [Nat.sub_self]
          rfl
      change nerveMap (jPo0Fiber (deltaObj.{u} 1)) = _
      rw [h]
      rfl
    have he : (d ≫ j) ▷ (Δ[1] : SSet.{u}) =
        CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.whiskerRight_fst, hd, Category.assoc,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.comp_const]
      · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [show K = _ from rfl, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, he,
      Category.assoc, h₀, SSet.comp_const]
  · rw [show K = _ from rfl, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    exact hI (j.app (op ⦋0⦌) v)

set_option maxHeartbeats 1500000 in
private theorem exists_moduleWithFinalAction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {G : D ⟶ C}
    {z : (arrowsInto ((pre G).app C) (functionSpaceVertexEquiv D C G)) _⦋0⦌}
    (hz : IsFinal _ z) :
    let A := action C D
    ∃ x : (LModFun C D : SSet.{u}) _⦋0⦌,
      (forgetFun C D).app (op ⦋0⦌) x = functionSpaceVertexEquiv D C G ∧
      ∃ (G₀ : A.M0 _⦋0⦌)
        (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
        (r : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌),
        A.strictStringDiagram G₀ hG₀ (deltaObj 1) r =
          nerveMap (jPoFiber (deltaObj 1)) ≫ modulePlanar x ∧ IsFinal _ r := by
  let A := action C D
  have : A.E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : A.M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  let g := functionSpaceVertexEquiv D C G
  let G₀ := (moduleIn A).app (op ⦋0⦌) g
  obtain ⟨hG₀,hG⟩ := mixedModuleVertex A g
  obtain ⟨y,hy⟩ := exists_final_degreeOne (G := G) hz G₀ hG₀ hG
  obtain ⟨s,hs,hs₁,hsF⟩ := exists_finalStringSection A G₀ hG₀ y hy
  let Q := A.q_G G₀ hG₀
  let z := s ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι
  have hd : z ≫ A.restAll = (𝟙 _) ≫ A.constStr0 G₀ hG₀ := by
    rw [← hs]
    dsimp only [z, SimplicialMonoidAction.q_G]
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (s ≫ ·) (pullback.condition (f := A.restEn) (g := A.constStr0 G₀ hG₀))
  have hz : z ≫ A.q_all = 𝟙 _ := by
    rw [← A.restAll_comp_q_0, ← Category.assoc, hd, Category.assoc,
      A.constStr0_comp_q_0, Category.comp_id]
  let L := readWhole A z
  have hL : L ≫ A.p0 = 𝟙 _ := (readWhole_over A z).trans hz
  let s₀ : (Δ[0] : SSet.{u}) ⟶ nerve DeltaOp.{u} := SSet.const (nerveVertex (deltaObj 0))
  have hs₀ : (s₀ ≫ z) ≫ A.q_all = SSet.const (nerveVertex (deltaObj 0)) := by
    rw [Category.assoc, hz, Category.comp_id]
  have hsd : (s₀ ≫ z) ≫ A.restAll = ((s₀ ≫ z) ≫ A.q_all) ≫ A.constStr0 G₀ hG₀ := by
    rw [Category.assoc s₀ z, hd, hs₀, Category.id_comp]
  have hL₀ : s₀ ≫ L = SSet.const G₀ :=
    (readWhole_precomp A s₀ z).symm.trans (readWhole_zero A (s₀ ≫ z) hs₀ G₀ hG₀ hsd)
  have hfib (n : DeltaOp.{u}) : IsFiberFinal Q (s.app (op ⦋0⦌) (nerveVertex n)) := by
    have h : Q.app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveVertex n)) = nerveVertex n :=
      ConcreteCategory.congr_hom (congr_app hs _) _
    exact (isFiberFinal_iff Q h).2 (hsF n _ (strictFiberVertex_fst Q _ h)).1
  have hcQ {a b : DeltaOp.{u}} (f : a ⟶ b) (c : ℕ)
      (hf : ∀ i, (f.down i).val = c + i.val)
      (hb : b = deltaObj 0 ∨ b = deltaObj 1) :
      IsCocartesianEdge A.q_all (nerveEdge f ≫ z) :=
    finalSection_coCartesian_image A G₀ hG₀ s hs hfib f c hf hb
      (fun x hx w hw z hz ↦ (hsF a x hx).2 w hw z hz)
  have hcL {a b : DeltaOp.{u}} (f : a ⟶ b) (c : ℕ)
      (hf : ∀ i, (f.down i).val = c + i.val)
      (hb : b = deltaObj 0 ∨ b = deltaObj 1) :
      IsCocartesianEdge A.pE (nerveEdge f ≫ L ≫ A.L_E) ∧
        (f.down (Fin.last b.len.down) = Fin.last a.len.down → IsCocartesianEdge A.p0 (nerveEdge f ≫ L)) := by
    have ha : Q.app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveVertex a)) = nerveVertex a :=
      ConcreteCategory.congr_hom (congr_app hs _) _
    exact readWhole_comp_inert A G₀ hG₀ s hs f (strictFiberVertex Q _ ha)
      (strictFiberVertex_fst Q _ ha) (hcQ f c hf hb)
  obtain ⟨x,hx,H,hH,hH₀,hHi⟩ := mixedModuleHomotopy L hL G hL₀ (fun {a b} f j hf ↦ by
    obtain h | h := planarProjection_shape f j hf
    · have hc := hcL f.hom _ h.2.2 (.inl h.2.1)
      refine readPlanarModule_projection L hL f ⟨fun _ ↦ hc.2 ?_, fun hg ↦ ?_⟩
      · refine Fin.ext ((h.2.2 _).trans ?_)
        change a.simplex.len.down + b.simplex.len.down = a.simplex.len.down
        have hn := congrArg (fun n : DeltaOp.{u} ↦ n.len.down) h.2.1
        exact (congrArg (a.simplex.len.down + ·) hn).trans (Nat.add_zero _)
      · exact False.elim (Bool.noConfusion (h.1.symm.trans hg))
    · exact readPlanarModule_projection L hL f ⟨fun hg ↦ False.elim
        (Bool.noConfusion (h.1.symm.trans hg)), fun _ ↦ (hcL f.hom _ h.2.2 (.inr h.2.1)).1⟩)
  let P := nerve (PoFiber (deltaObj.{u} 1))
  let j := nerveMap (jPoFiber (deltaObj.{u} 1))
  let d := nerveMap (inclPo0Fiber (deltaObj.{u} 1))
  have hj : (j ≫ L) ≫ A.p0 = j := by rw [Category.assoc, hL, Category.comp_id]
  have hj' : A.IsEnrichedFiberDiagram (deltaObj 1) (j ≫ L) := by
    apply (A.isEnrichedFiberDiagram_one_iff _ hj).2
    rw [← Category.assoc, nerveEdge_comp_nerveMap, jPoFiber_po1_u0]
    apply (hcL deltaFace0 1 (fun i ↦ by fin_cases i; rfl) (Or.inl rfl)).2
    rfl
  have hdj : d ≫ j = SSet.const (nerveVertex (deltaObj 0)) := by
    rw [show d ≫ j = _ from nerveMap_comp_nerveMap _ _]
    have h : jPo0Fiber (deltaObj.{u} 1) = (Functor.const _).obj (deltaObj 0) :=
      Discrete.functor_ext fun v ↦ by
        change deltaObj (v.down.val - v.down.val) = _
        rw [Nat.sub_self]
        rfl
    change nerveMap (jPo0Fiber (deltaObj.{u} 1)) = _
    rw [h]
    rfl
  have hd₀ : d ≫ (j ≫ L) = SSet.const G₀ := by
    let f := stdSimplex.isTerminalObj₀.from (nerve (HigherAlgebra.BarrBeck.Po0Fiber (deltaObj.{u} 1)))
    have h := congrArg (f ≫ ·) hL₀
    rw [← Category.assoc, SSet.comp_const, SSet.comp_const] at h
    rw [← Category.assoc, hdj]
    exact h
  have hx₀ : (SSet.const (nerveVertex (deltaObj 0)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ modulePlanar x =
      SSet.const G₀ := by
    have h := mixed_ι₁_constantCylinder _ H.h G₀ hH₀
    rwa [H.h₁] at h
  have hx₀' : d ≫ (j ≫ modulePlanar x) = SSet.const G₀ := by
    let f := stdSimplex.isTerminalObj₀.from (nerve (HigherAlgebra.BarrBeck.Po0Fiber (deltaObj.{u} 1)))
    have h := congrArg (f ≫ ·) hx₀
    rw [← Category.assoc, SSet.comp_const, SSet.comp_const] at h
    rw [← Category.assoc, hdj]
    exact h
  have hxj : (j ≫ modulePlanar x) ≫ A.p0 = j := by
    rw [Category.assoc, modulePlanar_over, Category.comp_id]
  obtain ⟨l,hl⟩ := (strictStringDiagram_iff A G₀ hG₀ (deltaObj 1) _).2 ⟨hj,hj',hd₀⟩
  obtain ⟨r,hr⟩ := (strictStringDiagram_iff A G₀ hG₀ (deltaObj 1) _).2
    ⟨hxj,modulePlanar_enriched x (deltaObj 1),hx₀'⟩
  have hy₀ : (pullback.fst Q (SSet.const (nerveVertex (deltaObj 1))) ≫
      pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι).app (op ⦋0⦌) y =
      z.app (op ⦋0⦌) (nerveVertex (deltaObj 1)) := by
    change (A.StrM_en.ι.app (op ⦋0⦌)) ((pullback.fst A.restEn (A.constStr0 G₀ hG₀)).app (op ⦋0⦌)
        ((pullback.fst Q (SSet.const (nerveVertex (deltaObj 1)))).app (op ⦋0⦌) y)) =
      (A.StrM_en.ι.app (op ⦋0⦌)) ((pullback.fst A.restEn (A.constStr0 G₀ hG₀)).app (op ⦋0⦌)
        (s.app (op ⦋0⦌) (nerveVertex (deltaObj 1))))
    rw [hs₁]
  obtain ⟨K,hK₀,hK₁,hKp,hKd,hKi⟩ := readWhole_degreeOne_cylinder A G₀ hG₀ z hz
    (hd.trans ((congrArg (· ≫ A.constStr0 G₀ hG₀) hz).symm)) y hy₀ (fun v ↦ by
      apply hcQ (intervalInclusion v) v.lo.val (fun _ ↦ rfl)
      rcases poFiber_one_cases v with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl)
  have hlf : IsFinal _ l := final_of_equivalentString G₀ hG₀ _ hy K hK₀ (hK₁.trans hl.symm) hKp hKd hKi
  obtain ⟨J,hJ₀,hJ₁,hJp,hJd,hJi⟩ := restrictMixedHomotopy H hH G₀ hH₀ hHi
  have hrf : IsFinal _ r := final_of_equivalentString G₀ hG₀ _ hlf J
    (hJ₀.trans hl.symm) (hJ₁.trans hr.symm) hJp hJd hJi
  exact ⟨x, hx, G₀, hG₀, r, hr, hrf⟩

end HABook

end AssembleEndomorphismMonad

section MonadVertexOfModule

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet

open HigherAlgebra.Operad
open HASpec.BarrBeck
open HABook.EndomorphismMonad (overMap_eq actionFibration endFibration actionFunctor endFunctor
  emptyAction action associative associative_iso operators operatorIso isOperadMap_iso
  moduleSection moduleSection_inert actionIso actionIso_projection)
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint (isCocartesianEdge_relativeNerveMap)
open scoped Simplicial

namespace HABook

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000 in
private theorem restrictFun_monoidal {C D : SSet.{u}} [C.Quasicategory]
    (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    (restrictFun C D).app (op ⦋0⦌) x ∈ (AlgEnd C).obj (op ⦋0⦌) := by
  have : (action C D).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : (action C D).M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  have : (emptyAction C).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  let B := (LModFun C D : SSet.{u})
  let p := ActFunProj C D
  let F := mkActionFunctor C ((ihom D).obj C) (@actOnFun C D)
    (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)
  let fam := (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk p) B (LModFun C D).ι).val
  have hf : fam ≫ p = CartesianMonoidalCategory.fst LM B := by
    exact ((overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk p) B
      (LModFun C D).ι).property).trans (Category.comp_id _)
  let sq := isPullback_relativeNerveReindex assocToLM F
  let u := sq.lift (assocIncl ▷ B ≫ fam) (CartesianMonoidalCategory.fst Assoc B)
    (by rw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst]; rfl)
  let E := overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u})) (Over.mk (EndProj C)) B
  obtain ⟨hX,hp,hq,hpO⟩ := actionFibration C D
  obtain ⟨hE,hpe,hqe,hpeO⟩ := endFibration C
  have hIncl (e : (Δ[1] : SSet.{u}) ⟶ Assoc.{u}) (he : IsInertEdge assocMap e) :
      IsCocartesianEdge p (e ≫ assocIncl ≫ overMap x.1) := by
    obtain ⟨a,b,f,rfl⟩ := HigherAlgebra.BarrBeck.CutReplacement.repr e
    obtain ⟨M,N,g,hg,hgi⟩ := he.1
    let K := operators.map (assocToLM.map f)
    let π := HigherAlgebra.BarrBeck.lmForget
    have hE : nerveEdge (π.map K) = nerveEdge g := by
      rw [← HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap,
        ← HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap,
        ← HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
      exact hg
    have hI : HigherAlgebra.FinitePointed.IsInert (π.map K) := by
      have hh := congrArg SSet.yonedaEquiv hE
      rw [show SSet.yonedaEquiv (nerveEdge (π.map K)) = ComposableArrows.mk₁ (π.map K)
        from Equiv.apply_symm_apply _ _, show SSet.yonedaEquiv (nerveEdge g) = ComposableArrows.mk₁ g
        from Equiv.apply_symm_apply _ _] at hh
      have aux {A B M N : HigherAlgebra.FinitePointed.{u}}
          (f : A ⟶ B) (g : M ⟶ N) (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g)
          (hi : HigherAlgebra.FinitePointed.IsInert g) : HigherAlgebra.FinitePointed.IsInert f := by
        have h₀ : A = M := congrArg (fun x ↦ x.obj 0) h
        have h₁ : B = N := congrArg (fun x ↦ x.obj 1) h
        subst M N
        rwa [HigherAlgebra.BarrBeck.CutReplacement.edge_eq _ _ h]
      exact aux _ _ hh hgi
    have hCart := moduleSection_inert x K hI
    have hEq : nerveEdge K ≫ operatorIso.inv = nerveEdge f ≫ assocIncl := by
      calc
        _ = (nerveEdge (assocToLM.map f) ≫ nerveMap operators) ≫ operatorIso.inv :=
          congrArg (· ≫ operatorIso.inv) (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap
            operators (assocToLM.map f)).symm
        _ = (nerveEdge f ≫ assocIncl) ≫ (operatorIso.hom ≫ operatorIso.inv) := by
          rw [← HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap assocToLM f, Category.assoc]
          rfl
        _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]
    have hPull : IsPullback (actionIso C D).hom p (relativeNerveProjection (action C D).functor)
        operatorIso.{u}.hom := IsPullback.of_horiz_isIso ⟨actionIso_projection⟩
    apply isCocartesianEdge_of_isPullback hPull
    rwa [moduleSection, ← Category.assoc (nerveEdge K), hEq] at hCart
  have hOpA : HasInertLifts assocMap.{u} := by
    have := associative_iso.{u}
    rw [show assocMap.{u} = nerveMap associative ≫ HigherAlgebra.BarrBeck.assocMap from rfl]
    exact (MonoidalEnvelope.isInfinityOperad_of_iso (asIso (nerveMap associative)).symm
      ((Iso.inv_comp_eq (asIso (nerveMap associative))).2 rfl) HigherAlgebra.BarrBeck.isInfinityOperad_assocMap).1
  have key (η : assocToLM ⋙ F ⟶ FEnd C)
      (w : (u ≫ relativeNerveMap η) ≫ EndProj C = CartesianMonoidalCategory.fst Assoc B ≫ 𝟙 Assoc) :
      (E.symm ⟨u ≫ relativeNerveMap η, w⟩).app (op ⦋0⦌) x ∈
        (AlgEnd C).obj (op ⦋0⦌) := by
    let g := E.symm ⟨u ≫ relativeNerveMap η, w⟩
    let J := CartesianMonoidalCategory.lift (𝟙 Assoc.{u}) (SSet.const x)
    let u' := J ≫ u
    have hu : u' ≫ relativeNerveReindex assocToLM F = assocIncl ≫ overMap x.1 := by
      have h := HABook.EndomorphismMonad.sectionAtVertex (Over.mk (𝟙 LM.{u})) (Over.mk p)
        (LModFun C D).ι x
      change _ = CartesianMonoidalCategory.lift (𝟙 LM.{u}) (SSet.const x) ≫ fam at h
      rw [show u' = _ from rfl, Category.assoc, IsPullback.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
      have hv : assocIncl ≫ CartesianMonoidalCategory.lift (𝟙 LM.{u}) (SSet.const x) = CartesianMonoidalCategory.lift assocIncl (SSet.const x) := by
        rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [← hv, Category.assoc, ← h, ← overMap_eq]
      rfl
    have hgu : overMap (g.app (op ⦋0⦌) x) = u' ≫ relativeNerveMap η := by
      rw [overMap_eq, HABook.EndomorphismMonad.sectionAtVertex,
        show g = _ from rfl, Equiv.apply_symm_apply, ← Category.assoc]
      rfl
    let a := g.app (op ⦋0⦌) x
    change a ∈ (AlgEnd C).obj (op ⦋0⦌)
    have ha : IsOperadMap (𝟙 Assoc.{u} ≫ assocMap) (EndProj C ≫ assocMap) (overMap a) := by
      rw [Category.id_comp]
      refine ⟨?_, fun e he ↦ ?_⟩
      · rw [← Category.assoc, overMap_over, Category.id_comp]
      · have hCart := hIncl e he
        have hcu : IsCocartesianEdge (relativeNerveProjection (assocToLM ⋙ F)) (e ≫ u') := by
          apply isCocartesianEdge_of_isPullback sq
          rwa [Category.assoc, hu]
        have hFq (a : AssocObj.{u}) : ((assocToLM ⋙ F).obj a).Quasicategory := by
          change ((FFun C D).obj (assocToLM.obj a)).Quasicategory
          rw [actionFunctor]
          exact (action C D).quasicategory_fiberObj _
        have hEq (a : AssocObj.{u}) : ((FEnd C).obj a).Quasicategory := by
          rw [endFunctor]
          exact (emptyAction C).quasicategory_assocFiberObj _
        have hcc := isCocartesianEdge_relativeNerveMap hFq hEq η (e ≫ u') hcu
        exact (hOpA.isInertEdge_comp_iff hpe).2
          ⟨(by rw [Category.assoc, overMap_over, Category.comp_id]; exact he),
            (by rw [show a = _ from rfl, hgu, ← Category.assoc]; exact hcc)⟩
    exact (mem_fullSubcategory_obj_zero
      (fun z : (FunOver (𝟙 Assoc.{u}) (EndProj C)).HomotopyCategory ↦
        isOperadMap (𝟙 Assoc.{u} ≫ assocMap) (EndProj C ≫ assocMap)
          (overMap (HomotopyCategory.objEquiv z))) a).2 ha
  unfold restrictFun restrictToEnd
  exact key _ _

end HABook

end MonadVertexOfModule

section ClassifyingFromFinal

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (fixedTargetArrowFiber)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.BarrBeck (DeltaOp deltaObj deltaFace1 jPoFiber fixedTargetArrowEdge
  fixedTargetArrowEdge_target)
open HABook.EndomorphismMonad (action modulePlanar degreeOne_coordinates planarAction_base
  action_pair_eq action_edge_eq degreeOne_final_iff_classifying)
open HASpec.BarrBeck
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HABook

private theorem classifying_of_final_match {C D : SSet.{u}} [C.Quasicategory]
    (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    {T : ((ihom C).obj C) _⦋0⦌} {G' K : ((ihom D).obj C) _⦋0⦌}
    (z : (fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u}) ⟶ _)) _⦋0⦌)
    (hp : (T, G') = actionPair x)
    (he : fixedTargetArrowEdge K z = SSet.yonedaEquiv.symm (actionEdge x).edge)
    {P : Prop} (hh : ∀ a : Edge (actOnFun T G') K,
      fixedTargetArrowEdge K z = SSet.yonedaEquiv.symm a.edge →
        (P ↔ isClassifyingEndomorphism T G' K a)) (hP : P) :
    isClassifyingEndomorphism (actionPair x).1 (actionPair x).2
      ((forgetFun C D).app (op ⦋0⦌) x) (actionEdge x) := by
  have ht : T = (actionPair x).1 := congrArg Prod.fst hp
  have hg : G' = (actionPair x).2 := congrArg Prod.snd hp
  have hk : K = (forgetFun C D).app (op ⦋0⦌) x := by
    have h := fixedTargetArrowEdge_target K z
    rw [he] at h
    have h' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (actionEdge x).edge =
        SSet.yonedaEquiv.symm ((forgetFun C D).app (op ⦋0⦌) x) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, (actionEdge x).tgt_eq]
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
    calc
      SSet.yonedaEquiv.symm K = SSet.const K := SSet.yonedaEquiv_symm_zero _
      _ = stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (actionEdge x).edge := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, h]
      _ = _ := h'
  subst T G' K
  exact (hh (actionEdge x) he).1 hP

set_option maxHeartbeats 500000 in
set_option maxHeartbeats 900000 in
private theorem isEndomorphismMonad_of_degreeOneFinal {C D : SSet.{u}} [C.Quasicategory]
    {G : D ⟶ C} (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (hG : (forgetFun C D).app (op ⦋0⦌) x = functionSpaceVertexEquiv D C G)
    (G₀ : (action C D).M0 _⦋0⦌)
    (hG₀ : (action C D).p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (y : (strictFiber ((action C D).q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (hy : (action C D).strictStringDiagram G₀ hG₀ (deltaObj 1) y =
      nerveMap (jPoFiber (deltaObj 1)) ≫ modulePlanar x) (hf : IsFinal _ y) :
    IsEndomorphismMonad G x := by
  have : (action C D).E.Quasicategory :=
    inferInstanceAs ((ihom C).obj C).Quasicategory
  have : (action C D).M.Quasicategory :=
    inferInstanceAs ((ihom D).obj C).Quasicategory
  have h := degreeOne_coordinates (action C D) G₀ hG₀ y (modulePlanar x) hy
  have ha : (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).base.obj 1 = deltaObj 0 :=
    congrArg (fun s : ComposableArrows DeltaOp 1 ↦ s.obj 1) (planarAction_base x)
  refine ⟨hG, classifying_of_final_match x _ (action_pair_eq x _ h.1)
    ((h.2 ha).trans (action_edge_eq x ha)) (degreeOne_final_iff_classifying G₀ hG₀ y) hf⟩

end HABook

end ClassifyingFromFinal

section PublicEndomorphismMonad

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

namespace HABook

/-- Higher Algebra 4.7.3.3. An adjunction supplies an endomorphism monad of its
right adjoint, and the specified unit composite recognizes any such monad. -/
public theorem existsEndomorphismMonad : HASpec.existsEndomorphismMonad.{u} := by
  intro C D _ _ G F η hη
  refine ⟨?_, fun T Gbar hG ↦ moduleRecognition η hη Gbar hG⟩
  obtain ⟨ε, hε⟩ := exists_universal_counitAction η hη
  have hf := (isUniversalArrowTo_iff_isFinal _ (counitAction ε)).1 hε
  obtain ⟨x, hG, G₀, hG₀, r, hr, hrf⟩ := exists_moduleWithFinalAction (G := G) hf
  have hx := isEndomorphismMonad_of_degreeOneFinal x hG G₀ hG₀ r hr hrf
  let T : (AlgEnd C : SSet.{u}) _⦋0⦌ := ⟨_,restrictFun_monoidal x⟩
  let y : (LModFunOfMonad C D T) _⦋0⦌ := strictFiberVertex (restrictFun C D) x rfl
  have hy : moduleVertex y = x := HigherToposTheory.strictFiberVertex_fst (restrictFun C D) x rfl
  refine ⟨T, y, ?_⟩
  change IsEndomorphismMonad G (moduleVertex y)
  rwa [hy]

end HABook

end PublicEndomorphismMonad
