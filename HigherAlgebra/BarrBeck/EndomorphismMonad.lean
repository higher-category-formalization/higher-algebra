module
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Quasicategory.CategoricalFibrationNerve
import HigherAlgebra.Quasicategory.EquivalenceEdges
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter2.CartesianIntervalNerves
import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import HigherAlgebra.BarrBeck.PlanarStrings
import all HigherAlgebra.BarrBeck.SimplicialMonoidAction
import all HigherAlgebra.FinitePointed.UnaryFiber
public import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.FinitePointed.Active
import HigherToposTheory.Chapter2.NerveCartesianFibrations

public import HigherAlgebra.BarrBeck.EndomorphismOperadFibers
public import HigherAlgebra.Limits.PosetDiagrams
public import HigherAlgebra.Quasicategory.RelativeLimitPrism
public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherToposTheory.Chapter5.WellOrderedDiagrams
public import LeanFormalizations.Quasicategories.PosetNerveSubsets
import all HigherAlgebra.BarrBeck.EndomorphismOperadFibers
import HigherAlgebra.Limits.NerveSquares
import HigherAlgebra.Limits.PosetConePoints
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Operad.BaseChange
import all HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.RightExactInvariance
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.PosetConeCofinality
import LeanFormalizations.Quasicategories.CategoricalProducts
import all LeanFormalizations.Quasicategories.FinalObjects
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Universal actions in the endomorphism operad

The degree-one fiber allows an equivalence into the fixed object in addition
to the action arrow. Fixing the equivalence gives a categorical equivalence
from the category of arrows into the object. This gives the criterion
`isFinal_strictFiber_q_G_one_iff` in terms of a universal arrow.

For longer strings, the two maximal proper subintervals of an interval
and their intersection form a left-anodyne subdiagram. The resulting
square is a relative limit by the decomposition into the first algebra
coordinate and the remaining slots. Induction over upper sets then
extends boundary families while preserving the prescribed degenerate
intervals. Finality of all adjacent restrictions thus implies
finality of the string and gives a sufficient criterion for sections.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.ZeroToposDisjointCoproducts (isFinal_iff_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories (IsFinal leftJoinExtensionsProjection)
open HigherToposTheory.WeakExponentialLimit (nerveMap_comp_nerveMap)
open scoped Simplicial

universe u

public section

namespace HigherAlgebra.BarrBeck.SimplicialMonoidAction

noncomputable section

variable (A : SimplicialMonoidAction.{u}) (G : A.M _⦋0⦌)
  (v : (fixedTargetArrowEq G : SSet.{u}) _⦋0⦌)

private theorem insertEquiv_actMap :
    lift (𝟙 A.E) (SSet.const v) ≫ A.actMapWithEquiv G =
      A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1) := by
  rw [actAt, actMapWithEquiv, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
    SSet.const_comp]
  rfl

private theorem sharedComparison_source :
    ((simplicialOvercategoryIsoShared (SSet.const G)).inv ≫
      overcategoryToFixedTargetArrowFiber (SSet.const G)) ≫ fixedTargetSource (SSet.const G) =
        leftJoinExtensionsProjection (SSet.const G : (Δ[0] : SSet.{u}) ⟶ A.M) := by
  rw [Category.assoc, fixedTargetSource, overcategoryToFixedTargetArrowFiber_source,
    ← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]

/-- Insert the fixed equivalence and present an arrow over the action
functor as an arrow in the fixed-target arrow fiber. -/
def universalActionComparison :
    arrowsInto (A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)) G ⟶
      pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G)) :=
  pullback.lift
    (pullback.snd _ _ ≫ lift (𝟙 A.E) (SSet.const v))
    (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const G)).inv ≫
      overcategoryToFixedTargetArrowFiber (SSet.const G))
    (by rw [Category.assoc, insertEquiv_actMap, Category.assoc, sharedComparison_source,
      pullback.condition])

variable [A.E.Quasicategory] [A.M.Quasicategory]

theorem categoricalEquivalences_universalActionComparison :
    SSet.categoricalEquivalences (A.universalActionComparison G v) := by
  have := quasicategory_fixedTargetArrowEq G
  have := SSet.quasicategory_of_innerFibration (snd A.E (fixedTargetArrowEq G : SSet.{u}))
  have hj : SSet.categoricalEquivalences
      (lift (𝟙 A.E) (SSet.const v : A.E ⟶ (fixedTargetArrowEq G : SSet.{u}))) := by
    have h := SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso (pointFactorIso A.E).inv)
      ((categoricalEquivalences_const_fixedTargetArrowEq G v).whiskerLeft A.E)
    change SSet.categoricalEquivalences (lift (𝟙 A.E) (stdSimplex.isTerminalObj₀.from A.E) ≫
      (A.E ◁ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (fixedTargetArrowEq G : SSet.{u})))) at h
    rwa [CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const] at h
  refine categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback _ _).flip (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_of_isRightFibration
      ((isRightFibration_iff_rightFibrations _).2
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)))
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_fixedTargetSource G))
    ?_ ?_ hj (SSet.categoricalEquivalences.id_mem _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso (simplicialOvercategoryIsoShared _).inv)
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)) ?_ ?_
  · rw [Category.comp_id, insertEquiv_actMap]
  · rw [Category.comp_id, sharedComparison_source]
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

private theorem quasicategory_actionPullback :
    (pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))).Quasicategory := by
  have := quasicategory_fixedTargetArrowEq G
  have := SSet.quasicategory_of_innerFibration (snd A.E (fixedTargetArrowEq G : SSet.{u}))
  have h := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fixedTargetSource G)
  have hp := LeanFormalizations.Quasicategories.rightFibrations.pullback_fst (A.actMapWithEquiv G) _ h
  have := (SSet.innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hp)
  exact SSet.quasicategory_of_innerFibration (pullback.fst (A.actMapWithEquiv G)
    (fixedTargetSource (SSet.const G)))

/-- In the pullback presentation of the degree-one fiber, a pair with fixed
equivalence is final precisely when its action arrow is universal. -/
theorem isFinal_universalActionComparison_iff {T : A.E _⦋0⦌}
    (s : A.M.Edge ((A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)).app
      (op ⦋0⦌) T) G) :
    IsFinal _ ((A.universalActionComparison G v).app (op ⦋0⦌) (arrowsIntoVertex _ s)) ↔
      IsUniversalArrowTo (A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)) s := by
  have := quasicategory_arrowsInto
    (A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)) G
  have := A.quasicategory_actionPullback G
  rw [isUniversalArrowTo_iff_isFinal]
  exact (isFinal_iff_of_categoricalEquivalences
    (A.categoricalEquivalences_universalActionComparison G v) _).symm

private theorem comparisonEdge {M : SSet.{u}} {x y : M _⦋0⦌} (s : M.Edge x y) :
    fixedTargetArrowEdge y ((overcategoryToFixedTargetArrowFiber (SSet.const y)).app (op ⦋0⦌)
      (overcategoryVertex s)) = SSet.yonedaEquiv.symm s.edge := by
  have h := RelativeHomotopyBoundary.fixedTarget_arrow s
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  refine Eq.trans ?_ h
  let a := ((overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
    pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint M 1)
      (SSet.const y)).app (op ⦋0⦌) (overcategoryVertex s))
  change (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M).symm a = arrowVertexEquiv M a
  obtain ⟨f, hf⟩ := (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) M).surjective a
  rw [← hf, Equiv.symm_apply_apply]
  exact ((arrowVertexEquiv M).apply_symm_apply f).symm

/-- Recover the action arrow and the equivalence from the two projections
of a degree-one vertex. -/
theorem isFinal_actionPullback_iff {T : A.E _⦋0⦌}
    (s : A.M.Edge ((A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)).app
      (op ⦋0⦌) T) G)
    (z : (pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))) _⦋0⦌)
    (hf : (pullback.fst (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))).app
      (op ⦋0⦌) z = (T, v))
    (hs : fixedTargetArrowEdge G ((pullback.snd (A.actMapWithEquiv G)
      (fixedTargetSource (SSet.const G))).app (op ⦋0⦌) z) = SSet.yonedaEquiv.symm s.edge) :
    IsFinal _ z ↔
      IsUniversalArrowTo (A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) v.1)) s := by
  suffices hz : z = (A.universalActionComparison G v).app (op ⦋0⦌) (arrowsIntoVertex _ s) by
    rw [hz, isFinal_universalActionComparison_iff]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, universalActionComparison, pullback.lift_fst,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hf]
    change _ = SSet.yonedaEquiv.symm ((lift (𝟙 A.E) (SSet.const v)).app (op ⦋0⦌)
      ((arrowsIntoProjection _ _).app (op ⦋0⦌) (arrowsIntoVertex _ s)))
    rw [arrowsIntoVertex_projection]
    apply congrArg SSet.yonedaEquiv.symm
    change (T, v) = (T, (SSet.const v : A.E ⟶ _).app (op ⦋0⦌) T)
    simp
  · rw [Category.assoc, universalActionComparison, pullback.lift_snd,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, arrowsIntoVertex_fst]
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm
        ((SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) A.M).symm.injective
          (hs.trans (comparisonEdge s).symm))
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Identify the degree-one fiber with the category of an endomorphism,
an equivalence into the fixed target, and an action arrow. -/
def degreeOneIso (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)) :
    let G := A.m0ZeroVertex G₀ hG₀
    strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1)) ≅
      pullback (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G)) :=
  (A.strictFiberQGIso G₀ hG₀ (deltaObj 1)).trans (A.enrichedStringFiberOneIso G₀ hG₀)

/-- A degree-one string is final if and only if the action arrow is universal. -/
theorem isFinal_strictFiber_q_G_one_iff (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (w : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌) :
    let G := A.m0ZeroVertex G₀ hG₀
    let z := (A.degreeOneIso G₀ hG₀).hom.app (op ⦋0⦌) w
    let pair := (pullback.fst (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))).app
      (op ⦋0⦌) z
    let g := A.actAt ((fixedTargetSource (SSet.const G)).app (op ⦋0⦌) pair.2.1)
    ∀ s : A.M.Edge (g.app (op ⦋0⦌) pair.1) G,
      fixedTargetArrowEdge G ((pullback.snd (A.actMapWithEquiv G)
        (fixedTargetSource (SSet.const G))).app (op ⦋0⦌) z) = SSet.yonedaEquiv.symm s.edge →
      (IsFinal _ w ↔ IsUniversalArrowTo g s) := by
  intro G z pair g s hs
  have := A.quasicategory_actionPullback G
  have := HigherToposTheory.quasicategory_of_iso (A.degreeOneIso G₀ hG₀)
  refine (isFinal_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (A.degreeOneIso G₀ hG₀).hom) w).trans ?_
  exact A.isFinal_actionPullback_iff G pair.2 s z rfl hs

/-! ### The first algebra coordinate of a longer string -/

open HigherToposTheory.RelativeNerve
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Operad

/-- Append a transport to an edge in the relative nerve. If the transport
takes its target value to an equivalence, the long edge is coCartesian. -/
private theorem exists_transportTriangle {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    (hF : ∀ i, (F.obj i).Quasicategory) (x : RelativeNerve.Simplex F 1)
    {z : I} (β : x.base.obj 1 ⟶ z)
    (hβ : Nonempty (Edge.mk' (SSet.yonedaEquiv (x.value 1 ≫ F.map β))).InvStruct) :
    ∃ d g : (Δ[1] : SSet.{u}) ⟶ relativeNerve F,
      IsCompositeTriangle (SSet.yonedaEquiv.symm x) d g ∧
      d ≫ relativeNerveProjection F = nerveEdge β ∧
      g ≫ relativeNerveProjection F = nerveEdge (x.base.map' 0 1 ≫ β) ∧
      IsCocartesianEdge (relativeNerveProjection F) d ∧
      IsCocartesianEdge (relativeNerveProjection F) g := by
  let s := ComposableArrows.mk₂ (x.base.map' 0 1) β
  let w := x.value 1 ≫ F.map β
  let b := stdSimplex.σ (1 : Fin 2) ≫ w
  have hx : x.base = (nerve I).map (previousFace 1).op s := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hb : stdSimplex.map (previousFace 1) ≫ b =
      x.value (Fin.last 1) ≫ F.map
        (eqToHom (congrArg (fun t : ComposableArrows I 1 ↦ t.obj (Fin.last 1)) hx) ≫
          s.map (homOfLE (Fin.le_last ((Fin.last 1).castSucc)))) := by
    erw [eqToHom_refl, Category.id_comp]
    change stdSimplex.map (previousFace 1) ≫ stdSimplex.σ (1 : Fin 2) ≫ w = w
    rw [previousFace_eq_δ, ← Category.assoc]
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ w = w
    erw [stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2))]
  let t := x.append s hx b hb
  let σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve F := SSet.yonedaEquiv.symm t
  have hσ : SSet.yonedaEquiv σ = t := SSet.yonedaEquiv.apply_symm_apply _
  have hbase : σ ≫ relativeNerveProjection F = nerveTriangle (x.base.map' 0 1) β := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hσ, nerveTriangle]
    exact (RelativeNerve.Simplex.append_base s x hx b hb).trans
      ((SSet.yonedaEquiv (X := nerve I) (n := ⦋2⦌)).apply_symm_apply s).symm
  have hv (i : Fin 3)
      (hi : Nonempty (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ b))).InvStruct) :
      Nonempty (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ t.value (Fin.last 2)))).InvStruct := by
    have hobj : t.base.obj (Fin.last 2) = z :=
      congrArg (fun m : ComposableArrows I 2 ↦ m.obj (Fin.last 2))
        (RelativeNerve.Simplex.append_base s x hx b hb)
    have aux {c : I} (e : c = z) (a : (Δ[2] : SSet.{u}) ⟶ F.obj c) (h : HEq a b) :
        Nonempty (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ a))).InvStruct := by
      subst c
      rwa [eq_of_heq h]
    exact aux hobj _ (RelativeNerve.Simplex.append_lastValue s x hx b hb)
  refine ⟨stdSimplex.δ 0 ≫ σ, stdSimplex.δ 1 ≫ σ, ⟨σ, ?_, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, hσ]
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    have h := RelativeNerve.Simplex.append_previousFace s x hx b hb
    rw [previousFace_eq_δ] at h
    exact h
  · rw [Category.assoc, hbase, (δ_comp_nerveTriangle _ _).2.1]
  · rw [Category.assoc, hbase, (δ_comp_nerveTriangle _ _).2.2]
  · apply isCocartesianEdge_of_isEquivalenceInTarget hF
    rw [IsEquivalenceInTarget, edgeTargetValue, stdSimplex.yonedaEquiv_δ_comp, hσ]
    apply hv 0
    dsimp only [b]
    erw [stdSimplex.δ_comp_σ_of_le_assoc (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl]
    let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ w)
    refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
    rw [Edge.mk'_edge, stdSimplex.yonedaEquiv_σ_comp]
    rfl
  · apply isCocartesianEdge_of_isEquivalenceInTarget hF
    rw [IsEquivalenceInTarget, edgeTargetValue, stdSimplex.yonedaEquiv_δ_comp, hσ]
    apply hv 1
    dsimp only [b]
    erw [stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2))]
    exact hβ

/-- CoCartesian transport along a partition of the module and algebra slots
exhibits the source as a relative product over the operator category. -/
private theorem lm_relativeProduct {J : Type u} [Nonempty J] {X : LMObj.{u}} {Y : J → LMObj.{u}}
    (φ : ∀ j, X ⟶ Y j)
    (hφ : FinitePointed.IsInertPartition (K := fun j ↦ (Y j).base)
      (fun j ↦ lmForget.map (φ j)))
    (x : (relativeNerve A.functor) _⦋0⦌)
    (d : J → ((Δ[1] : SSet.{u}) ⟶ relativeNerve A.functor))
    (hs : ∀ j, stdSimplex.δ 1 ≫ d j = SSet.const x)
    (hp : ∀ j, d j ≫ relativeNerveProjection A.functor = nerveEdge (φ j))
    (hd : ∀ j, IsCocartesianEdge (relativeNerveProjection A.functor) (d j)) :
    IsRelativeProduct (relativeNerveProjection A.functor) x d := by
  obtain ⟨_, hf, ho, _⟩ := A.isOperadCocartesianFibration_lm
  have hr := isInfinityOperad_lmMap.{u}
  have hq := hr.1.isOperadFibration_of_isCocartesianFibration hf
  obtain ⟨α, hα⟩ := hφ.exists_equiv
  obtain ⟨c, ⟨hc, hleg⟩, -⟩ := existsUnique_discreteCone x d hs
  have he (j : J) : d j ≫ relativeNerveProjection A.functor ≫ lmMap =
      nerveEdge (lmForget.map (φ j)) := by
    rw [← Category.assoc, hp, lmMap, nerveEdge_comp_nerveMap]
  have hx : (relativeNerveProjection A.functor ≫ lmMap).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ X.base := by
    obtain ⟨j⟩ := ‹Nonempty J›
    let e : (relativeNerve A.functor).Edge x ((relativeNerve A.functor).δ 0
        (SSet.yonedaEquiv (d j))) :=
      Edge.mk _ (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]) rfl
    exact ((symm_edge_comp_eq_nerveEdge_iff e (lmForget.map (φ j))).1
      ((congrArg (· ≫ relativeNerveProjection A.functor ≫ lmMap)
        (SSet.yonedaEquiv.symm_apply_apply (d j))).trans (he j))).source
  refine (isRelativeProduct_iff hc hleg).2 (hq.isRelativeLimitDiagram_of_isInertEdge
    (g := fun j ↦ lmForget.map (φ j)) ho.1 ho.2.1 hr.1 hr.2.1 α hα hx hc ?_ ?_)
  · intro j
    rw [hleg]
    refine (hr.1.isInertEdge_comp_iff hf).2 ⟨?_, hd j⟩
    rw [hp]
    have := isStronglyCocartesian_lm_of_inert (φ j) (hφ.1 j)
    exact isInertEdge_iff.2 ⟨_, _, _, hφ.1 j,
      isCocartesianLift_nerveMap (F := lmForget) (φ j) _⟩
  · intro j
    rw [hleg]
    exact he j

/-- When forgetting the module makes a string edge coCartesian, any
further projection of its algebra coordinates has coCartesian composite. -/
private theorem exists_projectedTriangle {a b : DeltaOp.{u}} (f : a ⟶ b)
    {Y : LMObj.{u}} (β : cutFalse.obj b ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ A.M0) (he : e ≫ A.p0 = nerveEdge f)
    (hc : IsCocartesianEdge A.pE (e ≫ A.L_E)) :
    ∃ d g : (Δ[1] : SSet.{u}) ⟶ relativeNerve A.functor,
      IsCompositeTriangle (e ≫ relativeNerveReindex cutTrue A.functor) d g ∧
      d ≫ relativeNerveProjection A.functor = nerveEdge (cutDropMod.app b ≫ β) ∧
      g ≫ relativeNerveProjection A.functor =
        nerveEdge (cutTrue.map f ≫ cutDropMod.app b ≫ β) ∧
      IsCocartesianEdge (relativeNerveProjection A.functor) d ∧
      IsCocartesianEdge (relativeNerveProjection A.functor) g := by
  have hi := (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_FE _).1 hc
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have hbase : (x : RelativeNerve.Simplex A.F0 1).base = ComposableArrows.mk₁ f := by
    have h := congrArg SSet.yonedaEquiv he
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h.trans (SSet.yonedaEquiv.apply_symm_apply _)
  rw [IsEquivalenceInTarget, edgeTargetValue, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at hi
  rw [SSet.yonedaEquiv_symm_comp]
  obtain ⟨m, v, h⟩ := (x : RelativeNerve.Simplex A.F0 1)
  change m = _ at hbase
  subst m
  let x' : RelativeNerve.Simplex A.F0 1 := ⟨ComposableArrows.mk₁ f, v, h⟩
  let y := (relativeNerveReindex cutTrue A.functor).app (op ⦋1⦌) x'
  refine exists_transportTriangle A.quasicategory_fiberObj y (cutDropMod.app b ≫ β) ?_
  change Nonempty (Edge.mk' (SSet.yonedaEquiv
    (v 1 ≫ A.functor.map (cutDropMod.app b ≫ β)))).InvStruct
  rw [Functor.map_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
  obtain ⟨inv⟩ := hi
  exact ⟨(inv.map (A.functor.map β)).ofEq rfl⟩

open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareTopEdge)

private def CutsApart {X Y Z : LMObj.{u}} (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  FinitePointed.IsInert (lmForget.map f) ∧ FinitePointed.IsInert (lmForget.map g) ∧
    ∀ i, (lmForget.map f).toFun (some i) = none ↔ (lmForget.map g).toFun (some i) ≠ none

private theorem relativeProduct_of_cut {X Y Z : LMObj.{u}} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : CutsApart f g) (x : (relativeNerve A.functor) _⦋0⦌)
    {e e' : (Δ[1] : SSet.{u}) ⟶ relativeNerve A.functor}
    (hs : stdSimplex.δ 1 ≫ e = SSet.const x) (hs' : stdSimplex.δ 1 ≫ e' = SSet.const x)
    (hp : e ≫ relativeNerveProjection A.functor = nerveEdge f)
    (hp' : e' ≫ relativeNerveProjection A.functor = nerveEdge g)
    (he : IsCocartesianEdge (relativeNerveProjection A.functor) e)
    (he' : IsCocartesianEdge (relativeNerveProjection A.functor) e') :
    IsRelativeProduct (relativeNerveProjection A.functor) x
      (fun (o : Option PUnit.{u + 1}) ↦ o.elim e (fun _ ↦ e')) := by
  let W : Option PUnit.{u + 1} → LMObj.{u} := fun o ↦ o.elim Y (fun _ ↦ Z)
  let φ : ∀ j, X ⟶ W j := fun j ↦ match j with
    | none => f
    | some _ => g
  refine A.lm_relativeProduct φ ⟨?_, ?_⟩ x _ ?_ ?_ ?_
  · rintro (_ | _) <;> [exact h.1; exact h.2.1]
  · intro i
    by_cases hi : (lmForget.map f).toFun (some i) = none
    · refine ⟨some PUnit.unit, (h.2.2 i).1 hi, ?_⟩
      rintro (_ | _) hk
      · exact (hk hi).elim
      · rfl
    · refine ⟨none, hi, ?_⟩
      rintro (_ | _) hk
      · rfl
      · exact (hi ((h.2.2 i).2 hk)).elim
  · rintro (_ | _) <;> [exact hs; exact hs']
  · rintro (_ | _) <;> [exact hp; exact hp']
  · rintro (_ | _) <;> [exact he; exact he']

/-- Splitting off the first algebra coordinate in both rows detects the
relative pullback square. The left edge need only be coCartesian after
forgetting its module coordinate. -/
private theorem isRelativeLimitDiagram_cutSquare {a b c d : DeltaOp.{u}}
    (f : a ⟶ b) (t : a ⟶ c) (r : b ⟶ d) {Y : LMObj.{u}} (β : cutFalse.obj b ⟶ Y)
    (ht : CutsApart (cutTrue.map t) (cutTrue.map f ≫ cutDropMod.app b ≫ β))
    (hr : CutsApart (cutTrue.map r) (cutDropMod.app b ≫ β))
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A.M0)
    (hf : squareLeftEdge σ ≫ A.p0 = nerveEdge f)
    (ht' : squareTopEdge σ ≫ A.p0 = nerveEdge t)
    (hr' : squareBottomEdge σ ≫ A.p0 = nerveEdge r)
    (hl : IsCocartesianEdge A.pE (squareLeftEdge σ ≫ A.L_E))
    (hu : IsCocartesianEdge A.p0 (squareTopEdge σ))
    (hb : IsCocartesianEdge A.p0 (squareBottomEdge σ)) :
    IsRelativeLimitDiagram A.p0 (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have := innerFibration_relativeNerveProjection (F := A.functor) A.quasicategory_fiberObj
  let m := relativeNerveReindex cutTrue A.functor
  let π := relativeNerveProjection A.functor
  let σ' := σ ≫ m
  have sq := isPullback_relativeNerveReindex cutTrue A.functor
  refine isRelativeLimitDiagram_of_isPullback sq ?_
  erw [Category.assoc]
  obtain ⟨k, l, hτ, hk, hL, hkc, hlc⟩ := A.exists_projectedTriangle f β _ hf hl
  change IsCompositeTriangle (squareLeftEdge σ ≫ m) k l at hτ
  rw [show squareLeftEdge σ ≫ m = squareLeftEdge σ' from Category.assoc _ _ _] at hτ
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ squareTopEdge σ')
  let y := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ squareLeftEdge σ')
  have hx : stdSimplex.δ 1 ≫ squareTopEdge σ' = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hy : stdSimplex.δ 0 ≫ squareLeftEdge σ' = SSet.const y :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hs : stdSimplex.δ 1 ≫ squareLeftEdge σ' = SSet.const x := by
    simp only [← hx, squareLeftEdge, squareTopEdge, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id, stdSimplex.δ_one_eq_const]
  have hs' : stdSimplex.δ 1 ≫ squareBottomEdge σ' = SSet.const y := by
    simp only [← hy, squareLeftEdge, squareBottomEdge, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id, stdSimplex.δ_one_eq_const,
      stdSimplex.δ_zero_eq_const]
  have he {e : (Δ[1] : SSet.{u}) ⟶ A.M0} (hc : IsCocartesianEdge A.p0 e) :
      IsCocartesianEdge π (e ≫ m) :=
    isCocartesianEdge_of_isEquivalenceInTarget A.quasicategory_fiberObj
      ((isEquivalenceInTarget_reindex_iff cutTrue e).2
        ((isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_F0 e).1 hc))
  have hr₀ : squareBottomEdge σ' ≫ π = nerveEdge (cutTrue.map r) := by
    rw [show squareBottomEdge σ' = squareBottomEdge σ ≫ m from (Category.assoc _ _ _).symm,
      Category.assoc, sq.w, ← Category.assoc, hr', nerveEdge_comp_nerveMap]
  have ht₀ : squareTopEdge σ' ≫ π = nerveEdge (cutTrue.map t) := by
    rw [show squareTopEdge σ' = squareTopEdge σ ≫ m from (Category.assoc _ _ _).symm,
      Category.assoc, sq.w, ← Category.assoc, ht', nerveEdge_comp_nerveMap]
  have hb' : IsCocartesianEdge π (squareBottomEdge σ') := by
    rw [show squareBottomEdge σ' = squareBottomEdge σ ≫ m from (Category.assoc _ _ _).symm]
    exact he hb
  have hu' : IsCocartesianEdge π (squareTopEdge σ') := by
    rw [show squareTopEdge σ' = squareTopEdge σ ≫ m from (Category.assoc _ _ _).symm]
    exact he hu
  have hp := A.relativeProduct_of_cut hr y hs' (hτ.middle_eq.symm.trans hy) hr₀ hk hb' hkc
  have hp' := A.relativeProduct_of_cut ht x hx (hτ.source_eq.symm.trans hs) ht₀ hL hu' hlc
  exact (isRelativeLimitDiagram_square_iff σ'
    (g := fun (o : Option PUnit.{u + 1}) ↦ o.elim (squareTopEdge σ') (fun _ ↦ l))
    hx hy rfl hp rfl (fun _ ↦ hτ)).2 hp'

/-- Deleting the first algebra coordinate shifts every other coordinate,
including the module coordinate, by one. -/
private theorem cutTrue_tail_iff {a c : DeltaOp.{u}} (t : a ⟶ c)
    (hlen : a.len.down = c.len.down + 1)
    (ht : ∀ i, (t.down i).val = i.val + 1)
    (i : ULift.{u} (Fin (a.len.down + 1))) (j : ULift.{u} (Fin (c.len.down + 1))) :
    (lmForget.map (cutTrue.map t)).toFun (some i) = some j ↔ i.down.val = j.down.val + 1 := by
  have hlast : (t.down (Fin.last c.len.down)).val = a.len.down := by rw [ht, Fin.val_last, hlen]
  change (if hi : i.down.val < a.len.down then
      match cutGap.{u} t.down ⟨i.down.val, hi⟩ with
      | some k => some (ULift.up (α := Fin (c.len.down + 1))
          ⟨k.down.val, Nat.lt_succ_of_lt k.down.isLt⟩)
      | none =>
        if (t.down (Fin.last c.len.down)).val ≤ i.down.val then
          some ⟨Fin.last c.len.down⟩
        else none
    else some ⟨Fin.last c.len.down⟩) = some j ↔ _
  split
  · rename_i hi
    cases h : cutGap.{u} t.down ⟨i.down.val, hi⟩ with
    | none =>
      rw [hlast, ite_eq_right (not_le.mpr hi)]
      simp only [reduceCtorEq, false_iff]
      intro hij
      let k : ULift.{u} (Fin c.len.down) := ⟨⟨j.down.val, by omega⟩⟩
      have : cutGap.{u} t.down ⟨i.down.val, hi⟩ = some k := by
        rw [cutGap_eq_some_iff, ht, ht]
        simp [k, hij]
      rw [this] at h
      cases h
    | some k =>
      rw [cutGap_eq_some_iff, ht, ht] at h
      simp only [Fin.val_castSucc, Fin.val_succ] at h
      rw [Option.some_inj]
      constructor
      · rintro rfl
        exact le_antisymm (by exact Nat.le_of_lt_succ h.2) h.1
      · intro hij
        apply ULift.down_injective
        apply Fin.ext
        change k.down.val = j.down.val
        omega
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      change i.down.val = c.len.down + 1
      omega
    · intro hij
      apply ULift.down_injective
      apply Fin.ext
      change c.len.down = j.down.val
      omega

/-- Dropping the module after a cut which fixes the first gap and then
projecting onto that gap selects exactly the first input. -/
private theorem firstGap_iff {a b : DeltaOp.{u}} (f : a ⟶ b) (hb : 0 < b.len.down)
    (hf : ∀ i, (f.down i).val = i.val)
    (i : ULift.{u} (Fin (a.len.down + 1))) :
    (lmForget.map (cutTrue.map f ≫ cutDropMod.app b)).toFun (some i) =
      some (ULift.up (α := Fin b.len.down) ⟨0, hb⟩) ↔ i.down.val = 0 := by
  change (lmForget.map (cutLM.map (inclTrue.map f) ≫ cutLM.map (dropModNat.app b))).toFun _ = _ ↔ _
  rw [← Functor.map_comp]
  change (if hi : i.down.val < a.len.down then
    cutGap.{u} f.down ⟨i.down.val, hi⟩ else none) = some _ ↔ _
  split_ifs with hi
  · rw [cutGap_eq_some_iff, hf, hf]
    simp
  · have hb' := (f.down ⟨1, by omega⟩).isLt
    rw [hf] at hb'
    change 1 < a.len.down + 1 at hb'
    exact iff_of_false (by simp) (by omega)

private theorem cutsApart_tail {a b c : DeltaOp.{u}} (t : a ⟶ c)
    (hlen : a.len.down = c.len.down + 1) (ht : ∀ i, (t.down i).val = i.val + 1)
    (f : a ⟶ b) (hb : 0 < b.len.down) (hf : ∀ i, (f.down i).val = i.val) :
    CutsApart (cutTrue.map t) (cutTrue.map f ≫ cutDropMod.app b ≫
      lmProj (cutFalse.obj b) ⟨⟨0, hb⟩⟩) := by
  let u := lmForget.map (cutTrue.map t)
  let v := lmForget.map (cutTrue.map f ≫ cutDropMod.app b ≫
    lmProj (cutFalse.obj b) ⟨⟨0, hb⟩⟩)
  have hv (i : ULift.{u} (Fin (a.len.down + 1))) (j : ULift.{u} (Fin 1)) :
      v.toFun (some i) = some j ↔ i.down.val = 0 := by
    dsimp only [v]
    rw [← Category.assoc, Functor.map_comp]
    exact (FinitePointed.comp_ρ_toFun_eq_some_iff (lmForget.map (cutTrue.map f ≫ cutDropMod.app b))
      ⟨⟨0, hb⟩⟩ j (some i)).trans (firstGap_iff f hb hf i)
  have hu := cutTrue_tail_iff t hlen ht
  refine ⟨?_, ?_, ?_⟩
  · intro j
    change ULift.{u} (Fin (c.len.down + 1)) at j
    refine ⟨some ⟨⟨j.down.val + 1, by change j.down.val + 1 < a.len.down + 1; omega⟩⟩, (hu _ _).2 rfl, ?_⟩
    rintro (_ | i) h
    · exact (Option.some_ne_none _ (h.symm.trans u.map_point)).elim
    · apply congrArg some
      exact ULift.down_injective (Fin.ext ((hu i j).1 h))
  · intro j
    refine ⟨some ⟨⟨0, Nat.zero_lt_succ _⟩⟩, (hv _ _).2 rfl, ?_⟩
    rintro (_ | i) h
    · exact (Option.some_ne_none _ (h.symm.trans v.map_point)).elim
    · apply congrArg some
      exact ULift.down_injective (Fin.ext ((hv i j).1 h))
  · intro i
    change ULift.{u} (Fin (a.len.down + 1)) at i
    constructor
    · intro hi
      have hi₀ : i.down.val = 0 := by
        by_contra h
        let j : ULift.{u} (Fin (c.len.down + 1)) := ⟨⟨i.down.val - 1, by omega⟩⟩
        have h' := (hu i j).2 (by dsimp [j]; omega)
        exact Option.some_ne_none _ (h'.symm.trans hi)
      exact ((hv i ⟨0⟩).2 hi₀).trans_ne (Option.some_ne_none _)
    · intro hi
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
      have hi₀ := (hv i j).1 hj
      cases h : u.toFun (some i) with
      | none => rfl
      | some k =>
        have hk := (hu i k).1 h
        omega

/-- The square of an enriched string obtained by deleting the first algebra
slot horizontally and shortening the right endpoint vertically is a relative
pullback. In particular this applies to every interval of length at least
two and its two maximal proper subintervals. -/
theorem isRelativeLimitDiagram_intervalSquare {n : DeltaOp.{u}} (F : nerve (PoFiber n) ⟶ A.M0)
    (hF : F ≫ A.p0 = nerveMap (jPoFiber n)) (hen : A.IsEnrichedFiberDiagram n F)
    (i i' j' j : Fin (n.len.down + 1)) (hi : i ≤ i') (hi' : i'.val = i.val + 1)
    (hij' : i' ≤ j') (hj : j' ≤ j)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (PoFiber n))
    (ht : squareTopEdge σ = nerveEdge (homOfLE
      (⟨hi, le_refl j⟩ : (⟨i, j, by omega⟩ : PoFiber n) ≤ ⟨i', j, by omega⟩)))
    (hb : squareBottomEdge σ = nerveEdge (homOfLE
      (⟨hi, le_refl j'⟩ : (⟨i, j', by omega⟩ : PoFiber n) ≤ ⟨i', j', hij'⟩)))
    (hl : squareLeftEdge σ = nerveEdge (homOfLE
      (⟨le_refl i, hj⟩ : (⟨i, j, by omega⟩ : PoFiber n) ≤ ⟨i, j', by omega⟩))) :
    IsRelativeLimitDiagram A.p0 (horn22LeftConeIsoSquare.hom ≫ σ ≫ F) := by
  let U : PoFiber n := ⟨i, j, by omega⟩
  let V : PoFiber n := ⟨i', j, by omega⟩
  let W : PoFiber n := ⟨i, j', by omega⟩
  let Z : PoFiber n := ⟨i', j', by omega⟩
  let u : U ⟶ V := homOfLE ⟨hi, le_refl _⟩
  let w : U ⟶ W := homOfLE ⟨le_refl _, hj⟩
  let v : W ⟶ Z := homOfLE ⟨hi, le_refl _⟩
  let p := jPoFiber n
  have hu : squareTopEdge (σ ≫ F) = nerveEdge u ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ht)
  have hv : squareBottomEdge (σ ≫ F) = nerveEdge v ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hb)
  have hw : squareLeftEdge (σ ≫ F) = nerveEdge w ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hl)
  have hW : 0 < (p.obj W).len.down := by change 0 < j'.val - i.val; omega
  let β := lmProj (cutFalse.obj (p.obj W)) ⟨⟨0, hW⟩⟩
  refine A.isRelativeLimitDiagram_cutSquare (p.map w) (p.map u) (p.map v) β
    ?_ ?_ (σ ≫ F) ?_ ?_ ?_ ?_ ?_ ?_
  · refine cutsApart_tail _ ?_ ?_ _ hW ?_
    · change j.val - i.val = j.val - i'.val + 1
      omega
    · intro k
      change i'.val + k.val - i.val = k.val + 1
      omega
    · intro k
      change i.val + k.val - i.val = k.val
      omega
  · have h := cutsApart_tail (p.map v) (by
      change j'.val - i.val = j'.val - i'.val + 1
      omega) (fun k ↦ by
        change i'.val + k.val - i.val = k.val + 1
        omega) (𝟙 (p.obj W)) hW (fun _ ↦ rfl)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h
  · rw [hw, Category.assoc, hF, nerveEdge_comp_nerveMap]
  · rw [hu, Category.assoc, hF, nerveEdge_comp_nerveMap]
  · rw [hv, Category.assoc, hF, nerveEdge_comp_nerveMap]
  · rw [hw, Category.assoc]
    exact hen.2 i i j' j (le_refl _) (le_trans hi hij') hj
  · rw [hu]
    exact hen.1 i i' j hi (le_trans hij' hj)
  · rw [hv]
    exact hen.1 i i' j' hi hij'

/-! ### Limits over proper subintervals -/

open LeanFormalizations.Quasicategories (leftAnodyneExtensions)
open HigherAlgebra.Limits (subsetInclusion nerveSquare)
open scoped CategoryTheory.Prod

variable {n : DeltaOp.{u}}

/-- The two maximal proper subintervals and their overlap. -/
private def cuts (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val) :
    CospanPoset.{u} →o {v : PoFiber n // w < v} where
  toFun a := by
    have ha := a.down.2
    have hl := a.down.1.1.isLt
    have hr := a.down.1.2.isLt
    let v : PoFiber n := ⟨⟨w.lo.val + a.down.1.1.val, by omega⟩,
      ⟨w.hi.val - a.down.1.2.val, by omega⟩, by simp only [Fin.le_def]; omega⟩
    refine ⟨v, lt_of_le_not_ge ⟨?_, ?_⟩ ?_⟩
    · exact Nat.le_add_right _ _
    · exact Nat.sub_le _ _
    · rintro ⟨h₁, h₂⟩
      change w.lo.val + a.down.1.1.val ≤ w.lo.val at h₁
      change w.hi.val ≤ w.hi.val - a.down.1.2.val at h₂
      exact ha (Prod.ext (Fin.ext (by change a.down.1.1.val = 0; omega))
        (Fin.ext (by change a.down.1.2.val = 0; omega)))
  monotone' := fun _ _ h ↦ ⟨Nat.add_le_add_left h.1 _, Nat.sub_le_sub_left h.2 _⟩

private theorem leftAnodyne_cuts (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val) :
    leftAnodyneExtensions (nerveMap (cuts w hw).monotone.functor) := by
  let g := cuts w hw
  have le_iff (a : CospanPoset.{u}) (v : {v : PoFiber n // w < v}) :
      g a ≤ v ↔ w.lo.val + a.down.1.1.val ≤ v.1.lo.val ∧
        v.1.hi.val ≤ w.hi.val - a.down.1.2.val := Iff.rfl
  have hmax (v : {v : PoFiber n // w < v}) :
      ∃ a, g a ≤ v ∧ ∀ b, g b ≤ v → b ≤ a := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := lt_iff_le_not_ge.1 v.2
    let i : Fin 2 := if v.1.lo ≤ w.lo then 0 else 1
    let j : Fin 2 := if w.hi ≤ v.1.hi then 0 else 1
    have hij : (i, j) ≠ (0, 0) := by
      dsimp only [i, j]
      split_ifs <;> first | decide | exact (h₃ ⟨by assumption, by assumption⟩).elim
    refine ⟨⟨⟨(i,j),hij⟩⟩, (le_iff _ v).2 ?_, fun b h ↦ ?_⟩
    · change w.lo.val + i.val ≤ v.1.lo.val ∧ v.1.hi.val ≤ w.hi.val - j.val
      dsimp only [i, j]
      split_ifs <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
    · rw [le_iff] at h
      change b.down.1.1 ≤ i ∧ b.down.1.2 ≤ j
      dsimp only [i, j]
      split_ifs <;> simp only [Fin.le_def, Fin.val_zero, Fin.val_one] <;> omega
  have hc := isCofinal_nerveMap_op_of_directedOn g.monotone fun v ↦ by
    obtain ⟨a, ha, hm⟩ := hmax v
    exact ⟨⟨a, ha⟩, .inl fun b hb c hc ↦ ⟨a, ha, hm b hb, hm c hc⟩⟩
  have : Mono (nerveMap g.monotone.functor) := by
    have : g.monotone.functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    apply ReedyStage.mono_nerveMap_of_obj_injective
    intro a b he
    have h := (le_iff a (g b)).1 (le_of_eq he)
    have h' := (le_iff b (g a)).1 (le_of_eq he.symm)
    change w.lo.val + a.down.1.1.val ≤ w.lo.val + b.down.1.1.val ∧
      w.hi.val - b.down.1.2.val ≤ w.hi.val - a.down.1.2.val at h
    change w.lo.val + b.down.1.1.val ≤ w.lo.val + a.down.1.1.val ∧
      w.hi.val - a.down.1.2.val ≤ w.hi.val - b.down.1.2.val at h'
    exact ULift.down_injective (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  have : Mono (opFunctor.map (nerveMap g.monotone.functor)) :=
    inferInstanceAs (Mono (opEquivalence.functor.map _))
  rw [LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions,
    ← isRightAnodyne_iff_rightAnodyneExtensions, ← isCofinal_iff_isRightAnodyne_of_mono]
  exact isCofinal_op_nerveMap_of_isCofinal_op _ hc

set_option maxHeartbeats 600000 in
/-- Every interval of length at least two is the relative limit over
its proper subintervals. -/
theorem isRelativeLimitDiagram_properIntervals (F : nerve (PoFiber n) ⟶ A.M0)
    (hF : F ≫ A.p0 = nerveMap (jPoFiber n)) (hen : A.IsEnrichedFiberDiagram n F)
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val)
    (c : simplicialLeftCone (nerve {v : PoFiber n // w < v}) ⟶ nerve (PoFiber n))
    (hc : simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex w))
    (hc' : simplicialJoinInr _ _ ≫ c = subsetInclusion (fun v ↦ w < v)) :
    IsRelativeLimitDiagram A.p0 (c ≫ F) := by
  have := A.quasicategory_M0
  have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
  let i' : Fin (n.len.down + 1) := ⟨w.lo.val + 1, by omega⟩
  let j' : Fin (n.len.down + 1) := ⟨w.hi.val - 1, by omega⟩
  have hi : w.lo ≤ i' := Nat.le_succ _
  have hj : j' ≤ w.hi := Nat.sub_le _ _
  have hmid : i' ≤ j' := by change w.lo.val + 1 ≤ w.hi.val - 1; omega
  let X : PoFiber n := ⟨i', w.hi, hmid.trans hj⟩
  let Y : PoFiber n := ⟨w.lo, j', hi.trans hmid⟩
  let Z : PoFiber n := ⟨i', j', hmid⟩
  let f : w ⟶ X := homOfLE ⟨hi, le_rfl⟩
  let g : w ⟶ Y := homOfLE ⟨le_rfl, hj⟩
  let h : X ⟶ Z := homOfLE ⟨le_rfl, hj⟩
  let k : Y ⟶ Z := homOfLE ⟨hi, le_rfl⟩
  let s : CommSq f g h k := ⟨Subsingleton.elim _ _⟩
  let j := horn22IsoNerveCospan.hom ≫ nerveMap (cuts w hw).monotone.functor
  have hj' : leftAnodyneExtensions j :=
    LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
      (MorphismProperty.of_isIso _ _) (leftAnodyne_cuts w hw)
  have hcone : simplicialLeftConeFunctor.map j ≫ c =
      horn22LeftConeIsoSquare.hom ≫ nerveSquare s := by
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ c = _
    refine HigherToposTheory.nerve_poset_join_hom_ext ?_ ?_
    · refine ((reassoc_of% (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) j)) c).trans ?_
      refine hc.trans ?_
      rw [nerveSquare,
        reassoc_of% simplicialJoinInl_horn22LeftConeIsoSquare]
      apply HigherToposTheory.nerve_poset_hom_ext
      intro x
      rw [SSet.const_app]
      exact ComposableArrows.ext₀ rfl
    · refine ((reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) j)) c).trans ?_
      refine (congrArg (j ≫ ·) hc').trans ?_
      rw [nerveSquare, reassoc_of% simplicialJoinInr_horn22LeftConeIsoSquare]
      apply HigherToposTheory.nerve_poset_hom_ext
      intro x
      apply ComposableArrows.ext₀
      change ((cuts w hw) (((horn22IsoNerveCospan.hom).app (op ⦋0⦌) x).obj 0)).1 =
        (commSquareDiagram.{u, u, u} f g h k s.w).obj
          ⟨(((horn22IsoNerveCospan.hom).app (op ⦋0⦌) x).obj 0).down.1⟩
      generalize ((horn22IsoNerveCospan.hom).app (op ⦋0⦌) x).obj 0 = p
      obtain ⟨⟨⟨a,b⟩,hp⟩⟩ := p
      fin_cases a <;> fin_cases b
      · exact (hp rfl).elim
      · rfl
      · rfl
      · rfl
  erw [isRelativeLimitDiagram_iff_of_leftAnodyneExtensions A.p0 hj', ← Category.assoc, hcone,
    Category.assoc]
  refine A.isRelativeLimitDiagram_intervalSquare F hF hen w.lo i' j' w.hi hi rfl hmid hj
    (nerveSquare s) ?_ ?_ ?_
  · exact HigherAlgebra.Limits.ι₀_nerveSquare s
  · apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  · apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

/-! ### Extending families along the interval filtration -/

open LeanFormalizations.Quasicategories (nerveSubsetInclusion)
open HigherAlgebra.SimplicialSet.JoinPrism (boundaryLast)

private theorem inUpperNerve {P : Type u} [PartialOrder P] {S : Set P} (hS : IsUpperSet S)
    {d : SimplexCategoryᵒᵖ} (x : (nerve P).obj d) :
    x ∈ (Subcomplex.range (nerveSubsetInclusion S)).obj d ↔ x.obj 0 ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (y.obj 0).property
  · intro h
    change x ∈ (Subcomplex.range (subsetInclusion (fun p ↦ p ∈ S))).obj d
    rw [HigherAlgebra.Limits.range_subsetInclusion, mem_fullSubcategory_obj]
    intro i
    exact hS (leOfHom (x.map (homOfLE (Fin.zero_le (i.toOrderHom 0))))) h

/-- Two upper sets glue along their intersection because membership of
each simplex in an upper set is tested on its first vertex. -/
private theorem isPushout_nerveUpperSets {P : Type u} [PartialOrder P]
    {I S T U : Set P} (hS : IsUpperSet S) (hT : IsUpperSet T)
    (hI : I = S ∩ T) (hU : U = S ∪ T)
    (a : I ⊆ S) (b : I ⊆ T) (c : S ⊆ U) (d : T ⊆ U) :
    IsPushout (nerveSubsetMap a) (nerveSubsetMap b) (nerveSubsetMap c) (nerveSubsetMap d) := by
  have hi : IsUpperSet I := hI ▸ hS.inter hT
  have hu : IsUpperSet U := hU ▸ hS.union hT
  have sq : Subcomplex.BicartSq (Subcomplex.range (nerveSubsetInclusion I))
      (Subcomplex.range (nerveSubsetInclusion S)) (Subcomplex.range (nerveSubsetInclusion T))
      (Subcomplex.range (nerveSubsetInclusion U)) := by
    constructor
    · ext k x
      change _ ∨ _ ↔ _
      rw [inUpperNerve hS, inUpperNerve hT, inUpperNerve hu, hU]
      rfl
    · ext k x
      change _ ∧ _ ↔ _
      rw [inUpperNerve hS, inUpperNerve hT, inUpperNerve hi, hI]
      rfl
  let e (V : Set P) := asIso (Subcomplex.toRange (nerveSubsetInclusion V))
  refine sq.isPushout.of_iso' (e I) (e S) (e T) (e U) ?_ ?_ ?_ ?_
  · apply (cancel_mono (Subcomplex.range (nerveSubsetInclusion S)).ι).1
    simp [e, Category.assoc]
  · apply (cancel_mono (Subcomplex.range (nerveSubsetInclusion T)).ι).1
    simp [e, Category.assoc]
  · apply (cancel_mono (Subcomplex.range (nerveSubsetInclusion U)).ι).1
    simp [e, Category.assoc]
  · apply (cancel_mono (Subcomplex.range (nerveSubsetInclusion U)).ι).1
    simp [e, Category.assoc]

private theorem upperCone {P : Type u} [PartialOrder P] (w : P) :
    ∃ e : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Set.Ioi w)) ≅ nerve (Set.Ici w),
      simplicialJoinInr _ _ ≫ e.hom = nerveSubsetMap Set.Ioi_subset_Ici_self ∧
      simplicialJoinInl _ _ ≫ e.hom = SSet.const (nerveVertex (⟨w, le_rfl⟩ : Set.Ici w)) := by
  let i := (show Monotone (Set.inclusion (Set.Ioi_subset_Ici_self (a := w))) from
    fun _ _ h ↦ h).functor
  have : i.Full := ⟨fun k ↦ ⟨homOfLE (leOfHom k), Subsingleton.elim _ _⟩⟩
  have : i.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  refine HigherAlgebra.Nerve.exists_leftConeIso_nerve i
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.Ici w ↦ x.val) h)) ⟨w, le_rfl⟩ ?_ ?_ ?_
  · intro d
    constructor
    · intro hd
      exact ⟨⟨d.1, lt_of_le_of_ne d.2 (fun h ↦ hd (Subtype.ext h.symm))⟩, rfl⟩
    · rintro ⟨a, rfl⟩ h
      exact a.2.ne (congrArg Subtype.val h).symm
  · intro d
    exact ⟨⟨⟨homOfLE d.2⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · exact fun d k ↦ Subtype.ext (le_antisymm (leOfHom k) d.2)

open CartesianMonoidalCategory (lift_whiskerRight_assoc comp_lift)

private theorem extendAtInterval {m : ℕ} (hm : 0 < m)
    (f : nerve (PoFiber n) ⊗ (∂Δ[m] : SSet.{u}) ⟶ A.M0)
    (hf : f ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n))
    (hen : A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const (boundaryLast hm)) ≫ f))
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val)
    (g : nerve (Set.Ioi w) ⊗ Δ[m] ⟶ A.M0)
    (hg : g ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (Set.Ioi w) ≫ nerveMap (jPoFiber n))
    (hb : _ ◁ (boundary m).ι ≫ g = nerveSubsetInclusion (Set.Ioi w) ▷ _ ≫ f) :
    ∃ t : nerve (Set.Ici w) ⊗ Δ[m] ⟶ A.M0,
      t ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary m).ι ≫ t = nerveSubsetInclusion (Set.Ici w) ▷ _ ≫ f ∧
      nerveSubsetMap Set.Ioi_subset_Ici_self ▷ _ ≫ t = g := by
  have : InnerFibration A.p0 := innerFibration_of_isCocartesianFibration A.isCocartesianFibration_p0
  obtain ⟨e, he, he'⟩ := upperCone w
  let c := e.hom ≫ nerveSubsetInclusion (Set.Ici w)
  have hc : simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex w) := by
    dsimp only [c]
    rw [← Category.assoc, he', SSet.const_comp]
    rfl
  have hc' : simplicialJoinInr _ _ ≫ c = nerveSubsetInclusion (Set.Ioi w) := by
    dsimp only [c]
    rw [← Category.assoc, he, nerveSubsetMap_nerveSubsetInclusion]
  have hlim := A.isRelativeLimitDiagram_properIntervals _ (by
      rw [Category.assoc, hf, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
    hen w hw c hc hc'
  obtain ⟨l, hl, hb', hg'⟩ := SimplicialSet.JoinPrism.fill_cone (nerve (Set.Ioi w)) m hm A.p0
    (fst _ _ ≫ c ≫ nerveMap (jPoFiber n)) (c ▷ _ ≫ f) g
    (by rw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [hg, CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc
      (simplicialJoinInr _ _), hc'])
    (by rw [hb, ← comp_whiskerRight_assoc, hc'])
    (by
      erw [lift_whiskerRight_assoc, Category.id_comp]
      erw [← Category.assoc c, comp_lift, Category.comp_id, SSet.comp_const] at hlim
      exact hlim)
  refine ⟨e.inv ▷ _ ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hl, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    dsimp only [c]
    rw [Category.assoc, e.inv_hom_id_assoc]
  · rw [whisker_exchange_assoc, hb', ← comp_whiskerRight_assoc]
    dsimp only [c]
    rw [e.inv_hom_id_assoc]
  · rw [← comp_whiskerRight_assoc, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hg'

open CartesianMonoidalCategory (whiskerRight_fst_assoc)

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem fillUnion {m : ℕ} (f : nerve (PoFiber n) ⊗ (∂Δ[m] : SSet.{u}) ⟶ A.M0)
    {I S T U : Set (PoFiber n)} (hS : IsUpperSet S) (hT : IsUpperSet T)
    (hI : I = S ∩ T) (hU : U = S ∪ T)
    (a : I ⊆ S) (b : I ⊆ T) (c : S ⊆ U) (d : T ⊆ U)
    (s : nerve S ⊗ Δ[m] ⟶ A.M0)
    (hs : s ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion S ≫ nerveMap (jPoFiber n))
    (hs' : _ ◁ (boundary m).ι ≫ s = nerveSubsetInclusion S ▷ _ ≫ f)
    (t : nerve T ⊗ Δ[m] ⟶ A.M0)
    (ht : t ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion T ≫ nerveMap (jPoFiber n))
    (ht' : _ ◁ (boundary m).ι ≫ t = nerveSubsetInclusion T ▷ _ ≫ f)
    (h : nerveSubsetMap a ▷ _ ≫ s = nerveSubsetMap b ▷ _ ≫ t) :
    ∃ r : nerve U ⊗ Δ[m] ⟶ A.M0,
      r ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion U ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary m).ι ≫ r = nerveSubsetInclusion U ▷ _ ≫ f ∧
      nerveSubsetMap c ▷ _ ≫ r = s ∧ nerveSubsetMap d ▷ _ ≫ r = t := by
  have sq := isPushout_nerveUpperSets hS hT hI hU a b c d
  have sq' := sq.map (MonoidalCategory.tensorRight (Δ[m] : SSet.{u}))
  let r := sq'.desc s t h
  have hr₁ : nerveSubsetMap c ▷ _ ≫ r = s := sq'.inl_desc s t h
  have hr₂ : nerveSubsetMap d ▷ _ ≫ r = t := sq'.inr_desc s t h
  refine ⟨r, ?_, ?_, hr₁, hr₂⟩
  · apply sq'.hom_ext
    · change nerveSubsetMap c ▷ _ ≫ _ = nerveSubsetMap c ▷ _ ≫ _
      rw [← Category.assoc, hr₁, hs, whiskerRight_fst_assoc, nerveSubsetMap_nerveSubsetInclusion_assoc]
    · change nerveSubsetMap d ▷ _ ≫ _ = nerveSubsetMap d ▷ _ ≫ _
      rw [← Category.assoc, hr₂, ht, whiskerRight_fst_assoc, nerveSubsetMap_nerveSubsetInclusion_assoc]
  · apply (sq.map (MonoidalCategory.tensorRight (∂Δ[m] : SSet.{u}))).hom_ext
    · change nerveSubsetMap c ▷ _ ≫ _ = nerveSubsetMap c ▷ _ ≫ _
      rw [← whisker_exchange_assoc, hr₁, hs', ← comp_whiskerRight_assoc,
        nerveSubsetMap_nerveSubsetInclusion]
    · change nerveSubsetMap d ▷ _ ≫ _ = nerveSubsetMap d ▷ _ ≫ _
      rw [← whisker_exchange_assoc, hr₂, ht', ← comp_whiskerRight_assoc,
        nerveSubsetMap_nerveSubsetInclusion]

private theorem fillInsert {m : ℕ} (hm : 0 < m)
    (f : nerve (PoFiber n) ⊗ (∂Δ[m] : SSet.{u}) ⟶ A.M0)
    (hf : f ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n))
    (hen : A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const (boundaryLast hm)) ≫ f))
    {S : Set (PoFiber n)} (hS : IsUpperSet S) (s : nerve S ⊗ Δ[m] ⟶ A.M0)
    (hs : s ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion S ≫ nerveMap (jPoFiber n))
    (hs' : _ ◁ (boundary m).ι ≫ s = nerveSubsetInclusion S ▷ _ ≫ f)
    (w : PoFiber n) (hw : w.lo.val + 2 ≤ w.hi.val) (h₀ : w ∉ S) (h₁ : Set.Ioi w ⊆ S) :
    ∃ r : nerve ↥(S ∪ Set.Ici w : Set (PoFiber n)) ⊗ Δ[m] ⟶ A.M0,
      r ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (S ∪ Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary m).ι ≫ r = nerveSubsetInclusion (S ∪ Set.Ici w) ▷ _ ≫ f ∧
      nerveSubsetMap Set.subset_union_left ▷ _ ≫ r = s := by
  let g := nerveSubsetMap h₁ ▷ (Δ[m] : SSet.{u}) ≫ s
  obtain ⟨t, ht, ht', h⟩ := A.extendAtInterval hm f hf hen w hw g
    (by dsimp only [g]; rw [Category.assoc, hs, whiskerRight_fst_assoc,
      nerveSubsetMap_nerveSubsetInclusion_assoc])
    (by dsimp only [g]; rw [whisker_exchange_assoc, hs', ← comp_whiskerRight_assoc,
      nerveSubsetMap_nerveSubsetInclusion])
  have hI : Set.Ioi w = S ∩ Set.Ici w := by
    ext v
    exact ⟨fun hv ↦ ⟨h₁ hv, Set.Ioi_subset_Ici_self hv⟩, fun hv ↦
      show w < v from lt_of_le_of_ne hv.2 (fun e : w = v ↦ h₀ (e.symm ▸ hv.1))⟩
  obtain ⟨r, hr, hr', h₁, -⟩ := A.fillUnion f hS (IsUpperSet.Ici w) hI rfl h₁
    Set.Ioi_subset_Ici_self Set.subset_union_left Set.subset_union_right s hs hs' t ht ht' h.symm
  exact ⟨r, hr, hr', h₁⟩

/-- The subposet of degenerate intervals of a string. -/
private def diagonal (n : DeltaOp.{u}) : Set (PoFiber n) :=
  {w | w.lo = w.hi}

private def diagonalChart (n : DeltaOp.{u}) : nerve (Po0Fiber n) ≅ nerve (diagonal n) := by
  let i : Po0Fiber n ⥤ ↥(diagonal n) :=
    Discrete.functor fun x ↦ ⟨⟨x.down, x.down, le_rfl⟩, rfl⟩
  have : i.Full := by
    constructor
    intro a b g
    have h : a.as.down ≤ b.as.down ∧ b.as.down ≤ a.as.down := leOfHom g
    exact ⟨eqToHom (Discrete.ext (ULift.down_injective (le_antisymm h.1 h.2))), Subsingleton.elim _ _⟩
  have : i.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (nerveMap i) := by
    refine HigherAlgebra.Nerve.isIso_nerveMap i ⟨fun a b h ↦ ?_, ?_⟩
    · exact Discrete.ext (ULift.down_injective
        (congrArg (fun v : ↥(diagonal n) ↦ v.1.lo) h))
    · rintro ⟨⟨a,b,h⟩, he⟩
      change a = b at he
      subst b
      exact ⟨Discrete.mk ⟨a⟩, rfl⟩
  exact asIso (nerveMap i)

private theorem diagonalChart_hom (n : DeltaOp.{u}) :
    (diagonalChart n).hom ≫ nerveSubsetInclusion (diagonal n) = nerveMap (inclPo0Fiber n) := by
  apply nerve_hom_ext_of_vertices
  intro x
  rfl

/-- The proper subintervals of an adjacent pair are degenerate. -/
private theorem diagonal_of_proper {w : PoFiber n} (hw : w.hi.val = w.lo.val + 1) :
    Set.Ioi w ⊆ diagonal n := by
  intro v hv
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := lt_iff_le_not_ge.1 (show w < v from hv)
  have hle := v.le
  change v.lo = v.hi
  by_contra h
  exact h₃ ⟨by omega, by omega⟩

/-- For a boundary family ending at an enriched string, a filler constant
on all degenerate intervals exists as soon as such a filler exists on
each interval of length one. -/
theorem exists_filler_of_adjacent {m : ℕ} (hm : 0 < m)
    (f : nerve (PoFiber n) ⊗ (∂Δ[m] : SSet.{u}) ⟶ A.M0)
    (hf : f ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n))
    (hen : A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const (boundaryLast hm)) ≫ f))
    (G₀ : A.M0 _⦋0⦌)
    (h₀ : nerveMap (inclPo0Fiber n) ▷ _ ≫ f = SSet.const G₀)
    (h₁ : ∀ w : PoFiber n, w.hi.val = w.lo.val + 1 →
      ∃ t : nerve (Set.Ici w) ⊗ Δ[m] ⟶ A.M0,
        t ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
        _ ◁ (boundary m).ι ≫ t = nerveSubsetInclusion (Set.Ici w) ▷ _ ≫ f ∧
        nerveSubsetMap Set.Ioi_subset_Ici_self ▷ _ ≫ t = SSet.const G₀) :
    ∃ l : nerve (PoFiber n) ⊗ Δ[m] ⟶ A.M0, l ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary m).ι ≫ l = f ∧ nerveMap (inclPo0Fiber n) ▷ _ ≫ l = SSet.const G₀ := by
  have : Finite (PoFiber n) := Finite.of_injective
    (fun x : PoFiber n ↦ (x.lo, x.hi)) (by
      rintro ⟨a,b,h₁⟩ ⟨c,d,h₂⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl)
  let E := diagonal n
  let e : nerve E ⊗ Δ[m] ⟶ A.M0 := SSet.const G₀
  have hD : nerveSubsetInclusion E ▷ _ ≫ f = SSet.const G₀ := by
    apply (cancel_epi ((diagonalChart n).hom ▷ (∂Δ[m] : SSet.{u}))).1
    rw [← comp_whiskerRight_assoc, diagonalChart_hom, h₀, SSet.comp_const]
  have he : e ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion E ≫ nerveMap (jPoFiber n) := by
    let p := lift (fst (nerve E) (Δ[m] : SSet.{u})) (SSet.const (boundaryLast hm))
    have hp : p ≫ nerveSubsetInclusion E ▷ _ ≫ f = e := hD ▸ SSet.comp_const p G₀
    rw [← hp, Category.assoc, Category.assoc, hf, whiskerRight_fst_assoc]
    exact CartesianMonoidalCategory.lift_fst_assoc _ _ _
  have he' : _ ◁ (boundary m).ι ≫ e = nerveSubsetInclusion E ▷ _ ≫ f := by
    rw [hD, show e = SSet.const G₀ from rfl, SSet.comp_const]
  let K : Set (Set (PoFiber n)) := {S | IsUpperSet S ∧
    ∃ (j : E ⊆ S) (s : nerve S ⊗ Δ[m] ⟶ A.M0),
      s ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion S ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary m).ι ≫ s = nerveSubsetInclusion S ▷ _ ≫ f ∧
      nerveSubsetMap j ▷ _ ≫ s = e}
  have hE : IsUpperSet E := by
    intro a b hab ha
    obtain ⟨h₁, h₂⟩ := hab
    change a.lo = a.hi at ha
    exact le_antisymm b.le (h₂.trans (ha.symm.le.trans h₁))
  have hK : K.Nonempty := ⟨E, hE, Set.Subset.rfl, e, he, he', by
    rw [nerveSubsetMap_refl, id_whiskerRight, Category.id_comp]⟩
  obtain ⟨S, ⟨hS, hsub, s, hs, hs', hse⟩, hmax⟩ := (Set.toFinite K).exists_maximal hK
  have hu : S = Set.univ := by
    by_contra hne
    obtain ⟨w, hw, hw'⟩ := (Set.toFinite Sᶜ).exists_maximal (Set.nonempty_compl.2 hne)
    have ha : Set.Ioi w ⊆ S := by
      intro v hv
      by_contra hn
      exact (not_le_of_gt hv) (hw' hn (le_of_lt hv))
    have hpos : w.lo < w.hi := lt_of_le_of_ne w.le (fun h ↦ hw (hsub h))
    have hstep : ∃ r : nerve ↥(S ∪ Set.Ici w : Set (PoFiber n)) ⊗ Δ[m] ⟶ A.M0,
        r ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (S ∪ Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
        _ ◁ (boundary m).ι ≫ r = nerveSubsetInclusion (S ∪ Set.Ici w) ▷ _ ≫ f ∧
        nerveSubsetMap Set.subset_union_left ▷ _ ≫ r = s := by
      by_cases hlen : w.lo.val + 2 ≤ w.hi.val
      · exact A.fillInsert hm f hf hen hS s hs hs' w hlen hw ha
      have hlen' : w.hi.val = w.lo.val + 1 := by omega
      obtain ⟨t, ht, ht', h⟩ := h₁ w hlen'
      have hI : Set.Ioi w = S ∩ Set.Ici w := by
        ext v
        exact ⟨fun hv ↦ ⟨ha hv, Set.Ioi_subset_Ici_self hv⟩, fun hv ↦
          show w < v from lt_of_le_of_ne hv.2 (fun e : w = v ↦ hw (e.symm ▸ hv.1))⟩
      have hag : nerveSubsetMap ha ▷ _ ≫ s = SSet.const G₀ := by
        rw [← nerveSubsetMap_comp (diagonal_of_proper hlen') hsub, comp_whiskerRight_assoc, hse]
        exact SSet.comp_const _ _
      obtain ⟨r, hr, hr', hrs, -⟩ := A.fillUnion f hS (IsUpperSet.Ici w) hI rfl ha
        Set.Ioi_subset_Ici_self Set.subset_union_left Set.subset_union_right
        s hs hs' t ht ht' (hag.trans h.symm)
      exact ⟨r, hr, hr', hrs⟩
    obtain ⟨r, hr, hr', hrs⟩ := hstep
    have hx : S ∪ Set.Ici w ⊆ S := hmax
      ⟨hS.union (IsUpperSet.Ici w), hsub.trans Set.subset_union_left, r, hr, hr', by
        rw [← nerveSubsetMap_comp hsub Set.subset_union_left, comp_whiskerRight_assoc,
          hrs, hse]⟩
      Set.subset_union_left
    exact hw (hx (show w ∈ S ∪ Set.Ici w from Or.inr (le_refl w)))
  subst S
  let i := nerveMap (show Monotone fun x : PoFiber n ↦
    (⟨x, trivial⟩ : (Set.univ : Set (PoFiber n))) from fun _ _ h ↦ h).functor
  have hi : i ≫ nerveSubsetInclusion _ = 𝟙 _ := rfl
  refine ⟨i ▷ _ ≫ s, ?_, ?_, ?_⟩
  · rw [Category.assoc, hs, whiskerRight_fst_assoc, ← Category.assoc i, hi, Category.id_comp]
  · rw [whisker_exchange_assoc, hs', ← comp_whiskerRight_assoc, hi, id_whiskerRight,
      Category.id_comp]
  · rw [← diagonalChart_hom, comp_whiskerRight_assoc, ← comp_whiskerRight_assoc
      (nerveSubsetInclusion _)]
    change (diagonalChart n).hom ▷ _ ≫ nerveSubsetMap hsub ▷ _ ≫ s = _
    rw [hse]
    exact SSet.comp_const _ _

/-! ### Charts for an adjacent pair -/

section Charts

variable (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)

private def adjacentIndex (i : Fin 2) : Fin (n.len.down + 1) :=
  ⟨w.lo.val + i.val, by omega⟩

/-- The inclusion of the three subintervals of an adjacent pair. -/
def adjacentIntervals : PoFiber (deltaObj.{u} 1) →o PoFiber n where
  toFun a :=
    ⟨adjacentIndex w hw a.lo, adjacentIndex w hw a.hi, Nat.add_le_add_left a.le _⟩
  monotone' _ _ h := ⟨Nat.add_le_add_left h.1 _, Nat.add_le_add_left h.2 _⟩

private theorem adjacent_le_iff (a b : PoFiber (deltaObj.{u} 1)) :
    adjacentIntervals w hw a ≤ adjacentIntervals w hw b ↔ a ≤ b := by
  change (w.lo.val + a.lo.val ≤ w.lo.val + b.lo.val ∧
      w.lo.val + b.hi.val ≤ w.lo.val + a.hi.val) ↔
    a.lo.val ≤ b.lo.val ∧ b.hi.val ≤ a.hi.val
  simp

private def adjacentIci : PoFiber (deltaObj.{u} 1) ⥤ ↥(Set.Ici w) :=
  (show Monotone (fun a ↦ (⟨adjacentIntervals w hw a, by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have h : a.hi.val < 2 := a.hi.isLt
    change w.lo.val + a.hi.val ≤ w.hi.val
    omega⟩ : Set.Ici w)) from (adjacentIntervals w hw).monotone).functor

private theorem isIso_adjacentIci : IsIso (nerveMap (adjacentIci w hw)) := by
  let i := adjacentIci w hw
  have : i.Full := ⟨fun k ↦
    ⟨homOfLE ((adjacent_le_iff w hw _ _).1 (leOfHom k)), Subsingleton.elim _ _⟩⟩
  have : i.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  refine HigherAlgebra.Nerve.isIso_nerveMap i ⟨fun a b h ↦ ?_, ?_⟩
  · exact le_antisymm ((adjacent_le_iff w hw _ _).1 (le_of_eq
      (congrArg (fun v : Set.Ici w ↦ v.val) h))) ((adjacent_le_iff w hw _ _).1 (le_of_eq
        (congrArg (fun v : Set.Ici w ↦ v.val) h.symm)))
  · rintro ⟨⟨a,b,h⟩,h'⟩
    change w.lo ≤ a ∧ b ≤ w.hi at h'
    let c : Fin 2 := ⟨a.val - w.lo.val, by omega⟩
    let d : Fin 2 := ⟨b.val - w.lo.val, by omega⟩
    refine ⟨⟨c,d,Nat.sub_le_sub_right h _⟩, Subtype.ext ?_⟩
    change PoFiber.mk (adjacentIndex w hw c) (adjacentIndex w hw d) _ = PoFiber.mk a b h
    have hc : adjacentIndex w hw c = a := Fin.ext (Nat.add_sub_of_le h'.1)
    have hd : adjacentIndex w hw d = b := Fin.ext (Nat.add_sub_of_le (h'.1.trans h))
    simp only [hc, hd]

private def adjacentIoi : Po0Fiber (deltaObj.{u} 1) ⥤ ↥(Set.Ioi w) :=
  Discrete.functor fun a ↦
    ⟨adjacentIntervals w hw ((inclPo0Fiber _).obj ⟨a⟩), by
      refine lt_of_le_not_ge (show w ≤ adjacentIntervals w hw ((inclPo0Fiber _).obj ⟨a⟩) from
        ((adjacentIci w hw).obj ((inclPo0Fiber _).obj ⟨a⟩)).2) ?_
      intro h
      change adjacentIndex w hw a.down ≤ w.lo ∧ w.hi ≤ adjacentIndex w hw a.down at h
      exact (not_le_of_gt (show w.lo < w.hi by omega)) (h.2.trans h.1)⟩

private theorem isIso_adjacentIoi : IsIso (nerveMap (adjacentIoi w hw)) := by
  let i := adjacentIoi w hw
  have hle (a b : Po0Fiber (deltaObj.{u} 1)) (h : i.obj a ≤ i.obj b) : a = b := by
    have h' := (adjacent_le_iff w hw ((inclPo0Fiber _).obj a) ((inclPo0Fiber _).obj b)).1 h
    exact Discrete.ext (ULift.down_injective (le_antisymm h'.1 h'.2))
  have : i.Full := ⟨fun k ↦ ⟨eqToHom (hle _ _ (leOfHom k)), Subsingleton.elim _ _⟩⟩
  have : i.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  refine HigherAlgebra.Nerve.isIso_nerveMap i ⟨fun a b h ↦ hle _ _ (le_of_eq h), ?_⟩
  · rintro ⟨⟨a,b,h⟩,h'⟩
    have he : a = b := diagonal_of_proper hw h'
    subst b
    have h'' : w.lo ≤ a ∧ a ≤ w.hi := le_of_lt (show w < (⟨a,a,h⟩ : PoFiber n) from h')
    let c : Fin 2 := ⟨a.val - w.lo.val, by omega⟩
    refine ⟨Discrete.mk ⟨c⟩, Subtype.ext ?_⟩
    change PoFiber.mk (adjacentIndex w hw c) (adjacentIndex w hw c) _ = PoFiber.mk a a h
    have hc : adjacentIndex w hw c = a := Fin.ext (Nat.add_sub_of_le h''.1)
    simp only [hc]

private theorem deltaOp_eqToHom_val {a b : DeltaOp.{u}} (h : a = b)
    (k : Fin (b.len.down + 1)) : ((eqToHom h : a ⟶ b).down k).val = k.val := by
  subst b
  rfl

theorem adjacentIntervals_comp :
    (adjacentIntervals w hw).monotone.functor ⋙ jPoFiber n =
      jPoFiber (deltaObj.{u} 1) := by
  have h (a : PoFiber (deltaObj.{u} 1)) :
      (jPoFiber n).obj (adjacentIntervals w hw a) = (jPoFiber (deltaObj.{u} 1)).obj a := by
    change deltaObj (w.lo.val + a.hi.val - (w.lo.val + a.lo.val)) =
      deltaObj (a.hi.val - a.lo.val)
    rw [Nat.add_sub_add_left]
  refine CategoryTheory.Functor.ext h ?_
  intro a b f
  let H := jPoFiber (deltaObj.{u} 1)
  have eq {X Y : DeltaOp.{u}} {p q : X ⟶ Y}
      (e : ∀ k, (p.down k).val = (q.down k).val) : p = q := by
    obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    exact congrArg DeltaOpHom.mk (OrderHom.ext p q (funext fun k ↦ Fin.ext (e k)))
  apply eq
  intro k
  change w.lo.val + b.lo.val + k.val - (w.lo.val + a.lo.val) =
    ((eqToHom (h a)).down ((H.map f).down ((eqToHom (h b).symm).down k))).val
  rw [deltaOp_eqToHom_val]
  change w.lo.val + b.lo.val + k.val - (w.lo.val + a.lo.val) =
    b.lo.val + ((eqToHom (h b).symm).down k).val - a.lo.val
  rw [deltaOp_eqToHom_val]
  omega

/-- Restriction to a neighboring pair keeps the length map. -/
theorem adjacentIntervals_projection :
    nerveMap (adjacentIntervals w hw).monotone.functor ≫ nerveMap (jPoFiber n) =
      nerveMap (jPoFiber (deltaObj.{u} 1)) := by
  rw [nerveMap_comp_nerveMap, adjacentIntervals_comp]

private theorem adjacentIntervals_enriched
    (F : nerve (PoFiber n) ⟶ A.M0) (hp : F ≫ A.p0 = nerveMap (jPoFiber n))
    (hen : A.IsEnrichedFiberDiagram n F) :
    A.IsEnrichedFiberDiagram (deltaObj 1)
      (nerveMap (adjacentIntervals w hw).monotone.functor ≫ F) := by
  refine (A.isEnrichedFiberDiagram_one_iff _ (by
    rw [Category.assoc, hp, adjacentIntervals_projection])).2 ?_
  rw [← Category.assoc, nerveEdge_comp_nerveMap]
  exact hen.1 (adjacentIndex w hw 0) (adjacentIndex w hw 1) (adjacentIndex w hw 1)
    (Nat.add_le_add_left (by decide : 0 ≤ 1) _) le_rfl

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem adjacentIntervals_constant {K : SSet.{u}}
    (f : nerve (PoFiber n) ⊗ K ⟶ A.M0) (G₀ : A.M0 _⦋0⦌)
    (hf : nerveMap (inclPo0Fiber n) ▷ _ ≫ f = SSet.const G₀) :
    nerveMap (inclPo0Fiber (deltaObj 1)) ▷ K ≫
      nerveMap (adjacentIntervals w hw).monotone.functor ▷ K ≫ f = SSet.const G₀ := by
  let i : Po0Fiber (deltaObj 1) ⥤ Po0Fiber n :=
    Discrete.functor fun x ↦ Discrete.mk ⟨adjacentIndex w hw x.down⟩
  have h : nerveMap (inclPo0Fiber (deltaObj 1)) ≫
      nerveMap (adjacentIntervals w hw).monotone.functor =
      nerveMap i ≫ nerveMap (inclPo0Fiber n) := by
    apply nerve_hom_ext_of_vertices
    intro x
    rfl
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, hf, SSet.comp_const]

end Charts

/-! ### Families of enriched strings -/

open MonoidalClosed
open LeanFormalizations.Quasicategories
  (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint boundaryLastVertex)

/-- Forget the conditions on a fixed-endpoint string and retain its diagram. -/
abbrev stringDiagram (G₀ : A.M0 _⦋0⦌) (n : DeltaOp.{u}) :
    A.EnrichedStringFiber G₀ n ⟶ (ihom (nerve (PoFiber n))).obj A.M0 :=
  pullback.fst _ _ ≫ mapsOverInclusion _ _ _

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem mono_stringDiagram (G₀ : A.M0 _⦋0⦌) (n : DeltaOp.{u}) :
    Mono (A.stringDiagram G₀ n) := by
  constructor
  intro T f g h
  rw [stringDiagram, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem stringFamily_iff (G₀ : A.M0 _⦋0⦌) {K : SSet.{u}}
    (f : nerve (PoFiber n) ⊗ K ⟶ A.M0) :
    (∃ g : K ⟶ A.EnrichedStringFiber G₀ n, g ≫ A.stringDiagram G₀ n = curry f) ↔
      f ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n) ∧
      (∀ y : K _⦋0⦌, A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const y) ≫ f)) ∧
      nerveMap (inclPo0Fiber n) ▷ K ≫ f = SSet.const G₀ := by
  let M := mapsOverInclusion (nerveMap (jPoFiber n)) A.p0 (A.IsEnrichedFiberDiagram n)
  let i := nerveMap (inclPo0Fiber n)
  let pt := functionSpaceDiagramPoint (A.constFiber0Map G₀ n)
  let c : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hh : curry f ≫ (pre i).app A.M0 = c ≫ pt ↔ i ▷ K ≫ f = SSet.const G₀ := by
    rw [← uncurry_injective.eq_iff, uncurry_pre_app, uncurry_curry]
    dsimp only [c, pt]
    rw [uncurry_functionSpaceDiagramPoint, constFiber0Map, SSet.comp_const]
  constructor
  · rintro ⟨g, hg⟩
    have hg' : (g ≫ pullback.fst (M ≫ (pre i).app A.M0) pt) ≫ M = curry f :=
      (Category.assoc _ _ _).trans hg
    obtain ⟨h₁, h₂⟩ := (exists_comp_mapsOverInclusion_iff (Q := A.IsEnrichedFiberDiagram n)
      (a := nerveMap (jPoFiber n)) (p := A.p0) f).1 ⟨_, hg'⟩
    refine ⟨h₁, h₂, hh.1 ?_⟩
    rw [← hg', Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ pt) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨g, hg⟩ := (exists_comp_mapsOverInclusion_iff (Q := A.IsEnrichedFiberDiagram n)
      (a := nerveMap (jPoFiber n)) (p := A.p0) f).2 ⟨h₁, h₂⟩
    have h : g ≫ M ≫ (pre i).app A.M0 = c ≫ pt := by
      rw [← Category.assoc, show g ≫ M = _ from hg]
      exact hh.2 h₃
    exact ⟨pullback.lift g c h, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M) (pullback.lift_fst _ _ _)).trans hg)⟩

/-- The underlying interval diagram of a fixed-endpoint string. -/
def diagramOfString {G₀ : A.M0 _⦋0⦌} (x : (A.EnrichedStringFiber G₀ n) _⦋0⦌) :
    nerve (PoFiber n) ⟶ A.M0 :=
  (SSet.functionSpaceVertexEquiv _ _).symm ((A.stringDiagram G₀ n).app (op ⦋0⦌) x)

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem diagramOfString_app {G₀ : A.M0 _⦋0⦌} {K : SSet.{u}}
    (g : K ⟶ A.EnrichedStringFiber G₀ n) (x : K _⦋0⦌) :
    A.diagramOfString (g.app (op ⦋0⦌) x) =
      lift (𝟙 _) (SSet.const x) ≫ uncurry (g ≫ A.stringDiagram G₀ n) :=
  LocalEquivalences.functionSpaceVertexEquiv_symm_app (g ≫ A.stringDiagram G₀ n) x

private theorem fillAdjacent {m : ℕ} {G₀ : A.M0 _⦋0⦌}
    (f : nerve (PoFiber n) ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ A.M0)
    (hf : f ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber n))
    (hen : ∀ y, A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const y) ≫ f))
    (h₀ : nerveMap (inclPo0Fiber n) ▷ _ ≫ f = SSet.const G₀)
    (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
    (hfin : ∀ y : (A.EnrichedStringFiber G₀ (deltaObj 1)) _⦋0⦌,
      A.diagramOfString y = nerveMap (adjacentIntervals w hw).monotone.functor ≫
        lift (𝟙 _) (SSet.const (boundaryLastVertex m)) ≫ f → IsFinal _ y) :
    ∃ t : nerve (Set.Ici w) ⊗ Δ[m + 1] ⟶ A.M0,
      t ≫ A.p0 = fst _ _ ≫ nerveSubsetInclusion (Set.Ici w) ≫ nerveMap (jPoFiber n) ∧
      _ ◁ (boundary (m + 1)).ι ≫ t = nerveSubsetInclusion (Set.Ici w) ▷ _ ≫ f ∧
      nerveSubsetMap Set.Ioi_subset_Ici_self ▷ _ ≫ t = SSet.const G₀ := by
  let j := nerveMap (adjacentIntervals w hw).monotone.functor
  let g := j ▷ (∂Δ[m + 1] : SSet.{u}) ≫ f
  have hg : g ≫ A.p0 = fst _ _ ≫ nerveMap (jPoFiber (deltaObj 1)) := by
    dsimp only [g, j]
    rw [Category.assoc, hf, whiskerRight_fst_assoc, adjacentIntervals_projection]
  have hres (z : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 _) (SSet.const z) ≫ g = j ≫ lift (𝟙 _) (SSet.const z) ≫ f := by
    dsimp only [g]
    rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc j,
      comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨a, ha⟩ := (A.stringFamily_iff G₀ g).2
    ⟨hg, fun z ↦ by
      rw [hres]
      exact A.adjacentIntervals_enriched w hw _ (by
        rw [Category.assoc, hf, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) (hen z),
      A.adjacentIntervals_constant w hw f G₀ h₀⟩
  have hlast := hfin (a.app (op ⦋0⦌) (boundaryLastVertex m)) (by
    rw [diagramOfString_app, ha, uncurry_curry, hres])
  obtain ⟨b, hb⟩ := hlast m a rfl
  let l := uncurry (b ≫ A.stringDiagram G₀ (deltaObj 1))
  obtain ⟨hl, -, hl'⟩ := (A.stringFamily_iff G₀ l).1 ⟨b, (curry_uncurry _).symm⟩
  have hlb : _ ◁ (boundary (m + 1)).ι ≫ l = g := by
    dsimp only [l]
    rw [← uncurry_natural_left, ← Category.assoc, hb, ha, uncurry_curry]
  let e := nerveMap (adjacentIci w hw)
  let e₀ := nerveMap (adjacentIoi w hw)
  have : IsIso e := isIso_adjacentIci w hw
  have : IsIso e₀ := isIso_adjacentIoi w hw
  have hj : e ≫ nerveSubsetInclusion (Set.Ici w) = j := by
    apply nerve_hom_ext_of_vertices
    intro x
    rfl
  have h₀' : e₀ ≫ nerveSubsetMap Set.Ioi_subset_Ici_self =
      nerveMap (inclPo0Fiber (deltaObj 1)) ≫ e := by
    apply nerve_hom_ext_of_vertices
    intro x
    rfl
  refine ⟨inv e ▷ _ ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hl, whiskerRight_fst_assoc, ← adjacentIntervals_projection w hw]
    change fst _ _ ≫ inv e ≫ j ≫ _ = _
    rw [← hj, Category.assoc e, IsIso.inv_hom_id_assoc]
  · rw [whisker_exchange_assoc, hlb]
    dsimp only [g]
    rw [← comp_whiskerRight_assoc, ← hj, IsIso.inv_hom_id_assoc]
  · apply (cancel_epi (e₀ ▷ (Δ[m + 1] : SSet.{u}))).1
    rw [← comp_whiskerRight_assoc, h₀', ← comp_whiskerRight_assoc, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, hl', SSet.comp_const]

/-- A string is final in its fixed-endpoint fiber if each of its
adjacent length-one strings is final there. -/
theorem isFinal_enrichedStringFiber_of_adjacent {G₀ : A.M0 _⦋0⦌}
    (x : (A.EnrichedStringFiber G₀ n) _⦋0⦌)
    (h : ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
      (y : (A.EnrichedStringFiber G₀ (deltaObj 1)) _⦋0⦌),
      A.diagramOfString y = nerveMap (adjacentIntervals w hw).monotone.functor ≫
        A.diagramOfString x → IsFinal _ y) :
    IsFinal _ x := by
  intro m a ha
  let f := uncurry (a ≫ A.stringDiagram G₀ n)
  obtain ⟨hf, hen, h₀⟩ := (A.stringFamily_iff G₀ f).1 ⟨a, (curry_uncurry _).symm⟩
  have hlast : lift (𝟙 _) (SSet.const (boundaryLastVertex m)) ≫ f = A.diagramOfString x :=
    (A.diagramOfString_app a _).symm.trans (congrArg (A.diagramOfString) ha)
  obtain ⟨l, hl, hlb, hl₀⟩ := A.exists_filler_of_adjacent m.succ_pos f hf (hen _) G₀ h₀
    fun w hw ↦ A.fillAdjacent f hf hen h₀ w hw fun y hy ↦ h w hw y (by rwa [← hlast])
  have hen' (v : (Δ[m + 1] : SSet.{u}) _⦋0⦌) :
      A.IsEnrichedFiberDiagram n (lift (𝟙 _) (SSet.const v) ≫ l) := by
    let v' : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [boundary_obj_eq_univ 0 (m + 1) m.succ_pos]; trivial⟩
    have hev : lift (𝟙 (nerve (PoFiber n))) (SSet.const v) =
        lift (𝟙 _) (SSet.const v') ≫ _ ◁ (boundary (m + 1)).ι := by
      rw [CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
      rfl
    rw [hev, Category.assoc, hlb]
    exact hen v'
  obtain ⟨r, hr⟩ := (A.stringFamily_iff G₀ l).2 ⟨hl, hen', hl₀⟩
  have := A.mono_stringDiagram G₀ n
  refine ⟨r, (cancel_mono (A.stringDiagram G₀ n)).1 ?_⟩
  apply uncurry_injective
  rw [Category.assoc, hr, uncurry_natural_left, uncurry_curry]
  exact hlb

/-- Diagram of a vertex of the strict fiber of the endomorphism operad. -/
def strictStringDiagram (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (n : DeltaOp.{u}) (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌) :
    nerve (PoFiber n) ⟶ A.M0 :=
  A.diagramOfString ((A.strictFiberQGIso G₀ hG₀ n).hom.app (op ⦋0⦌) x)

/-- Pointwise criterion for a final object in any fiber of the
endomorphism operad, including length zero. -/
theorem isFinal_strictFiber_q_G_of_adjacent (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (n : DeltaOp.{u}) (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌)
    (h : ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
      (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌),
      A.strictStringDiagram G₀ hG₀ (deltaObj 1) y =
        nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x →
      IsFinal _ y) :
    IsFinal _ x := by
  let e := A.strictFiberQGIso G₀ hG₀ n
  let e₁ := A.strictFiberQGIso G₀ hG₀ (deltaObj 1)
  have hfin : IsFinal _ (e.hom.app (op ⦋0⦌) x) := by
    apply A.isFinal_enrichedStringFiber_of_adjacent
    intro w hw y hy
    have he : e₁.hom.app (op ⦋0⦌) (e₁.inv.app (op ⦋0⦌) y) = y :=
      ConcreteCategory.congr_hom (congr_app e₁.inv_hom_id _) _
    have h' := h w hw (e₁.inv.app (op ⦋0⦌) y)
      ((congrArg A.diagramOfString he).trans hy)
    have h'' := h'.map_iso e₁
    rwa [he] at h''
  have h' := hfin.map_iso e.symm
  have he : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (congr_app e.hom_inv_id _) _
  rwa [Iso.symm_hom, he] at h'

/-- A section of the endomorphism operad is final among sections if all
its adjacent degree-one restrictions are final in the degree-one fiber. -/
theorem isFinal_sectionSpace_q_G_of_adjacent (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (v : (overMappingSpace (Over.mk (𝟙 (nerve DeltaOp.{u}))) (Over.mk (A.q_G G₀ hG₀))) _⦋0⦌)
    (h : ∀ (n : DeltaOp.{u}) (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌),
      (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n))).app (op ⦋0⦌) x =
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 (nerve DeltaOp.{u})))
          (Over.mk (A.q_G G₀ hG₀)) v).left.app (op ⦋0⦌) (nerveVertex n) →
      ∀ (w : PoFiber n) (hw : w.hi.val = w.lo.val + 1)
        (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌),
        A.strictStringDiagram G₀ hG₀ (deltaObj 1) y =
          nerveMap (adjacentIntervals w hw).monotone.functor ≫ A.strictStringDiagram G₀ hG₀ n x →
        IsFinal _ y) :
    IsFinal _ v := by
  let q := A.q_G G₀ hG₀
  let s := overMappingSpaceVertexEquiv (Over.mk (𝟙 (nerve DeltaOp.{u}))) (Over.mk q) v
  have hs : s.left ≫ q = 𝟙 _ := Over.w s
  have hq := A.isCocartesianFibration_q_G G₀ hG₀
  have : InnerFibration q := innerFibration_of_isCocartesianFibration hq
  have := SSet.quasicategory_of_innerFibration q
  apply isFinal_sectionSpace_of_isRelativelyFinal
  intro b
  obtain ⟨n, rfl⟩ : ∃ n : DeltaOp.{u}, nerveVertex n = b := ⟨b.obj 0, ComposableArrows.ext₀ rfl⟩
  let z := s.left.app (op ⦋0⦌) (nerveVertex n)
  have hz : q.app (op ⦋0⦌) z = nerveVertex n :=
    ConcreteCategory.congr_hom (congr_app hs _) _
  let x := strictFiberVertex q z hz
  have hx := A.isFinal_strictFiber_q_G_of_adjacent G₀ hG₀ n x (h n x (strictFiberVertex_fst q z hz))
  have hrel := isRelativelyFinal_of_isFinal_strictFiber hq x hx
  exact (congrArg (IsRelativelyFinal q) (strictFiberVertex_fst q z hz)).mp hrel

end

end HigherAlgebra.BarrBeck.SimplicialMonoidAction

end

/-!
## The planar left-module cut as an approximation

Promote the cut to an isofibration by keeping a relabeling of the output.
Active operators lift by concatenation of the ordered input fibers. For unary
projections the ordinary lifts are unique, which yields a locally coCartesian
edge after pullback to the interval. The two unary fibers are isomorphic.
-/

section

open CategoryTheory SSet HigherToposTheory Opposite
open HigherAlgebra.Quasicategory

open scoped Simplicial

namespace HigherAlgebra.BarrBeck.CutReplacement

variable {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)

structure Relabel where
  src : A
  dst : B
  lab : dst ≅ F.obj src

instance : SmallCategory (Relabel F) where
  Hom x y := x.src ⟶ y.src
  id x := 𝟙 x.src
  comp {x y z} f g := (f : x.src ⟶ y.src) ≫ (g : y.src ⟶ z.src)
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

def includeObj (x : A) : Relabel F := ⟨x, F.obj x, Iso.refl _⟩

def incl : A ⥤ Relabel F where
  obj := includeObj F
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev proj : Relabel F ⥤ B where
  obj x := x.dst
  map {x y} f := x.lab.hom ≫ F.map (show x.src ⟶ y.src from f) ≫ y.lab.inv
  map_id x := by change x.lab.hom ≫ F.map (𝟙 _) ≫ x.lab.inv = _; simp
  map_comp {x y z} f g := by
    change x.lab.hom ≫ F.map ((f : x.src ⟶ y.src) ≫ (g : y.src ⟶ z.src)) ≫ z.lab.inv = _
    simp

theorem fac : incl F ⋙ proj F = F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  change 𝟙 _ ≫ F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  rfl

instance incl_equiv : (incl F).IsEquivalence where
  faithful := ⟨fun h ↦ h⟩
  full := ⟨fun f ↦ ⟨f, rfl⟩⟩
  essSurj := ⟨fun x ↦ ⟨x.src, ⟨⟨𝟙 x.src, 𝟙 x.src, Category.id_comp _, Category.id_comp _⟩⟩⟩⟩

theorem incl_nerve : SimplicialMap.IsCategoricalEquivalence (nerveMap (incl F)) :=
  isCategoricalEquivalence_nerveMap_of_isEquivalence _

theorem proj_nerve : categoricalFibrations (nerveMap (proj F)) := by
  apply categoricalFibrations_of_exists_isCocartesianLift
  intro M N f hf x hx
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hx' : (proj F).obj x = M := (nerveMap_app_mk₀_eq_iff).1 hx
  subst M
  let y : Relabel F := ⟨x.src, N, (asIso f).symm ≪≫ x.lab⟩
  let e : x ≅ y := ⟨𝟙 x.src, 𝟙 x.src, Category.id_comp _, Category.id_comp _⟩
  have he : (proj F).map e.hom = f := by
    change x.lab.hom ≫ F.map (𝟙 x.src) ≫ x.lab.inv ≫ f = f
    simp
  have hIso : IsIso (HomotopyCategory.homMk (nerve.edgeMk e.hom)) :=
    (isIso_homMk_nerve_iff _).2 (by rw [nerve.homEquiv_edgeMk]; exact e.isIso_hom)
  have : InnerFibration (nerveMap (proj F)) :=
    (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine ⟨_, nerve.edgeMk e.hom, edgeOver_nerveMap_iff.mpr ?_,
    @isCocartesianEdge_of_isIso_homMk _ _ _ _ _ _ _ _ _ hIso⟩
  rw [← he]
  exact IsHomLift.map _ _

private theorem lift_iff {x y : Relabel F} (g : (proj F).obj x ⟶ (proj F).obj y)
    (f : x ⟶ y) :
    (proj F).IsHomLift g f ↔ F.IsHomLift (x.lab.inv ≫ g ≫ y.lab.hom) (show x.src ⟶ y.src from f) := by
  constructor
  · intro h
    rw [IsHomLift.eq_of_isHomLift (proj F) g f]
    change F.IsHomLift (x.lab.inv ≫ (x.lab.hom ≫ F.map _ ≫ y.lab.inv) ≫ y.lab.hom) _
    simp
  · intro h
    have e := IsHomLift.eq_of_isHomLift F (x.lab.inv ≫ g ≫ y.lab.hom) (show x.src ⟶ y.src from f)
    have t : (proj F).map f = g := by
      change x.lab.hom ≫ F.map _ ≫ y.lab.inv = _
      rw [← e]
      simp
    rw [← t]
    exact IsHomLift.map _ _

theorem proj_cartesian {x y : Relabel F} (e : x ⟶ y)
    (he : F.IsStronglyCartesian (F.map (show x.src ⟶ y.src from e)) (show x.src ⟶ y.src from e)) :
    (proj F).IsStronglyCartesian ((proj F).map e) e := by
  have hl : (proj F).IsHomLift ((proj F).map e) e := IsHomLift.map _ _
  refine Functor.IsStronglyCartesian.mk ?_
  intro z g f hf
  have l := (lift_iff F _ f).mp hf
  change F.IsHomLift (z.lab.inv ≫ (g ≫ x.lab.hom ≫ F.map _ ≫ y.lab.inv) ≫ y.lab.hom) _ at l
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at l
  let k := z.lab.inv ≫ g ≫ x.lab.hom
  have : F.IsHomLift (k ≫ F.map (show x.src ⟶ y.src from e)) (show z.src ⟶ y.src from f) := by
    simpa only [k, Category.assoc] using l
  obtain ⟨a, ha, hu⟩ := he.universal_property' k (show z.src ⟶ y.src from f)
  refine ⟨a, ⟨(lift_iff F _ _).mpr ha.1, ha.2⟩, ?_⟩
  exact fun b hb ↦ hu b ⟨(lift_iff F _ _).mp hb.1, hb.2⟩

end HigherAlgebra.BarrBeck.CutReplacement
end
section

open CategoryTheory Limits SSet Opposite HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

namespace HigherAlgebra.BarrBeck.CutReplacement

private abbrev I := ULift.{u} (Fin 2)

private theorem edge_eq {A : Type u} [SmallCategory A] {x y : A} (e g : x ⟶ y)
    (h : ComposableArrows.mk₁ e = ComposableArrows.mk₁ g) : e = g := by
  have t : nerve.edgeMk e = nerve.edgeMk g := Edge.ext h
  rw [← nerve.homEquiv_edgeMk e, t, nerve.homEquiv_edgeMk]

private theorem strong {A : Type u} [SmallCategory A] (p : A ⥤ I.{u}) {x y : A}
    (e : x ⟶ y) (hy : p.obj y = ⟨1⟩)
    (he : ∀ {z : A} (g : x ⟶ z), p.obj z = ⟨1⟩ →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ e)
    (ht : ∀ {z : A} (g : y ⟶ z), ComposableArrows.mk₁ g = ComposableArrows.mk₁ (𝟙 y)) :
    p.IsStronglyCocartesian (p.map e) e where
  universal_property' {z} k g _ := by
    have hz : p.obj z = ⟨1⟩ := le_antisymm (show (p.obj z).down ≤ 1 from Fin.le_last _) (hy ▸ k.le)
    have t := he g hz
    obtain rfl : z = y := congrArg (fun s ↦ s.obj 1) t
    obtain rfl := edge_eq _ _ t
    refine ⟨𝟙 _, ⟨?_, Category.comp_id _⟩, fun u _ ↦ edge_eq _ _ (ht u)⟩
    rw [Subsingleton.elim k (𝟙 _)]
    infer_instance

private theorem uniqueAtTop {A B P : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory P]
    {l : P ⥤ A} {p : P ⥤ I.{u}} {F : A ⥤ B} {b : I.{u} ⥤ B}
    (sq : IsPullback (nerveMap l) (nerveMap p) (nerveMap F) (nerveMap b))
    {x y : P} (e : x ⟶ y) (hy : p.obj y = ⟨1⟩)
    (he : ∀ {z : A} (g : l.obj x ⟶ z),
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map (l.map e)) →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ (l.map e))
    {z : P} (g : x ⟶ z) (hz : p.obj z = ⟨1⟩) :
    ComposableArrows.mk₁ g = ComposableArrows.mk₁ e := by
  have h : (nerveMap p).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      (nerveMap p).app (op ⦋1⦌) (ComposableArrows.mk₁ e) := by
    rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
    exact ComposableArrows.ext₁ rfl (hz.trans hy.symm) (Subsingleton.elim _ _)
  refine Types.ext_of_isPullback (sq.app (op ⦋1⦌)) ?_ h
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
  apply he
  rw [← nerveMap_app_mk₁ F (l.map g), ← nerveMap_app_mk₁ F (l.map e), ← nerveMap_app_mk₁ l g,
    ← nerveMap_app_mk₁ l e]
  change ((nerveMap l ≫ nerveMap F).app (op ⦋1⦌)) (ComposableArrows.mk₁ g) =
    ((nerveMap l ≫ nerveMap F).app (op ⦋1⦌)) (ComposableArrows.mk₁ e)
  rw [sq.w]
  exact congrArg ((nerveMap b).app _) h

private theorem transfer_unique {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)
    {x y x' y' : A} {e : x ⟶ y} {e' : x' ⟶ y'}
    (h : ComposableArrows.mk₁ e' = ComposableArrows.mk₁ e)
    (he : ∀ {z : A} (g : x ⟶ z),
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map e) →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ e) :
    ∀ {z : A} (g : x' ⟶ z),
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map e') →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ e' := by
  obtain rfl : x' = x := congrArg (fun s ↦ s.obj 0) h
  obtain rfl : y' = y := congrArg (fun s ↦ s.obj 1) h
  obtain rfl := edge_eq _ _ h
  exact he

theorem local_of_unique {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)
    {x y : A} (e : x ⟶ y)
    (he : ∀ {z : A} (g : x ⟶ z),
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map e) →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ e)
    (ht : ∀ {z : A} (g : y ⟶ z),
      ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map (𝟙 y)) →
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ (𝟙 y)) :
    IsLocallyCocartesianEdge (nerveMap F) (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ e)) := by
  let b : I.{u} ⥤ B := Monotone.functor (f := ULift.down) (fun _ _ h ↦ h) ⋙
    ComposableArrows.mk₁ (F.map e)
  let i : (⟨0⟩ : I.{u}) ⟶ ⟨1⟩ := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  have hi : b.map i = F.map e := rfl
  let P := pullback F.toCatHom b.toCatHom
  let l : P ⥤ A := (pullback.fst F.toCatHom b.toCatHom).toFunctor
  let p : P ⥤ I.{u} := (pullback.snd F.toCatHom b.toCatHom).toFunctor
  have sq : IsPullback (nerveMap l) (nerveMap p) (nerveMap F) (nerveMap b) :=
    (IsPullback.of_hasPullback F.toCatHom b.toCatHom).map nerveFunctor
  obtain ⟨a, ha, hb⟩ := Types.exists_of_isPullback (sq.app (op ⦋1⦌))
    (ComposableArrows.mk₁ e) (ComposableArrows.mk₁ i)
    ((nerveMap_app_mk₁ F e).trans ((congrArg ComposableArrows.mk₁ hi.symm).trans
      (nerveMap_app_mk₁ b i).symm))
  obtain ⟨u, v, f, rfl⟩ := ComposableArrows.mk₁_surjective a
  have hf : ComposableArrows.mk₁ (l.map f) = ComposableArrows.mk₁ e :=
    (nerveMap_app_mk₁ l f).symm.trans ha
  have hv : p.obj v = ⟨1⟩ := congrArg (fun s ↦ s.obj 1) ((nerveMap_app_mk₁ p f).symm.trans hb)
  have hh : ComposableArrows.mk₁ (l.map (𝟙 v)) = ComposableArrows.mk₁ (𝟙 y) := by
    rw [l.map_id]
    exact congrArg (fun t : A ↦ ComposableArrows.mk₁ (𝟙 t)) (congrArg (fun s ↦ s.obj 1) hf)
  have hstrong := strong p f hv (uniqueAtTop sq f hv (transfer_unique F hf he))
    (fun g ↦ uniqueAtTop sq (𝟙 v) hv (transfer_unique F hh ht) g
      (le_antisymm (Fin.le_last _) (hv ▸ (p.map g).le)))
  have h := (isLocallyCocartesianEdge_iff_of_isPullback sq _).1
    (isCocartesianEdge_nerveMap p f).isLocallyCocartesianEdge
  erw [SSet.yonedaEquiv_symm_comp, nerveMap_app_mk₁, hf] at h
  exact h

end HigherAlgebra.BarrBeck.CutReplacement
end
section

open CategoryTheory

namespace HigherAlgebra.BarrBeck
noncomputable section

namespace CutActive

private abbrev ar (x : LMPlanar.{u}) := (cutLM.obj x).base.arity
private abbrev n (x : LMPlanar.{u}) := x.simplex.len.down
private abbrev elt (X : LMObj.{u}) := ULift.{u} (Fin X.base.arity)
private abbrev inputs {X Y : LMObj.{u}} (α : X ⟶ Y) : elt Y → List (elt X) := α.1.1.2

variable {x y z : LMPlanar.{u}} {X Y Z : LMObj.{u}}

private theorem ext_lists {α β : X ⟶ Y} (h : ∀ j, inputs α j = inputs β j) : α = β := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext h)))
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => exact α.1.1.1.map_point.trans β.1.1.1.map_point.symm
  | some i =>
    have e (j) : α.1.1.1.toFun (some i) = some j ↔ β.1.1.1.toFun (some i) = some j :=
      (α.1.2.2 j i).symm.trans ((show i ∈ inputs α j ↔ i ∈ inputs β j from by rw [h j]).trans (β.1.2.2 j i))
    cases he : α.1.1.1.toFun (some i) with
    | some j => exact ((e j).1 he).symm
    | none =>
      cases hd : β.1.1.1.toFun (some i) with
      | none => rfl
      | some j => exact he.symm.trans ((e j).2 hd)

private theorem n_le (x : LMPlanar.{u}) : n x ≤ ar x := by
  obtain ⟨b,m⟩ := x
  cases b
  · exact le_rfl
  · exact Nat.le_succ _

private def before (x : LMPlanar.{u}) (j : Fin (n x)) : elt (cutLM.obj x) :=
  ⟨⟨j.val, lt_of_lt_of_le j.isLt (n_le x)⟩⟩

private theorem ar_mod (h : x.isMod = true) : ar x = n x + 1 := by
  obtain ⟨b,m⟩ := x
  cases b <;> first | rfl | contradiction

private theorem ar_alg (h : x.isMod ≠ true) : ar x = n x := by
  obtain ⟨b,m⟩ := x
  cases b <;> first | rfl | contradiction

private def finalSlot (x : LMPlanar.{u}) (h : x.isMod = true) : elt (cutLM.obj x) :=
  ⟨⟨n x, by change n x < ar x; rw [ar_mod h]; omega⟩⟩

private theorem color (i : elt (cutLM.obj x)) :
    (cutLM.obj x).isModule i = true ↔ i.down.val = n x := by
  obtain ⟨b,m⟩ := x
  cases b
  · exact iff_of_false (fun h ↦ by cases h) (Nat.ne_of_lt i.down.isLt)
  · exact decide_eq_true_iff

private theorem cut_before (f : y ⟶ x) (j : Fin (n x)) :
    inputs (cutLM.map f) (before x j) =
      finRangeIco (ar y) (f.hom.down j.castSucc).val (f.hom.down j.succ).val
        (le_trans (Nat.lt_succ_iff.mp (f.hom.down j.succ).isLt) (n_le y)) := by
  obtain ⟨a,l⟩ := y
  obtain ⟨b,m⟩ := x
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion (f.colorLe.down rfl)
  · rfl
  · change cutLMList f _ = _
    dsimp only [cutLMList, before]
    erw [dite_eq_left j.isLt]
    rfl

private theorem cut_final (f : y ⟶ x) (h : x.isMod = true) :
    inputs (cutLM.map f) (finalSlot x h) =
      finRangeIco (ar y) (f.hom.down (Fin.last (n x))).val (ar y) le_rfl := by
  obtain ⟨a,l⟩ := y
  obtain ⟨b,m⟩ := x
  cases b
  · contradiction
  cases a
  · exact Bool.noConfusion (f.colorLe.down rfl)
  · change cutLMList f _ = _
    dsimp only [cutLMList, finalSlot]
    erw [dite_eq_right (lt_irrefl m.len.down)]
    rfl

private def pref (α : X ⟶ cutLM.obj x) (i : Fin (n x + 1)) : List (elt X) :=
  (finRangeIco (ar x) 0 i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) (n_le x))).flatMap (inputs α)

private def word (α : X ⟶ cutLM.obj x) : List (elt X) :=
  (finRangeIco (ar x) 0 (ar x) le_rfl).flatMap (inputs α)

private theorem pref_zero (α : X ⟶ cutLM.obj x) : pref α 0 = [] := by
  erw [pref, finRangeIco_self]
  rfl

private theorem pref_step (α : X ⟶ cutLM.obj x) (j : Fin (n x)) :
    pref α j.succ = pref α j.castSucc ++ inputs α (before x j) := by
  have h := lt_of_lt_of_le j.isLt (n_le x)
  unfold pref
  erw [← finRangeIco_append _ 0 j.val _ (Nat.zero_le _) (Nat.le_succ _) h,
    finRangeIco_singleton _ _ h, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem word_mod (α : X ⟶ cutLM.obj x) (h : x.isMod = true) :
    word α = pref α (Fin.last (n x)) ++ inputs α (finalSlot x h) := by
  unfold word pref
  have hl : n x < ar x := by rw [ar_mod h]; omega
  rw [← finRangeIco_append _ 0 (n x) _ (Nat.zero_le _) hl.le le_rfl, List.flatMap_append]
  have e : finRangeIco.{u} (ar x) (n x) (ar x) le_rfl = [finalSlot x h] := by
    exact (show ∀ (b) (hb : b ≤ ar x), b = n x + 1 →
        finRangeIco.{u} (ar x) (n x) b hb = [finalSlot x h] from
      fun _ _ h ↦ by subst_vars; exact finRangeIco_singleton _ _ hl) _ _ (ar_mod h)
  rw [e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem word_alg (α : X ⟶ cutLM.obj x) (h : x.isMod ≠ true) :
    word α = pref α (Fin.last (n x)) := by
  unfold word pref
  congr 2
  exact ar_alg h

private theorem word_comp (β : Y ⟶ X) (α : X ⟶ cutLM.obj x) :
    word (β ≫ α) = (word α).flatMap (inputs β) := by
  unfold word
  rw [List.flatMap_assoc]
  rfl

private theorem pref_extend (α : X ⟶ cutLM.obj x) {i j : Fin (n x + 1)} (h : i ≤ j) :
    ∃ l, pref α j = pref α i ++ l := by
  have hj := le_trans (Nat.lt_succ_iff.mp j.isLt) (n_le x)
  unfold pref
  rw [← finRangeIco_append _ 0 i.val _ (Nat.zero_le _) h hj, List.flatMap_append]
  exact ⟨_,rfl⟩

private theorem pref_word (α : X ⟶ cutLM.obj x) (i : Fin (n x + 1)) :
    ∃ l, word α = pref α i ++ l := by
  unfold word pref
  rw [← finRangeIco_append _ 0 i.val _ (Nat.zero_le _)
    (le_trans (Nat.lt_succ_iff.mp i.isLt) (n_le x)) le_rfl, List.flatMap_append]
  exact ⟨_,rfl⟩

private def start (f : y ⟶ x) := (f.hom.down 0).val
private def stop (f : y ⟶ x) :=
  if x.isMod then ar y else (f.hom.down (Fin.last (n x))).val

private theorem bound (f : y ⟶ x) (i : Fin (n x + 1)) :
    (f.hom.down i).val ≤ n y := Nat.lt_succ_iff.mp (f.hom.down i).isLt

private theorem stop_le (f : y ⟶ x) : stop f ≤ ar y := by
  unfold stop
  split_ifs
  · exact le_rfl
  · exact le_trans (bound f _) (n_le y)

private theorem pref_cut (f : y ⟶ x) (i : Fin (n x + 1)) :
    pref (cutLM.map f) i =
      finRangeIco (ar y) (start f) (f.hom.down i).val (le_trans (bound f i) (n_le y)) := by
  induction i using Fin.induction with
  | zero =>
    rw [pref_zero]
    exact (finRangeIco_self _ _ _).symm
  | succ j ih =>
    rw [pref_step, cut_before, ih]
    exact finRangeIco_append _ _ _ _ (f.hom.down.monotone (Fin.zero_le _))
      (f.hom.down.monotone (Fin.castSucc_le_succ _)) _

private theorem word_cut (f : y ⟶ x) :
    word (cutLM.map f) = finRangeIco (ar y) (start f) (stop f) (stop_le f) := by
  by_cases h : x.isMod = true
  · rw [word_mod _ h, pref_cut, cut_final]
    erw [finRangeIco_append _ _ _ _ (f.hom.down.monotone (Fin.zero_le (Fin.last (n x))))
      (le_trans (bound f _) (n_le y)) _]
    congr 1
    exact (ite_eq_left h).symm
  · rw [word_alg _ h, pref_cut]
    congr 1
    exact (ite_eq_right h).symm

private theorem ext_planar {f g : y ⟶ x} (h : cutLM.map f = cutLM.map g)
    (he : start f = start g) : f = g := by
  have hd : f.hom.down = g.hom.down := by
    ext i
    have hv := congrArg List.length (congrArg (fun α ↦ pref α i) h)
    rw [pref_cut, pref_cut, length_finRangeIco, length_finRangeIco] at hv
    have h1 : start f ≤ (f.hom.down i).val := f.hom.down.monotone (Fin.zero_le i)
    have h2 : start g ≤ (g.hom.down i).val := g.hom.down.monotone (Fin.zero_le i)
    omega
  rcases f with ⟨⟨h⟩,⟨f⟩⟩
  rcases g with ⟨⟨h'⟩,⟨g⟩⟩
  change f = g at hd
  subst g
  rfl

private theorem planar_of_word (α : cutLM.obj y ⟶ cutLM.obj x) {a b : ℕ}
    (hle : a ≤ b) (hb : b ≤ ar y)
    (hc : x.isMod = true → y.isMod = true)
    (ht : x.isMod = true → b = ar y) (ha : x.isMod ≠ true → b ≤ n y)
    (hw : word α = finRangeIco (ar y) a b hb) :
    ∃ f : y ⟶ x, start f = a ∧ cutLM.map f = α := by
  have hl : a + (word α).length = b := by rw [hw, length_finRangeIco]; omega
  have hm {i j : Fin (n x+1)} (h : i ≤ j) : (pref α i).length ≤ (pref α j).length := by
    obtain ⟨l,e⟩ := pref_extend α h
    rw [e, List.length_append]
    omega
  have hlast : a + (pref α (Fin.last (n x))).length ≤ n y := by
    by_cases h : x.isMod = true
    · obtain ⟨l,t,he,-⟩ := α.2.2 (finalSlot x h) ((color _).2 rfl)
      change inputs α _ = _ at he
      rw [word_mod _ h, he, List.length_append, List.length_append, List.length_singleton] at hl
      have := (ht h).trans (ar_mod (hc h))
      omega
    · rw [word_alg _ h] at hl
      exact hl.le.trans (ha h)
  let f : y ⟶ x := ⟨⟨hc⟩,⟨⟨fun i ↦ ⟨a + (pref α i).length, Nat.lt_succ_of_le
    ((Nat.add_le_add_left (hm (Fin.le_last i)) a).trans hlast)⟩,
      fun _ _ e ↦ Nat.add_le_add_left (hm e) a⟩⟩⟩
  have hf : start f = a := by
    change a + (pref α 0).length = a
    rw [pref_zero]; rfl
  have hs : stop f = b := by
    unfold stop
    split_ifs with h
    · exact (ht h).symm
    · rw [word_alg _ h] at hl
      exact hl
  have hw' : word (cutLM.map f) = word α := by
    rw [word_cut,hw,hf]
    congr 1
  have hpre (i : Fin (n x+1)) : pref (cutLM.map f) i = pref α i := by
    obtain ⟨l,he⟩ := pref_word (cutLM.map f) i
    obtain ⟨l',he'⟩ := pref_word α i
    rw [hw',he'] at he
    have hlen : (pref (cutLM.map f) i).length = (pref α i).length := by
      rw [pref_cut, length_finRangeIco, hf]
      exact Nat.add_sub_cancel_left a _
    have e := congrArg (List.take (pref α i).length) he
    rw [List.take_left, ← hlen, List.take_left] at e
    exact e.symm
  refine ⟨f,hf,ext_lists fun j ↦ ?_⟩
  by_cases hj : j.down.val < n x
  · let k : Fin (n x) := ⟨_,hj⟩
    have e := hpre k.succ
    rw [pref_step, pref_step, hpre] at e
    exact List.append_cancel_left e
  · have ht : j.down.val < ar x := j.down.isLt
    have h : x.isMod = true := by by_contra hh; rw [ar_alg hh] at ht; contradiction
    have hj' : j = finalSlot x h := ULift.ext (Fin.ext (by
      change j.down.val = n x
      rw [ar_mod h] at ht
      omega))
    subst j
    rw [word_mod _ h, word_mod _ h, hpre] at hw'
    exact List.append_cancel_left hw'

private theorem strongly {e : z ⟶ x} (h : z.isMod = x.isMod) (ha : start e = 0)
    (hb : stop e = ar z) : cutLM.IsStronglyCartesian (cutLM.map e) e where
  toIsHomLift := .map e
  universal_property' := by
    intro y β ψ hψ
    have heq := @IsHomLift.eq_of_isHomLift _ _ _ _ cutLM y x _ ψ hψ
    have hw : word β = word (cutLM.map ψ) := by
      rw [← heq, word_comp, word_cut, ha]
      unfold word
      congr 2
      exact hb.symm
    have hle : start ψ ≤ stop ψ := by
      unfold stop
      split_ifs
      · exact (bound ψ 0).trans (n_le _)
      · exact ψ.hom.down.monotone (Fin.zero_le _)
    obtain ⟨f,hf,hmap⟩ := planar_of_word β hle (stop_le ψ)
      (fun hz ↦ ψ.colorLe.down (h ▸ hz)) (fun hz ↦ ite_eq_left (h ▸ hz : x.isMod = true))
      (fun hz ↦ by unfold stop; rw [ite_eq_right (h ▸ hz : x.isMod ≠ true)]; exact bound _ _)
      (hw.trans (word_cut ψ))
    have hs (g : y ⟶ z) : start (g ≫ e) = start g := by
      change (g.hom.down (e.hom.down 0)).val = _
      rw [show e.hom.down 0 = 0 from Fin.ext ha]; rfl
    refine ⟨f, ⟨?_, ext_planar ?_ ((hs f).trans hf)⟩, fun g hg ↦ ?_⟩
    · rw [← hmap]
      exact .map f
    · rw [Functor.map_comp, hmap, heq]
    · refine ext_planar ?_ ?_
      · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ cutLM y z β g hg.1).symm.trans hmap.symm
      · rw [← hs g, hg.2, hf]

private theorem pref_colors (α : Y ⟶ cutLM.obj x) (j : elt Y)
    (hj : j ∈ pref α (Fin.last (n x))) : Y.isModule j = false := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hj
  have hi' : i.down.val < n x := ((mem_finRangeIco _ i).1 hi).2
  cases h : Y.isModule j with
  | false => rfl
  | true => exact (hi'.ne ((color i).1 (α.2.1 _ _ h ((α.1.2.2 _ _).1 hm)))).elim

private theorem word_color (α : Y ⟶ cutLM.obj x) :
    ∃ z : LMPlanar.{u}, z.isMod = x.isMod ∧ ar z = (word α).length ∧
      ∀ (i : ℕ) (hi : i < (word α).length), Y.isModule (word α)[i] = true ↔ i = n z := by
  by_cases hx : x.isMod = true
  · obtain ⟨l,t,ht,hl,hc⟩ := α.2.2 (finalSlot x hx) ((color _).2 rfl)
    change inputs α _ = _ at ht
    let v := pref α (Fin.last (n x)) ++ l
    have hv : ∀ j ∈ v, Y.isModule j = false := by
      intro j hj
      exact (List.mem_append.1 hj).elim (pref_colors α j) (hl j)
    have h : word α = v ++ [t] := by rw [word_mod α hx, ht, ← List.append_assoc]
    refine ⟨⟨true,deltaObj v.length⟩, hx.symm, ?_, ?_⟩
    · change v.length+1 = _
      simp [h]
    · rw [h]
      intro i hi
      change _ ↔ i = v.length
      by_cases hlt : i < v.length
      · rw [List.getElem_append_left hlt, hv _ (List.getElem_mem _)]
        exact iff_of_false (fun h ↦ by cases h) hlt.ne
      rw [List.length_append,List.length_singleton] at hi
      have hi' : i = v.length := by omega
      subst i
      simpa using hc
  · refine ⟨⟨false,deltaObj (word α).length⟩, (Bool.eq_false_iff.mpr hx).symm, rfl, ?_⟩
    intro i hi
    have h : (word α)[i] ∈ pref α (Fin.last (n x)) := by
      rw [← word_alg α hx]
      exact List.getElem_mem hi
    rw [pref_colors α _ h]
    exact iff_of_false (fun h ↦ by cases h) hi.ne

private theorem enumeration (α : Y ⟶ cutLM.obj x)
    (hα : ∀ j, α.1.1.1.toFun (some j) ≠ none) :
    Function.Bijective (word α).get := by
  have hd : (word α).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun j _ ↦ α.1.2.1 j, ?_⟩
    exact (nodup_finRangeIco _ _ _ _).imp fun {i j} hne k hi hj ↦
      hne (Option.some.inj (((α.1.2.2 _ _).1 hi).symm.trans ((α.1.2.2 _ _).1 hj)))
  refine ⟨fun i j h ↦ hd.get_inj_iff.mp h, fun i ↦ ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, α.1.1.1.toFun (some i) = some j := by
    cases h : α.1.1.1.toFun (some i) with
    | none => exact (hα i h).elim
    | some j => exact ⟨_,rfl⟩
  apply List.mem_iff_get.mp
  exact List.mem_flatMap.mpr ⟨j, (mem_finRangeIco _ j).2 ⟨Nat.zero_le _, j.down.isLt⟩,
    (α.1.2.2 _ _).2 hj⟩

private def relabel (e : elt X ≃ elt Y) (hc : ∀ i, X.isModule i = Y.isModule (e i)) : X ⟶ Y :=
  ⟨⟨(⟨Option.map e,rfl⟩,fun j ↦ [e.symm j]),
    fun j ↦ List.nodup_singleton _, fun j i ↦ by
      change i ∈ [e.symm j] ↔ some (e i) = some j
      rw [List.mem_singleton, Option.some.injEq, Equiv.eq_symm_apply]⟩,
    fun i j hi h ↦ Option.some.inj (show some (e i) = some j from h) ▸ (hc i).symm.trans hi,
    fun j hj ↦ ⟨[],e.symm j,rfl,(fun _ h ↦ by cases h), by rw [hc,e.apply_symm_apply,hj]⟩⟩

private def relabelIso (e : elt X ≃ elt Y) (hc : ∀ i, X.isModule i = Y.isModule (e i)) :
    X ≅ Y where
  hom := relabel e hc
  inv := relabel e.symm fun i ↦ by rw [hc,e.apply_symm_apply]
  hom_inv_id := ext_lists fun j ↦ by
    change [e j].flatMap (fun i ↦ [e.symm i]) = [j]
    simp
  inv_hom_id := ext_lists fun j ↦ by
    change [e.symm j].flatMap (fun i ↦ [e i]) = [j]
    simp

private theorem reindexed_word (α : Y ⟶ cutLM.obj x) (hα : ∀ j, α.1.1.1.toFun (some j) ≠ none) :
    ∃ (z : LMPlanar.{u}) (i : Y ≅ cutLM.obj z),
      z.isMod = x.isMod ∧ word (i.inv ≫ α) = finRangeIco (ar z) 0 (ar z) le_rfl := by
  obtain ⟨z,hz,hs,hc⟩ := word_color α
  let e : elt (cutLM.obj z) ≃ elt Y :=
    (Equiv.ulift.trans (finCongr hs)).trans (Equiv.ofBijective _ (enumeration α hα))
  have hget (k : Fin (word α).length) :
      e ⟨⟨k.val, by change k.val < ar z; rw [hs]; exact k.isLt⟩⟩ = (word α).get k := rfl
  have he (i) : (cutLM.obj z).isModule i = Y.isModule (e i) := by
    apply Bool.eq_iff_iff.mpr
    exact (color i).trans (hc i.down.val (lt_of_lt_of_eq i.down.isLt hs)).symm
  refine ⟨z,(relabelIso e he).symm,hz,?_⟩
  rw [word_comp]
  change (word α).flatMap (fun j ↦ [e.symm j]) = _
  have hm {A B : Type u} (l : List A) (g : A → B) :
      l.flatMap (fun j ↦ [g j]) = l.map g := by
    induction l <;> simp_all only [List.flatMap_cons, List.singleton_append,
      List.flatMap_nil, List.map_cons, List.map_nil]
  rw [hm]
  apply List.ext_getElem
  · rw [List.length_map, length_finRangeIco, Nat.sub_zero, hs]
  · intro k hk hk'
    have h : k < (word α).length := by simpa using hk
    rw [List.getElem_map]
    have hx := e.symm_apply_eq.mpr (hget ⟨k,h⟩).symm
    change e.symm ((word α).get ⟨k,h⟩) = _
    rw [hx]
    apply ULift.ext
    apply Fin.ext
    rw [getElem_finRangeIco, Nat.zero_add]

end CutActive

open CutActive in
/-- An active operation with planar target lifts through the left-module cut
functor after ordering its inputs. The lift is strongly Cartesian. -/
theorem exists_cutLM_lift_active {x : LMPlanar.{u}} {Y : LMObj.{u}}
    (α : Y ⟶ cutLM.obj x) (hα : ∀ j, α.1.1.1.toFun (some j) ≠ none) :
    ∃ (z : LMPlanar.{u}) (i : Y ≅ cutLM.obj z) (e : z ⟶ x),
      i.hom ≫ cutLM.map e = α ∧ cutLM.IsStronglyCartesian (cutLM.map e) e := by
  obtain ⟨z,i,hz,hw⟩ := reindexed_word α hα
  obtain ⟨e,ha,he⟩ := planar_of_word (i.inv ≫ α) (Nat.zero_le (ar z)) le_rfl
    (fun h ↦ hz.trans h) (fun _ ↦ rfl)
    (fun h ↦ (ar_alg (fun e ↦ h (hz.symm.trans e))).le) hw
  refine ⟨z,i,e,by rw [he,Iso.hom_inv_id_assoc],strongly hz ha ?_⟩
  rw [← he, word_cut, ha] at hw
  have h := congrArg List.length hw
  rwa [length_finRangeIco, length_finRangeIco, Nat.sub_zero, Nat.sub_zero] at h

open CategoryTheory HigherAlgebra.Quasicategory Limits SSet Opposite
open scoped Simplicial

namespace CutUnary
open CutActive

private abbrev F := cutLM.{u} ⋙ lmForget
private abbrev one := FinitePointed.obj.{u} 1
private def unary (b : Bool) : LMPlanar.{u} :=
  ⟨b, deltaObj (if b then 0 else 1)⟩

variable {x y z : LMPlanar.{u}} {X Y : LMObj.{u}}

private theorem cut_unary (b : Bool) : cutLM.{u}.obj (unary b) = objColor b := by
  cases b
  · rfl
  · apply congrArg (LMObj.mk (FinitePointed.obj 1))
    funext i
    exact decide_eq_true (congrArg Fin.val (Fin.eq_zero i.down))

private theorem unary_of_one (h : ar x = 1) : x = unary x.isMod := by
  obtain ⟨b,⟨⟨l⟩⟩⟩ := x
  cases b
  · change l = 1 at h
    subst l; rfl
  · change l+1 = 1 at h
    obtain rfl : l = 0 := by omega
    rfl

private theorem unary_color (hx : ar x = 1) (j : elt (cutLM.obj x)) :
    (cutLM.obj x).isModule j = x.isMod := by
  apply Bool.eq_iff_iff.mpr
  rw [color]
  have := j.down.isLt
  change j.down.val < ar x at this
  by_cases h : x.isMod = true
  · rw [ar_mod h] at this hx
    exact iff_of_true (by omega) h
  · exact iff_of_false (by rw [ar_alg h] at this; exact this.ne) h

private theorem elem_one (h : X.base.arity = 1) (i j : elt X) : i = j :=
  ULift.ext (Fin.ext (by have := i.down.isLt; have := j.down.isLt; omega))

private theorem proj_list {i : elt X} {f : X ⟶ Y}
    (h : ComposableArrows.mk₁ (lmForget.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ X.base i)) (j : elt Y) :
    inputs f j = [i] := by
  have hY : Y.base.arity = 1 := congrArg (fun g ↦ (g.obj 1).arity) h
  obtain ⟨⟨m⟩,c⟩ := Y
  change m = 1 at hY
  subst m
  have hf : f.1.1.1 = FinitePointed.ρ X.base i := mk₁_injective h
  have hi : FinitePointed.IsInert f.1.1.1 := hf.symm ▸ FinitePointed.isInert_ρ X.base i
  refine (assoc_list_eq_singleton_of_inert f.1 hi j).trans ?_
  congr 1
  apply inertPreimage_eq hi
  rw [hf]
  exact (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 X.base) i j (some i)).2 rfl

private theorem proj_color {i : elt X} {f : X ⟶ Y}
    (h : ComposableArrows.mk₁ (lmForget.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ X.base i)) (j : elt Y) :
    X.isModule i = Y.isModule j := by
  have he := proj_list h j
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun hi ↦ f.2.1 i j hi ((f.1.2.2 j i).1 (show i ∈ inputs f j from by rw [he];exact List.mem_singleton_self _)),
    fun hj ↦ ?_⟩
  obtain ⟨l,t,hf,_,ht⟩ := f.2.2 _ hj
  change inputs f _ = _ at hf
  have hi : t ∈ [i] := he ▸ hf.symm ▸ List.mem_append_right _ (List.mem_singleton_self _)
  exact List.mem_singleton.mp hi ▸ ht

private theorem id_one (h : X.base.arity = 1) (i : elt X) :
    ComposableArrows.mk₁ (𝟙 X.base) = ComposableArrows.mk₁ (FinitePointed.ρ X.base i) := by
  obtain ⟨⟨m⟩,c⟩ := X
  change m = 1 at h
  subst m
  congr 1
  apply Pointed.Hom.ext
  funext j
  cases j with
  | none => rfl
  | some j =>
    have hi : j = i := Subsingleton.elim _ _
    subst j
    exact ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 _) i i (some i)).2 rfl).symm

private theorem lm_identity {f : X ⟶ Y} (hx : X.base.arity = 1)
    (hf : ComposableArrows.mk₁ (lmForget.map f) = ComposableArrows.mk₁ (𝟙 X.base)) :
    ∃ h : X = Y, f = eqToHom h := by
  let i : elt X := ⟨⟨0, by rw [hx]; omega⟩⟩
  have h := hf.trans (id_one hx i)
  obtain ⟨M,c⟩ := X
  obtain ⟨N,d⟩ := Y
  obtain rfl : M = N := congrArg (fun g ↦ g.obj 1) hf.symm
  obtain rfl : c = d := funext fun j ↦ (congrArg c (elem_one hx j i)).trans (proj_color h j)
  refine ⟨rfl,ext_lists fun j ↦ (proj_list h j).trans ?_⟩
  change [i] = [j]
  exact congrArg (fun k ↦ [k]) (elem_one hx i j)

private theorem ar_unary (b : Bool) : ar (unary.{u} b) = 1 := by
  cases b <;> rfl

private theorem word_proj {i : elt X} {f : X ⟶ cutLM.obj y}
    (h : ComposableArrows.mk₁ (lmForget.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ X.base i)) : word f = [i] := by
  have hy : ar y = 1 := congrArg (fun g ↦ (g.obj 1).arity) h
  have hj : 0 < ar y := by omega
  have hs : finRangeIco.{u} (ar y) 0 (ar y) le_rfl = [⟨⟨0,hj⟩⟩] := by
    exact (show ∀ (b) (hb : b ≤ ar y), b = 1 →
      finRangeIco.{u} (ar y) 0 b hb = [⟨⟨0,hj⟩⟩] from
      fun _ _ e ↦ by subst_vars; exact finRangeIco_singleton _ _ hj) _ _ hy
  unfold word
  rw [hs,List.flatMap_cons,List.flatMap_nil,List.append_nil,proj_list h]

private theorem target_proj {i : elt X} {f : X ⟶ cutLM.obj y}
    (h : ComposableArrows.mk₁ (lmForget.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ X.base i)) : y = unary (X.isModule i) := by
  have hy : ar y = 1 := congrArg (fun g ↦ (g.obj 1).arity) h
  let j : elt (cutLM.obj y) := ⟨⟨0,by change 0 < ar y; omega⟩⟩
  rw [proj_color h j, unary_color hy, unary_of_one hy]
  rfl

private theorem start_proj {i : elt (cutLM.obj x)} {f : x ⟶ y}
    (h : ComposableArrows.mk₁ (F.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj x) i)) : start f = i.down.val := by
  have hw := word_proj (f := cutLM.map f) (i := i) h
  rw [word_cut] at hw
  have hm := (mem_finRangeIco (stop_le f) i (a := start f)).mp
    (by rw [hw]; exact List.mem_singleton_self _)
  have hl := congrArg List.length hw
  rw [length_finRangeIco,List.length_singleton] at hl
  omega

private theorem uniqueness {i : elt (cutLM.obj x)} {f : x ⟶ y} {g : x ⟶ z}
    (hf : ComposableArrows.mk₁ (F.map f) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj x) i))
    (hg : ComposableArrows.mk₁ (F.map g) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj x) i)) :
    ComposableArrows.mk₁ g = ComposableArrows.mk₁ f := by
  obtain rfl : z = y := (target_proj (f := cutLM.map g) (i := i) hg).trans
    (target_proj (f := cutLM.map f) (i := i) hf).symm
  have e := ext_lists (α := cutLM.map g) (β := cutLM.map f) fun j ↦
    (proj_list (f := cutLM.map g) (i := i) hg j).trans (proj_list (f := cutLM.map f) (i := i) hf j).symm
  rw [ext_planar e ((start_proj hg).trans (start_proj hf).symm)]

private theorem exists_project (x : LMPlanar.{u}) (i : elt (cutLM.obj x)) :
    ∃ (y : LMPlanar.{u}) (e : x ⟶ y), ComposableArrows.mk₁ (F.map e) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj x) i) := by
  let b := (cutLM.obj x).isModule i
  let y : LMPlanar.{u} := unary b
  let α : cutLM.obj x ⟶ cutLM.obj y :=
    SimplicialMonoidAction.lmProj (cutLM.obj x) i ≫ eqToHom (cut_unary b).symm
  have hf : ComposableArrows.mk₁ (lmForget.map α) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj x) i) := by
    dsimp only [α]
    rw [Functor.map_comp, eqToHom_map]
    have hb : (F.obj y) = one := congrArg FinitePointed.obj (ar_unary b)
    refine ComposableArrows.ext₁ rfl hb ?_
    change FinitePointed.ρ (F.obj x) i ≫ eqToHom _ =
      eqToHom rfl ≫ FinitePointed.ρ (F.obj x) i ≫ eqToHom _
    rw [eqToHom_refl, Category.id_comp]
  have hi : i.down.val < ar x := i.down.isLt
  have hy (h : y.isMod = true) : i.down.val = n x := (color i).1 h
  have hc (h : y.isMod = true) : x.isMod = true := by
    by_contra he
    rw [ar_alg he] at hi
    exact hi.ne (hy h)
  have ht (h : y.isMod = true) : i.down.val+1 = ar x := by rw [ar_mod (hc h), hy h]
  have ha (h : y.isMod ≠ true) : i.down.val+1 ≤ n x := by
    have hn : i.down.val ≠ n x := fun he ↦ h ((color i).2 he)
    by_cases he : x.isMod = true
    · rw [ar_mod he] at hi
      omega
    · rwa [ar_alg he] at hi
  obtain ⟨e,-,he⟩ := planar_of_word α (Nat.le_succ i.down.val) hi hc ht ha
    ((word_proj (i := i) hf).trans (finRangeIco_singleton _ _ hi).symm)
  refine ⟨y,e,?_⟩
  change ComposableArrows.mk₁ (lmForget.map (cutLM.map e)) = _
  rwa [he]

end CutUnary

open CutUnary in
/-- In arity one, an isomorphic left-module operator object has the same color
and the relabeling is the identity. -/
theorem lm_iso_eq_of_unary {x Y : LMObj.{u}} (hx : x.base.arity = 1) (σ : Y ≅ x) :
    ∃ h : Y = x, σ.hom = eqToHom h := by
  have e : x.base = one := congrArg FinitePointed.obj hx
  have hY := FinitePointed.eq_of_iso_one ((eqToIso e.symm) ≪≫ lmForget.mapIso σ.symm)
  have hσ : lmForget.map σ.hom = eqToHom (hY.trans e.symm) := by
    have aux {A B : FinitePointed.{u}} (hA : A = one) (hB : B = one) (u : A ≅ B) :
        u.hom = eqToHom (hA.trans hB.symm) := by
      subst A B
      exact (FinitePointed.eq_toOne (FinitePointed.active_iso _ _ u)).trans
        (FinitePointed.eq_toOne (FinitePointed.preimage_none_of_eq_id rfl)).symm
    exact aux hY e (lmForget.mapIso σ)
  refine lm_identity (congrArg FinitePointed.arity hY) ?_
  rw [hσ]
  exact ComposableArrows.ext₁ rfl (hY.trans e.symm).symm (by simp)

open CutUnary in
/-- Every projection to a single input has exactly one planar lift from a
fixed source, including uniqueness of its target. -/
theorem exists_unique_cutLM_project (x : LMPlanar.{u})
    (i : ULift.{u} (Fin ((cutLM ⋙ lmForget).obj x).arity)) :
    ∃ (y : LMPlanar.{u}) (e : x ⟶ y), ComposableArrows.mk₁ ((cutLM ⋙ lmForget).map e) =
      ComposableArrows.mk₁ (FinitePointed.ρ ((cutLM ⋙ lmForget).obj x) i) ∧
      ∀ (z : LMPlanar.{u}) (g : x ⟶ z), ComposableArrows.mk₁ ((cutLM ⋙ lmForget).map g) =
        ComposableArrows.mk₁ ((cutLM ⋙ lmForget).map e) →
        ComposableArrows.mk₁ g = ComposableArrows.mk₁ e := by
  obtain ⟨y,e,he⟩ := exists_project x i
  exact ⟨y,e,he,fun _ _ hg ↦ uniqueness he (hg.trans he)⟩

namespace CutUnary
open CutActive

private theorem planar_identity {x y : LMPlanar.{u}} {f : x ⟶ y} (hx : ar x = 1)
    (hf : ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ (𝟙 (F.obj x))) :
    ∃ h : x = y, f = eqToHom h := by
  let i : elt (cutLM.obj x) := ⟨⟨0,by change 0 < ar x; omega⟩⟩
  have hi := id_one (X := cutLM.obj x) hx i
  have h := uniqueness (i := i) (f := 𝟙 x) (g := f)
    ((congrArg (fun e ↦ ComposableArrows.mk₁ e) (F.map_id x)).trans hi) (hf.trans hi)
  obtain rfl : y = x := congrArg (fun g ↦ g.obj 1) h
  exact ⟨rfl,mk₁_injective h⟩

private theorem discrete {D : Type u} [SmallCategory D] (G : D ⥤ FinitePointed.{u})
    (hd : ∀ {a b} {f : a ⟶ b}, (G.obj a).arity = 1 →
      ComposableArrows.mk₁ (G.map f) = ComposableArrows.mk₁ (𝟙 (G.obj a)) →
      ∃ h : a = b, f = eqToHom h)
    {k : SimplexCategory} (t : (nerveFiber (nerveMap.{u,u} G) one).obj (op k)) :
    ∃ a : D, (G.obj a).arity = 1 ∧ (nerveFiberι (nerveMap.{u,u} G) one).app (op k) t =
      (Functor.const (Fin (k.len+1))).obj a := by
  let c : ComposableArrows D k.len := (nerveFiberι (nerveMap.{u,u} G) one).app (op k) t
  have e : (G.mapComposableArrows k.len).obj c = (Functor.const (Fin (k.len+1))).obj one :=
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := nerveMap.{u,u} G)
      (g := (SSet.const (ComposableArrows.mk₀ one) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) (op k)) t
  have ha (i) : G.obj (c.obj i) = one := congrArg (fun g ↦ g.obj i) e
  have he {i j} (p : i ⟶ j) : ∃ h : c.obj i = c.obj j, c.map p = eqToHom h := by
    refine hd (congrArg FinitePointed.arity (ha i)) ?_
    have h : ComposableArrows.mk₁ (G.map (c.map p)) = ComposableArrows.mk₁ (𝟙 one) :=
      congrArg (fun g ↦ ComposableArrows.mk₁ (g.map p)) e
    rw [h, ha i]
  have ho (i) : c.obj i = c.obj 0 := (he (homOfLE (Fin.zero_le i))).choose.symm
  refine ⟨c.obj 0, congrArg FinitePointed.arity (ha _), ?_⟩
  change c = _
  refine CategoryTheory.Functor.ext (fun i ↦ ho i) ?_
  intro i j p
  obtain ⟨h,r⟩ := he p
  rw [r]
  simp

private theorem ext_fiber {D : Type u} [SmallCategory D] {G : D ⥤ FinitePointed.{u}}
    {k : SimplexCategory} {s t : (nerveFiber (nerveMap.{u,u} G) one).obj (op k)}
    (h : (nerveFiberι (nerveMap.{u,u} G) one).app (op k) s =
      (nerveFiberι (nerveMap.{u,u} G) one).app (op k) t) : s = t := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_unary_planar (X : LMObj.{u}) (hX : X.base.arity = 1) :
    ∃ x : LMPlanar.{u}, cutLM.obj x = X := by
  obtain ⟨⟨m⟩,c⟩ := X
  change m = 1 at hX
  subst m
  refine ⟨unary (c ⟨0⟩),?_⟩
  rw [cut_unary]
  apply congrArg (LMObj.mk one)
  funext j
  exact congrArg c (Subsingleton.elim _ _)

private theorem cut_inj {x y : LMPlanar.{u}} (hx : ar x = 1) (hy : ar y = 1)
    (h : cutLM.obj x = cutLM.obj y) : x = y := by
  have b : x.isMod = y.isMod := by
    rw [unary_of_one hx, unary_of_one hy, cut_unary, cut_unary] at h
    cases hx' : x.isMod <;> cases hy' : y.isMod <;> try rfl
    · rw [hx',hy'] at h
      have hc := congrArg (fun x : LMObj.{u} ↦ ∃ i, x.isModule i = true) h
      have : ∃ i, (objColor.{u} false).isModule i = true := hc.symm ▸ ⟨⟨0⟩,rfl⟩
      obtain ⟨_,he⟩ := this
      cases he
    · rw [hx',hy'] at h
      have hc := congrArg (fun x : LMObj.{u} ↦ ∃ i, x.isModule i = true) h
      have : ∃ i, (objColor.{u} false).isModule i = true := hc ▸ ⟨⟨0⟩,rfl⟩
      obtain ⟨_,he⟩ := this
      cases he
  exact (unary_of_one hx).trans ((congrArg unary b).trans (unary_of_one hy).symm)

private abbrev unaryMap :=
  nerveFiberMap (nerveMap.{u,u} cutLM.{u}) (p := lmMap) rfl one

private theorem unary_app {k : SimplexCategory}
    (t : (nerveFiber (nerveMap.{u,u} F.{u}) one).obj (op k)) :
    (nerveFiberι lmMap one).app (op k) (unaryMap.app (op k) t) =
      (nerveMap.{u,u} cutLM).app (op k) ((nerveFiberι (nerveMap.{u,u} F) one).app (op k) t) :=
  ConcreteCategory.congr_hom (congr_app (pullback.lift_fst _ _ _ :
    unaryMap.{u} ≫ nerveFiberι lmMap one =
      nerveFiberι (nerveMap.{u,u} F) one ≫ nerveMap.{u,u} cutLM) (op k)) t

private theorem unary_bijective (k : SimplexCategory) :
    Function.Bijective (unaryMap.{u}.app (op k)) := by
  constructor
  · intro s t h
    obtain ⟨x,hx,hs⟩ := discrete F planar_identity (k := k) s
    obtain ⟨y,hy,ht⟩ := discrete F planar_identity (k := k) t
    have e := congrArg (fun v ↦ (nerveFiberι lmMap one).app (op k) v) h
    change (nerveFiberι lmMap one).app _ (unaryMap.app _ s) =
      (nerveFiberι lmMap one).app _ (unaryMap.app _ t) at e
    erw [unary_app s,unary_app t,hs,ht] at e
    have H : cutLM.obj x = cutLM.obj y := congrArg (fun c ↦ c.obj 0) e
    obtain rfl := cut_inj hx hy H
    exact ext_fiber (G := F) (k := k) (hs.trans ht.symm)
  · intro t
    obtain ⟨Y,hY,ht⟩ := discrete lmForget lm_identity (k := k) t
    obtain ⟨x,rfl⟩ := exists_unary_planar Y hY
    have h : (nerveMap.{u,u} F).app (op ⦋0⦌) (ComposableArrows.mk₀ x) = ComposableArrows.mk₀ one :=
      ComposableArrows.ext₀ (congrArg FinitePointed.obj hY)
    obtain ⟨v,hv⟩ := exists_nerveFiber_vertex h
    let f : (op ⦋0⦌) ⟶ op k := (k.const _ 0).op
    let s := (nerveFiber (nerveMap.{u,u} F) one).map f v
    have hs : (nerveFiberι (nerveMap.{u,u} F) one).app (op k) s =
        (nerve LMPlanar.{u}).map f (ComposableArrows.mk₀ x) := by
      rw [← hv]
      exact ConcreteCategory.congr_hom ((nerveFiberι (nerveMap.{u,u} F) one).naturality f) v
    refine ⟨s,ext_fiber (G := lmForget) (k := k) ?_⟩
    erw [unary_app s,hs,ht]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change cutLM.map (𝟙 x) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
      erw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.id_comp, Category.id_comp])

end CutUnary

/-- On the fiber over arity one the cut functor is a simplicial isomorphism.
Both fibers are discrete, with one vertex per color. -/
theorem isIso_cutLM_unary :
    IsIso (nerveFiberMap (nerveMap.{u,u} cutLM.{u}) (p := lmMap) rfl (FinitePointed.obj 1)) := by
  let g := CutUnary.unaryMap.{u}
  have (i : SimplexCategoryᵒᵖ) : IsIso (g.app i) :=
    (isIso_iff_bijective _).mpr (CutUnary.unary_bijective i.unop)
  exact NatIso.isIso_of_isIso_app g

end
end HigherAlgebra.BarrBeck

end
section

open CategoryTheory SSet HigherToposTheory Opposite
open HigherAlgebra.Operad HigherAlgebra.Quasicategory

open scoped Simplicial

namespace HigherAlgebra.BarrBeck.CutReplacement

abbrev R := Relabel cutLM.{u}
noncomputable abbrev U := proj cutLM.{u}
noncomputable abbrev V := U.{u} ⋙ lmForget

private theorem activeLift (x : R.{u}) {Y : LMObj.{u}} (α : Y ⟶ U.obj x)
    (hα : (lmForget.map α).toFun ⁻¹' {none} = {none}) :
    ∃ (z : R.{u}) (e : z ⟶ x), ComposableArrows.mk₁ (U.map e) = ComposableArrows.mk₁ α ∧
      U.IsStronglyCartesian (U.map e) e := by
  have h := FinitePointed.active_comp _ _ _ _ _ hα
    (FinitePointed.active_iso _ _ (lmForget.mapIso x.lab))
  have h' (j) : (α ≫ x.lab.hom).1.1.1.toFun (some j) ≠ none := by
    intro hj
    have : some j ∈ (lmForget.map α ≫ lmForget.map x.lab.hom).toFun ⁻¹' {none} := hj
    change (lmForget.map α ≫ lmForget.map x.lab.hom).toFun ⁻¹' {none} = {none} at h
    rw [h] at this
    exact Option.some_ne_none _ this
  obtain ⟨z, i, e, he, hc⟩ := exists_cutLM_lift_active (α ≫ x.lab.hom) h'
  let Z : R.{u} := ⟨z, Y, i⟩
  let E : Z ⟶ x := e
  refine ⟨Z, E, ?_, proj_cartesian cutLM E hc⟩
  have hE : i.hom ≫ cutLM.map e ≫ x.lab.inv = α := by
    rw [← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg ComposableArrows.mk₁ hE

private theorem repr {A : Type u} [SmallCategory A] (e : (Δ[1] : SSet.{u}) ⟶ nerve A) :
    ∃ (x y : A) (f : x ⟶ y), e = nerveEdge f := by
  obtain ⟨x,y,f,h⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨x,y,f, (SSet.yonedaEquiv.symm_apply_eq.mpr h.symm).symm⟩

theorem hasActive : HasActiveCartesianLifts lmMap.{u} (nerveMap U) := by
  intro c α hα ha
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective c
  obtain ⟨Y, Z, a, rfl⟩ := repr α
  have hZ : Z = U.obj x := by
    change stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (nerve.edgeMk a).edge = _ at hα
    have heq := (Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk a)).symm.trans hα
    have w := congrArg SSet.yonedaEquiv heq
    erw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const, nerveMap_app_mk₀] at w
    exact congrArg (fun w ↦ w.obj 0) w
  subst Z
  obtain ⟨M, N, g, hg, hact⟩ := ha
  have h : ComposableArrows.mk₁ (lmForget.map a) = ComposableArrows.mk₁ g := by
    apply (SSet.yonedaEquiv (X := FinitePointed.nerve.{u}) (n := ⦋1⦌)).symm.injective
    erw [← nerveMap_app_mk₁ lmForget a, ← SSet.yonedaEquiv_symm_comp]
    exact hg
  obtain rfl : M = lmForget.obj Y := congrArg (fun w ↦ w.obj 0) h.symm
  obtain rfl : N = lmForget.obj (U.obj x) := congrArg (fun w ↦ w.obj 1) h.symm
  obtain rfl := edge_eq _ _ h
  obtain ⟨z,e,he,hc⟩ := activeLift x a hact
  refine ⟨nerveEdge e, ?_, ?_, (isCartesianEdge_nerveMap_iff_isStronglyCartesian U e).2 hc⟩
  · exact (Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk e)).trans (SSet.yonedaEquiv_symm_zero _)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm ((nerveMap_app_mk₁ U e).trans he))

open CutUnary

private theorem unary_canonical (x : R.{u}) (h : (V.obj x).arity = 1) :
    ∃ y, x = (incl cutLM).obj y := by
  obtain ⟨a,b,σ⟩ := x
  have hb : b.base = FinitePointed.obj 1 := congrArg FinitePointed.obj h
  have hA := FinitePointed.eq_of_iso_one ((eqToIso hb.symm) ≪≫ lmForget.mapIso σ)
  obtain ⟨rfl, hσ⟩ := lm_iso_eq_of_unary (congrArg FinitePointed.arity hA) σ
  have : σ = Iso.refl _ := Iso.ext hσ
  subst σ
  exact ⟨a,rfl⟩

private theorem uniqueUnaryId (x : R.{u}) (h : (V.obj x).arity = 1)
    {z : R.{u}} (g : x ⟶ z)
    (hg : ComposableArrows.mk₁ (V.map g) = ComposableArrows.mk₁ (V.map (𝟙 x))) :
    ComposableArrows.mk₁ g = ComposableArrows.mk₁ (𝟙 x) := by
  have hz : (V.obj z).arity = 1 :=
    (congrArg (fun t : ComposableArrows FinitePointed.{u} 1 ↦ (t.obj 1).arity) hg).trans h
  obtain ⟨a,rfl⟩ := unary_canonical x h
  obtain ⟨b,rfl⟩ := unary_canonical z hz
  let f : a ⟶ b := g
  have hf : V.map g = (cutLM ⋙ lmForget).map f := by
    change lmForget.map (𝟙 _ ≫ cutLM.map f ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]; rfl
  rw [hf, V.map_id] at hg
  let j : ULift.{u} (Fin (cutLM.obj a).base.arity) := ⟨⟨0, by change (cutLM.obj a).base.arity = 1 at h; omega⟩⟩
  have hi := CutUnary.id_one (X := cutLM.obj a) h j
  have hh : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 a) :=
    CutUnary.uniqueness (i := j) (by rw [CategoryTheory.Functor.map_id]; exact hi) (hg.trans hi)
  have hab : b = a := congrArg (fun t ↦ t.obj 1) hh
  subst b
  exact congrArg (fun m : a ⟶ a ↦ ComposableArrows.mk₁ ((incl cutLM).map m)) (edge_eq f (𝟙 a) hh)

private theorem rho_relabel {M N : FinitePointed.{u}} (σ : M ≅ N) (i : ULift.{u} (Fin M.arity)) :
    ∃ j, σ.hom ≫ FinitePointed.ρ N j = FinitePointed.ρ M i := by
  obtain ⟨f, hf⟩ := (FinitePointed.active_iff_exists M N σ.hom).1
    (FinitePointed.active_iso M N σ)
  refine ⟨f i, Pointed.Hom.ext (funext fun x ↦ ?_)⟩
  have he : σ.hom.toFun x = some (f i) ↔ x = some i := by
    rw [← hf]
    exact (Function.Injective.eq_iff (f := σ.hom.toFun) (by
      intro a b h
      have r (t) : σ.inv.toFun (σ.hom.toFun t) = t :=
        congrArg (fun k : M ⟶ M ↦ k.toFun t) σ.hom_inv_id
      exact (r a).symm.trans ((congrArg σ.inv.toFun h).trans (r b))))
  change (if σ.hom.toFun x = some (f i) then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = _
  simp only [he, FinitePointed.ρ_toFun]

private theorem precomp_eq {A : Type u} [SmallCategory A] {a b c d : A}
    (f : a ⟶ b) {g : b ⟶ c} {g' : b ⟶ d}
    (h : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') :
    ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (f ≫ g') := by
  obtain rfl : c = d := congrArg (fun t ↦ t.obj 1) h
  rw [edge_eq _ _ h]

private theorem project (x : R.{u}) (i : ULift.{u} (Fin (V.obj x).arity)) :
    ∃ (y : R.{u}) (e : x ⟶ y), ComposableArrows.mk₁ (V.map e) =
      ComposableArrows.mk₁ (FinitePointed.ρ (V.obj x) i) ∧
      ∀ {z : R.{u}} (g : x ⟶ z), ComposableArrows.mk₁ (V.map g) =
        ComposableArrows.mk₁ (V.map e) → ComposableArrows.mk₁ g = ComposableArrows.mk₁ e := by
  let σ := lmForget.mapIso x.lab
  obtain ⟨j,hj⟩ := rho_relabel σ i
  obtain ⟨b,f,hf⟩ := CutUnary.exists_project x.src j
  let y := (incl cutLM).obj b
  let e : x ⟶ y := f
  have key {d : LMPlanar.{u}} (k : x.src ⟶ d) :
      V.map (show x ⟶ (incl cutLM).obj d from k) = σ.hom ≫ (cutLM ⋙ lmForget).map k := by
    change lmForget.map (x.lab.hom ≫ cutLM.map k ≫ 𝟙 _) = _
    rw [Category.comp_id, lmForget.map_comp]
    rfl
  have he : ComposableArrows.mk₁ (V.map e) = ComposableArrows.mk₁ (FinitePointed.ρ (V.obj x) i) :=
    (congrArg ComposableArrows.mk₁ (key f)).trans ((precomp_eq σ.hom hf).trans
      (congrArg ComposableArrows.mk₁ hj))
  refine ⟨y,e,he,?_⟩
  intro z g hg
  have hz : (V.obj z).arity = 1 :=
    congrArg (fun t : ComposableArrows FinitePointed.{u} 1 ↦ (t.obj 1).arity) (hg.trans he)
  obtain ⟨d, rfl⟩ := unary_canonical z hz
  let k : x.src ⟶ d := g
  have hkg := precomp_eq σ.inv
    (((congrArg ComposableArrows.mk₁ (key k)).symm.trans hg).trans
      (congrArg ComposableArrows.mk₁ (key f)))
  erw [σ.inv_hom_id_assoc, σ.inv_hom_id_assoc] at hkg
  have hh : ComposableArrows.mk₁ k = ComposableArrows.mk₁ f :=
    CutUnary.uniqueness hf (hkg.trans hf)
  have hid : d = b := congrArg (fun t ↦ t.obj 1) hh
  subst d
  exact congrArg (fun m : x.src ⟶ b ↦ ComposableArrows.mk₁ (show x ⟶ y from m)) (edge_eq k f hh)

theorem hasProjection : HasProjectionLifts lmMap.{u} (nerveMap U) := by
  intro c N hN i
  obtain ⟨x,rfl⟩ := ComposableArrows.mk₀_surjective c
  have hx : V.obj x = N := congrArg (fun a ↦ a.obj 0) hN
  subst N
  obtain ⟨y,e,he,hu⟩ := project x i
  have hy : (V.obj y).arity = 1 :=
    congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦ (a.obj 1).arity) he
  have h₀ : nerveEdge e ≫ nerveMap U = nerveEdge (U.map e) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ U e))
  have h₁ : nerveEdge (U.map e) ≫ lmMap = nerveEdge (FinitePointed.ρ (V.obj x) i) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      ((nerveMap_app_mk₁ lmForget (U.map e)).trans he))
  refine ⟨nerveEdge e, ?_, ?_, ?_, ?_⟩
  · exact (Edge.δ_one_yonedaEquiv_symm (nerve.edgeMk e)).trans (SSet.yonedaEquiv_symm_zero _)
  · rw [← Category.assoc, h₀, h₁]
  · have hv : nerveMap U.{u} ≫ lmMap = nerveMap V := rfl
    rw [hv]
    exact local_of_unique V e hu (uniqueUnaryId y hy)
  · rw [h₀]
    refine ⟨⟨_,_,_,h₁,FinitePointed.isInert_ρ _ _⟩, ?_⟩
    have hin : FinitePointed.IsInert (V.map e) := by
      have aux {A B D : FinitePointed.{u}} (f : A ⟶ B) (g : A ⟶ D)
          (he : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g)
          (hg : FinitePointed.IsInert g) : FinitePointed.IsInert f := by
        have hd : B = D := congrArg (fun t ↦ t.obj 1) he
        subst D
        rwa [edge_eq _ _ he]
      exact aux _ _ he (FinitePointed.isInert_ρ _ _)
    have h := isStronglyCocartesian_lm_of_inert (U.map e) hin
    exact isCocartesianEdge_nerveMap lmForget (U.map e)

end HigherAlgebra.BarrBeck.CutReplacement
end
