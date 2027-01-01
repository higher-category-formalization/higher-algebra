module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatInnerFibrations
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import HigherAlgebra.Limits.NerveSquares
import HigherAlgebra.Limits.SquareDiagonal
import HigherAlgebra.Operad.Generalized.InertProducts
import all HigherAlgebra.Operad.SemiInert
import HigherAlgebra.Operads.CocartesianLifts
import all HigherAlgebra.Operad.Generalized.PullbackFibers
import HigherAlgebra.Quasicategory.ArrowCocartesianEdges
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter7.NervePointedObjects
import HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import HigherAlgebra.Quasicategory.RelativeLimitHomotopies
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalProducts
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherAlgebra.Operad.Generalized.SectionRestriction
import all HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
public import HigherAlgebra.Module.NullArrowEvaluation
import all HigherAlgebra.Module.PushforwardRestriction
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import all HigherAlgebra.Module.ModuleInertEdges
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting
import all HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.IntermediatePattern
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
import HigherAlgebra.Operad.Generalized.ContractibleZero
public import HigherAlgebra.Operad.Generalized.FamilyCriterion
import HigherAlgebra.Operad.Generalized.FamilyEdges
import HigherAlgebra.Operad.OperadFibrationCriterion
import all HigherAlgebra.Localization.EquivalenceCylinders
import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# CoCartesian transport of semi-inert arrows

HA Lemma 3.3.3.17 describes transport along inert morphisms for source evaluation.
The finite pointed set construction collapses the image of the inputs discarded by
the given inert morphism.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad HigherToposTheory
open CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  innerFibrations_iff_op_innerFibrations)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

open FinitePointed (IsInert atMostOnePreimage)

noncomputable section

private theorem inert_surjective {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f) :
    Function.Surjective f.toFun := by
  intro y
  cases y with
  | none => exact ⟨none, f.map_point⟩
  | some j => exact (hf j).exists

/-- An inert pointed map identifies exactly its inputs over the basepoint. -/
private theorem existsUnique_inert_factor {M N L : FinitePointed.{u}} {f : M ⟶ N}
    (hf : IsInert f) (g : M ⟶ L) (hg : ∀ x, f.toFun x = none → g.toFun x = none) :
    ∃! k : N ⟶ L, f ≫ k = g := by
  let k : N ⟶ L :=
    ⟨fun x => match x with
      | none => none
      | some j => g.toFun (Classical.choose (hf j).exists),
      rfl⟩
  have fac : f ≫ k = g := by
    apply Pointed.Hom.ext
    funext x
    change k.toFun (f.toFun x) = g.toFun x
    cases hx : f.toFun x with
    | none => exact (hg x hx).symm
    | some j =>
      exact congrArg g.toFun ((hf j).unique (Classical.choose_spec (hf j).exists) hx)
  refine ⟨k, fac, fun k' hk' => ?_⟩
  apply Pointed.Hom.ext
  funext y
  obtain ⟨x, rfl⟩ := inert_surjective hf y
  change (f ≫ k').toFun x = (f ≫ k).toFun x
  rw [hk', fac]

/-- The equality of basepoint fibers in HA Lemma 3.3.3.17(2)(ii). -/
@[expose] def HasInertPushoutKernel {M N K L : FinitePointed.{u}} (α : M ⟶ K) (δ : M ⟶ N)
    (γ : K ⟶ L) : Prop :=
  ∀ x, γ.toFun x = none ↔ ∃ m, δ.toFun m = none ∧ α.toFun m = x

/-- A commutative square of pointed maps with inert horizontal maps is a pushout when its
basepoint fibers satisfy the equality in HA Lemma 3.3.3.17(2)(ii). -/
theorem HasInertPushoutKernel.isPushout {M N K L : FinitePointed.{u}} {α : M ⟶ K}
    {β : N ⟶ L} {δ : M ⟶ N} {γ : K ⟶ L} (w : δ ≫ β = α ≫ γ) (hδ : IsInert δ)
    (hγ : IsInert γ) (hk : HasInertPushoutKernel α δ γ) : IsPushout δ α β γ := by
  apply IsPushout.of_isColimit (c := PushoutCocone.mk β γ w)
  let factor (s : PushoutCocone δ α) := existsUnique_inert_factor hγ s.inr (by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := (hk x).1 hx
    have eq := congrArg (fun f : M ⟶ s.pt => f.toFun m) s.condition
    change s.inl.toFun (δ.toFun m) = s.inr.toFun (α.toFun m) at eq
    rw [hm, s.inl.map_point] at eq
    exact eq.symm)
  refine PushoutCocone.IsColimit.mk w
    (fun s => (factor s).exists.choose) ?_ (fun s => (factor s).exists.choose_spec) ?_
  · intro s
    have eq := calc
      δ ≫ (β ≫ (factor s).exists.choose) = α ≫ (γ ≫ (factor s).exists.choose) := by
        rw [← Category.assoc, w, Category.assoc]
      _ = δ ≫ s.inl := by rw [(factor s).exists.choose_spec, s.condition]
    apply Pointed.Hom.ext
    funext y
    obtain ⟨m, rfl⟩ := inert_surjective hδ y
    exact congrArg (fun f : M ⟶ s.pt => f.toFun m) eq
  · intro s m _ hm
    exact (factor s).unique hm (factor s).exists.choose_spec

private theorem exists_inert_pushout {M N K : FinitePointed.{u}} (α : M ⟶ K)
    (δ : M ⟶ N) (hδ : IsInert δ) :
    ∃ (L : FinitePointed.{u}) (β : N ⟶ L) (γ : K ⟶ L),
      IsPushout δ α β γ ∧ IsInert γ ∧ HasInertPushoutKernel α δ γ := by
  classical
  let killed : M ⟶ K := ⟨fun m => if δ.toFun m = none then α.toFun m else none, by
    rw [ite_eq_left δ.map_point, α.map_point]⟩
  let γ := semiInertPushoutMap killed
  have hγ := isInert_semiInertPushoutMap killed
  have hk : HasInertPushoutKernel α δ γ := by
    intro x
    cases x with
    | none =>
      exact ⟨fun _ => ⟨none, δ.map_point, α.map_point⟩, fun _ => γ.map_point⟩
    | some j =>
      rw [semiInertPushoutMap_toFun_eq_none_iff]
      constructor
      · rintro ⟨i, hi⟩
        change (if δ.toFun (some i) = none then α.toFun (some i) else none) = some j at hi
        split at hi
        next h => exact ⟨some i, h, hi⟩
        next => contradiction
      · rintro ⟨m, hm, hx⟩
        cases m with
        | none => exact ((Option.some_ne_none _) (hx.symm.trans α.map_point)).elim
        | some i =>
          refine ⟨i, ?_⟩
          change (if δ.toFun (some i) = none then α.toFun (some i) else none) = some j
          rw [ite_eq_left hm, hx]
  obtain ⟨β, w, -⟩ := existsUnique_inert_factor hδ (α ≫ γ) fun m hm =>
    (hk (α.toFun m)).2 ⟨m, hm, rfl⟩
  exact ⟨_, β, γ, HasInertPushoutKernel.isPushout w hδ hγ hk, hγ, hk⟩

private theorem nerveSquare_hasSides {M N K L : FinitePointed.{u}} {α : M ⟶ K}
    {β : N ⟶ L} {δ : M ⟶ N} {γ : K ⟶ L} (w : CommSq δ α β γ) :
    IsSquareOf δ α β γ (HigherAlgebra.Limits.nerveSquare w) := by
  refine ⟨HigherAlgebra.Limits.ι₀_nerveSquare w, rfl, rfl, ?_⟩
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := FinitePointed.nerve.{u}))
    (ComposableArrows.mk₁ γ)).symm
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  · change (commSquareDiagram δ α β γ w.w).map
        (homOfLE (show (⟨(0, 1)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩ from ⟨by decide, by decide⟩)) = γ
    exact commSquareDiagram_map₄ _ _ _ _ w.w _

private theorem isCocartesianEdge_source_of_isPushout
    {M N K L : FinitePointed.{u}} {α : M ⟶ K} {β : N ⟶ L}
    {δ : M ⟶ N} {γ : K ⟶ L} (h : IsPushout δ α β γ)
    {f : (Δ[1] : SSet.{u}) ⟶ Arr FinitePointed.nerve.{u}}
    (hs : IsSquareOf δ α β γ (uncurry f)) :
    IsCocartesianEdge (arrowEndpoint FinitePointed.nerve.{u} 0) f := by
  apply (isCocartesianEdge_arrowEndpoint_zero_iff_isPushoutSquare f).2
  rw [hs.eq (nerveSquare_hasSides h.toCommSq)]
  exact HigherAlgebra.Limits.isPushoutSquare_nerveSquare h

variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

omit [O.Quasicategory] in
private theorem isInertEdge_of_lift {M N : FinitePointed.{u}} {δ : M ⟶ N}
    {x y : O _⦋0⦌} {f : Edge x y} (hf : IsCocartesianLift r f δ) (hi : IsInert δ) :
    IsInertEdge r (SSet.yonedaEquiv.symm f.edge) :=
  ⟨⟨_, _, δ, (symm_edge_comp_eq_nerveEdge_iff f δ).2 hf.1, hi⟩, hf.2⟩

/-- The sufficient conditions for coCartesian transport in HA Lemma 3.3.3.17(2). -/
theorem isCocartesianEdge_source_of_inert
    (hr : IsInfinityOperad r) {M N K L : FinitePointed.{u}} {α : M ⟶ K}
    {β : N ⟶ L} {δ : M ⟶ N} {γ : K ⟶ L}
    {x y x' y' : O _⦋0⦌} {a : Edge x x'} {b : Edge y y'}
    {f₀ : Edge x y} {f₁ : Edge x' y'}
    (h₀ : IsCocartesianLift r f₀ δ) (h₁ : IsCocartesianLift r f₁ γ)
    (hδ : IsInert δ) (hγ : IsInert γ) (hk : HasInertPushoutKernel α δ γ)
    (ha : EdgeOver r a α) (hb : EdgeOver r b β)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O} (hs : IsSquareWithSides σ a f₀ f₁ b) :
    IsCocartesianEdge (arrowEndpoint O 0) (curry σ) := by
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  obtain ⟨c, ⟨t⟩, ⟨s⟩, -⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides hs
  have w : δ ≫ β = α ≫ γ := (h₀.1.comp s hb).unique (ha.comp t h₁.1)
  have hbase : IsCocartesianEdge (arrowEndpoint FinitePointed.nerve.{u} 0)
      (curry σ ≫ (ihom (Δ[1] : SSet.{u})).map r) := by
    apply isCocartesianEdge_source_of_isPushout (HasInertPushoutKernel.isPushout w hδ hγ hk).flip
    rw [uncurry_natural_right, uncurry_curry]
    exact (isSquareOf_comp_iff hs).2 ⟨ha, h₀.1, h₁.1, hb⟩
  have hf₀ : curry σ ≫ evalAtVertex v0 O = SSet.yonedaEquiv.symm f₀.edge := by
    rw [comp_evalAtVertex, uncurry_curry]
    exact hs.top.symm
  have hf₁ : curry σ ≫ evalAtVertex v1 O = SSet.yonedaEquiv.symm f₁.edge := by
    rw [comp_evalAtVertex, uncurry_curry]
    exact hs.bottom.symm
  have htotal := isCocartesianEdge_ihom_of_isInert hr (curry σ)
    (hf₀.symm ▸ isInertEdge_of_lift h₀ hδ) (hf₁.symm ▸ isInertEdge_of_lift h₁ hγ)
  have : InnerFibration (arrowEndpoint O 0) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations _).2
      ((innerFibration_iff _).1 (innerFibration_op_arrowEndpoint_zero O)))
  apply (isCocartesianEdge_comp_iff_of_image (arrowEndpoint O 0) r (curry σ)
    (show IsCocartesianEdge r (curry σ ≫ arrowEndpoint O 0) from hf₀.symm ▸ h₀.2)).1
  rw [← arrowEndpoint_postcomp 0 r]
  exact HigherAlgebra.Operads.isCocartesianEdge_comp _ _ _ htotal hbase

/-- The lift in HA Lemma 3.3.3.17(1), equipped with the finite pointed pushout square. -/
theorem exists_cocartesianSourceSquare (hr : IsInfinityOperad r)
    {M N K : FinitePointed.{u}} {α : M ⟶ K} {δ : M ⟶ N} (hδ : IsInert δ)
    {x y x' : O _⦋0⦌} {a : Edge x x'} {f₀ : Edge x y}
    (ha : EdgeOver r a α) (h₀ : IsCocartesianLift r f₀ δ) :
    ∃ (L : FinitePointed.{u}) (β : N ⟶ L) (γ : K ⟶ L)
      (y' : O _⦋0⦌) (b : Edge y y') (f₁ : Edge x' y')
      (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O),
      EdgeOver r b β ∧ IsCocartesianLift r f₁ γ ∧ IsInert γ ∧
        HasInertPushoutKernel α δ γ ∧ IsSquareWithSides σ a f₀ f₁ b ∧
        IsCocartesianEdge (arrowEndpoint O 0) (curry σ) := by
  obtain ⟨L, β, γ, h, hγ, hk⟩ := exists_inert_pushout α δ hδ
  obtain ⟨y', f₁, hf₁⟩ := hr.1 K L γ hγ x' ha.target
  obtain ⟨c, ⟨t⟩⟩ := exists_compStruct a f₁
  have hc : EdgeOver r c (δ ≫ β) := h.w.symm ▸ ha.comp t hf₁.1
  obtain ⟨b, hb, ⟨s⟩⟩ := exists_edge_of_compStruct h₀.2 c
    ((CategoryTheory.nerve.nonempty_compStruct_iff δ β (δ ≫ β)).2 rfl).some h₀.1 hc
  obtain ⟨σ, hs⟩ := SliceClassification.exists_square_of_comp_eq a f₀ f₁ b
    ((HomotopyCategory.homMk_comp_homMk t).trans (HomotopyCategory.homMk_comp_homMk s).symm)
  exact ⟨L, β, γ, y', b, f₁, σ, hb, hf₁, hγ, hk, hs,
    isCocartesianEdge_source_of_inert hr h₀ hf₁ hδ hγ hk ha hb hs⟩

/-- In a source evaluation square with inert horizontal transport, semi-inertness of the
source arrow implies semi-inertness of the target arrow. -/
theorem semiInertEdgeMap_of_inertSourceSquare
    {x y x' y' : O _⦋0⦌} {a : Edge x x'} {b : Edge y y'}
    {f₀ : Edge x y} {f₁ : Edge x' y'}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O} (hs : IsSquareWithSides σ a f₀ f₁ b)
    (h₀ : IsInertEdge r (SSet.yonedaEquiv.symm f₀.edge))
    (h₁ : IsInertEdge r (SSet.yonedaEquiv.symm f₁.edge))
    (ha : SemiInertEdgeMap r (SSet.yonedaEquiv.symm a.edge)) :
    SemiInertEdgeMap r (SSet.yonedaEquiv.symm b.edge) := by
  rw [semiInertEdgeMap_iff_isSemiInertEdge] at ha ⊢
  obtain ⟨c, ⟨t⟩, ⟨s⟩, -⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides hs
  apply (isSemiInertEdge_iff_of_compStruct s h₀).2
  obtain ⟨K, L, γ, hγ, hγover, -⟩ := isInertEdge_iff.1 h₁
  obtain ⟨α, hα⟩ := exists_edgeOver a (ComposableArrows.ext₀ rfl) hγover.source
  have hc := hα.comp t hγover
  refine ⟨?_, ?_⟩
  · rw [show r.app (op ⦋1⦌) c.edge = ComposableArrows.mk₁ (α ≫ γ) from hc]
    have hα' := ha.1
    rw [show r.app (op ⦋1⦌) a.edge = ComposableArrows.mk₁ α from hα] at hα'
    exact FinitePointed.atMostOnePreimage.comp_mem α γ hα'
      (fun j p q hp hq => (hγ j).unique hp hq)
  · intro z g k u hg hk
    obtain ⟨j, ⟨v⟩⟩ := exists_compStruct f₁ g
    have hj := (HigherAlgebra.Operad.compare_composites v h₁).2.2.1 hg
    have w : Nonempty (Edge.CompStruct a j k) := by
      apply nonempty_compStruct_iff.2
      rw [← HomotopyCategory.homMk_comp_homMk v, ← Category.assoc,
        HomotopyCategory.homMk_comp_homMk t, HomotopyCategory.homMk_comp_homMk u]
    exact ha.2 j k w.some hj hk

private theorem innerFibration_arrowSource (O : SSet.{u}) [O.Quasicategory] :
    InnerFibration (arrowEndpoint O 0) :=
  (innerFibration_iff _).2 ((innerFibrations_iff_op_innerFibrations _).2
    ((innerFibration_iff _).1 (innerFibration_op_arrowEndpoint_zero O)))

omit [O.Quasicategory] in
private theorem curry_source_eq {x y x' y' : O _⦋0⦌} {a : Edge x x'} {b : Edge y y'}
    {f₀ : Edge x y} {f₁ : Edge x' y'} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O}
    (hs : IsSquareWithSides σ a f₀ f₁ b) :
    (functionSpaceVertexEquiv Δ[1] O).symm ((curry σ).app (op ⦋0⦌) v0) =
      SSet.yonedaEquiv.symm a.edge :=
  (ColimitPreservingBifunctors.sliceLeft_curry σ v0).trans hs.left.symm

private theorem inertSource_square_of_isCocartesianEdge
    (hr : IsInfinityOperad r) {M N K L : FinitePointed.{u}} {α : M ⟶ K}
    {δ : M ⟶ N} {γ : K ⟶ L}
    {x y x' y' : O _⦋0⦌} {a : Edge x x'} {b : Edge y y'} {f₀ : Edge x y} {f₁ : Edge x' y'}
    (ha : EdgeOver r a α) (h₀ : IsCocartesianLift r f₀ δ) (hδ : IsInert δ)
    (hγ : EdgeOver r f₁ γ)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O} (hs : IsSquareWithSides σ a f₀ f₁ b)
    (hσ : IsCocartesianEdge (arrowEndpoint O 0) (curry σ)) :
    IsCocartesianLift r f₁ γ ∧ IsInert γ ∧ HasInertPushoutKernel α δ γ := by
  let : (Arr O).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : InnerFibration (arrowEndpoint O 0) := innerFibration_arrowSource O
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  obtain ⟨L', β', γ', z', b', f₁', τ, hb', h₁', hγ', hk', ht, hτ⟩ :=
    exists_cocartesianSourceSquare hr hδ ha h₀
  let F := Edge.mk' (SSet.yonedaEquiv (curry σ))
  let G := Edge.mk' (SSet.yonedaEquiv (curry τ))
  have hsrc : (Arr O).δ 1 F.edge = (Arr O).δ 1 G.edge := by
    change (Arr O).δ 1 (SSet.yonedaEquiv (curry σ)) = (Arr O).δ 1 (SSet.yonedaEquiv (curry τ))
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
    apply congrArg SSet.yonedaEquiv
    apply congrArg SSet.const
    exact (functionSpaceVertexEquiv Δ[1] O).symm.injective
      ((curry_source_eq hs).trans (curry_source_eq ht).symm)
  let F' : Edge ((Arr O).δ 1 G.edge) ((Arr O).δ 0 F.edge) := Edge.mk F.edge hsrc rfl
  have hbase : (arrowEndpoint O 0).app (op ⦋1⦌) G.edge =
      (arrowEndpoint O 0).app (op ⦋1⦌) F'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry τ))) ≫ evalAtVertex v0 O =
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry σ))) ≫ evalAtVertex v0 O
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry,
      comp_evalAtVertex, uncurry_curry, ← ht.top, ← hs.top]
  obtain ⟨J, ⟨I⟩, ⟨T⟩, -⟩ := exists_invStruct_of_isCocartesianEdge
    (p := arrowEndpoint O 0) G F'
    (by change IsCocartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry τ)))
        rwa [Equiv.symm_apply_apply])
    (by change IsCocartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry σ)))
        rwa [Equiv.symm_apply_apply]) hbase
  let e := evalAtVertex v1 O
  have hmap {a : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O} :
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry a)) ≫ e =
        CartesianMonoidalCategory.lift (SSet.const v1) (𝟙 _) ≫ a := by
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  have hF : (F'.map e).edge = f₁.edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (e.app (op ⦋1⦌) (SSet.yonedaEquiv (curry σ))) = _
    rw [← SSet.yonedaEquiv_symm_comp]
    exact (hmap (a := σ)).trans hs.bottom.symm
  have hG : (G.map e).edge = f₁'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (e.app (op ⦋1⦌) (SSet.yonedaEquiv (curry τ))) = _
    rw [← SSet.yonedaEquiv_symm_comp]
    exact (hmap (a := τ)).trans ht.bottom.symm
  have hFover : EdgeOver r (F'.map e) γ := by
    change r.app (op ⦋1⦌) (F'.map e).edge = _
    rwa [hF]
  have hGover : EdgeOver r (G.map e) γ' := by
    change r.app (op ⦋1⦌) (G.map e).edge = _
    rw [hG]
    exact h₁'.1
  obtain ⟨η, hη⟩ := exists_edgeOver (J.map e) hGover.target hFover.target
  obtain ⟨ηinv, hηinv⟩ := exists_edgeOver (I.map e).inv hη.target hη.source
  let : IsIso η := ⟨ηinv,
    (hη.comp (I.map e).homInvId hηinv).unique (EdgeOver.id hη.source),
    (hηinv.comp (I.map e).invHomId hη).unique (EdgeOver.id hη.target)⟩
  have hw : γ' ≫ η = γ := (hGover.comp (T.map e) hη).unique hFover
  have hcc : IsCocartesianEdge r (SSet.yonedaEquiv.symm f₁.edge) := by
    rw [← hF]
    apply (isCocartesianEdge_iff_of_compStruct (T.map e) ?_).1
    · let : IsIso (HomotopyCategory.homMk (J.map e)) :=
        (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map e⟩
      exact HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk r _
    · rw [hG]
      exact h₁'.2
  refine ⟨⟨hγ, hcc⟩, hw ▸ hγ'.comp (FinitePointed.isInert_of_isIso η), ?_⟩
  intro t
  rw [← hw, ← hk' t]
  change η.toFun (γ'.toFun t) = none ↔ γ'.toFun t = none
  constructor
  · intro ht'
    have heq := congrArg (inv η).toFun ht'
    rw [(inv η).map_point] at heq
    exact (congrArg (fun f : L' ⟶ L' => f.toFun (γ'.toFun t)) (IsIso.hom_inv_id η)).symm.trans heq
  · intro ht'
    rw [ht', η.map_point]

/-- HA Lemma 3.3.3.17(2). Over an inert source edge, a square is coCartesian for
source evaluation exactly when its target edge is inert and the basepoint fiber has
the specified image description. -/
theorem isCocartesianEdge_source_iff
    (hr : IsInfinityOperad r) {M N K L : FinitePointed.{u}} {α : M ⟶ K}
    {β : N ⟶ L} {δ : M ⟶ N} {γ : K ⟶ L}
    {x y x' y' : O _⦋0⦌} {a : Edge x x'} {b : Edge y y'}
    {f₀ : Edge x y} {f₁ : Edge x' y'}
    (h₀ : IsCocartesianLift r f₀ δ) (hδ : IsInert δ)
    (ha : EdgeOver r a α) (hb : EdgeOver r b β) (hγ : EdgeOver r f₁ γ)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O} (hs : IsSquareWithSides σ a f₀ f₁ b) :
    IsCocartesianEdge (arrowEndpoint O 0) (curry σ) ↔
      IsCocartesianLift r f₁ γ ∧ IsInert γ ∧ HasInertPushoutKernel α δ γ :=
  ⟨inertSource_square_of_isCocartesianEdge hr ha h₀ hδ hγ hs,
    fun ⟨h₁, hγ', hk⟩ => isCocartesianEdge_source_of_inert hr h₀ h₁ hδ hγ' hk ha hb hs⟩

/-- Base change along a semi-inert map preserves the inert pushout condition when
the transported edges are the inert pushout legs. -/
private theorem isInertPushoutSquare_of_transport
    {M N M' N' K L K' L' : FinitePointed.{u}}
    {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'}
    (H : FinitePointed.IsInertPushoutSquare f g h k)
    {α : M ⟶ K} (hα : atMostOnePreimage α)
    {f' : K ⟶ L} {g' : K ⟶ K'} {h' : L ⟶ L'} {k' : K' ⟶ L'}
    (w : f' ≫ h' = g' ≫ k') (hf' : IsInert f') (hg' : IsInert g')
    (hh' : IsInert h') (hk' : IsInert k')
    (hf : HasInertPushoutKernel α f f') (hg : HasInertPushoutKernel α g g')
    (hh : HasInertPushoutKernel α (f ≫ h) (f' ≫ h')) :
    FinitePointed.IsInertPushoutSquare f' g' h' k' := by
  refine ⟨w, hf', hg', hh', hk', fun x => ⟨?_, ?_⟩⟩
  · by_contra hn
    have hfx : f'.toFun (some x) = none := not_not.mp (fun hx => hn (Or.inl hx))
    have hgx : g'.toFun (some x) = none := not_not.mp (fun hx => hn (Or.inr hx))
    obtain ⟨m, hm, hmx⟩ := (hf (some x)).1 hfx
    obtain ⟨n, hn', hnx⟩ := (hg (some x)).1 hgx
    have hmne : m ≠ none := by
      intro hm0
      rw [hm0, α.map_point] at hmx
      contradiction
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hmne
    have hmn : some j = n := hα x _ _ hmx hnx
    exact (H.2.2.2.2.2 j).1.elim (fun hne => hne hm) (fun hne => hne (hmn.symm ▸ hn'))
  · intro hfx hgx hx
    obtain ⟨m, hm, hmx⟩ := (hh (some x)).1 hx
    have hfm : f.toFun m ≠ none := fun hz => hfx ((hf (some x)).2 ⟨m, hz, hmx⟩)
    have hgm : g.toFun m ≠ none := fun hz => hgx ((hg (some x)).2 ⟨m, hz, hmx⟩)
    have hmne : m ≠ none := by
      intro hm0
      exact hfm (hm0.symm ▸ f.map_point)
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hmne
    exact (H.2.2.2.2.2 j).2 hfm hgm hm

private theorem exists_cocartesianEdge_e₀ (hr : IsInfinityOperad r)
    (u : (Δ[1] : SSet.{u}) ⟶ O) (hu : IsInertEdge r u) (x : (KO r : SSet.{u}) _⦋0⦌)
    (hx : stdSimplex.δ 1 ≫ u = SSet.const ((e₀ r).app (op ⦋0⦌) x)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ 1 ≫ e = SSet.const x ∧ e ≫ e₀ r = u ∧
      IsCocartesianEdge (arrowEndpoint O 0) (e ≫ (KO r).ι) ∧ IsCocartesianEdge (e₀ r) e := by
  let A := (functionSpaceVertexEquiv Δ[1] O).symm x.val
  let a := Edge.mk' (SSet.yonedaEquiv A)
  have ha₀ : O.δ 1 a.edge = (e₀ r).app (op ⦋0⦌) x := by
    change O.δ 1 (SSet.yonedaEquiv A) = (evalAtVertex v0 O).app (op ⦋0⦌) x.val
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
    have h := evalAtVertex_functionSpaceVertexEquiv A v0
    rw [show functionSpaceVertexEquiv Δ[1] O A = x.val from Equiv.apply_symm_apply _ _] at h
    exact h.symm
  have hu₀ : O.δ 1 (SSet.yonedaEquiv u) = O.δ 1 a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const, ha₀]
  let f₀ := Edge.mk (SSet.yonedaEquiv u) hu₀
    (rfl : O.δ 0 (SSet.yonedaEquiv u) = O.δ 0 (SSet.yonedaEquiv u))
  have hf₀ : SSet.yonedaEquiv.symm f₀.edge = u := Equiv.symm_apply_apply _ _
  obtain ⟨M, N, δ, hδ, hδi⟩ := hu.1
  have h₀ : IsCocartesianLift r f₀ δ :=
    ⟨(symm_edge_comp_eq_nerveEdge_iff f₀ δ).1 (hf₀.symm ▸ hδ), hf₀.symm ▸ hu.2⟩
  obtain ⟨α, ha⟩ := exists_edgeOver a h₀.1.source (ComposableArrows.ext₀ rfl)
  obtain ⟨L, β, γ, y', b, f₁, σ, hb, h₁, hγ, hk, hs, hc⟩ :=
    exists_cocartesianSourceSquare hr hδi ha h₀
  have hsemiA : SemiInertEdgeMap r (SSet.yonedaEquiv.symm a.edge) := by
    rw [show SSet.yonedaEquiv.symm a.edge = A from Equiv.symm_apply_apply _ _]
    exact (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hsemiB := semiInertEdgeMap_of_inertSourceSquare hs (hf₀.symm ▸ hu)
    (isInertEdge_of_lift h₁ hγ) hsemiA
  have hsource : (curry σ).app (op ⦋0⦌) v0 = x.val := by
    apply (functionSpaceVertexEquiv Δ[1] O).symm.injective
    exact (curry_source_eq hs).trans (Equiv.symm_apply_apply _ _)
  have hrange : Subcomplex.range (curry σ) ≤ KO r := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm
      ((curry σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
    rw [ColimitPreservingBifunctors.sliceLeft_curry]
    fin_cases i
    · change SemiInertEdgeMap r (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v0) ≫ σ)
      rw [← hs.left]
      exact hsemiA
    · change SemiInertEdgeMap r (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v1) ≫ σ)
      rw [← hs.right]
      exact hsemiB
  let e := Subcomplex.lift (curry σ) hrange
  have hι : e ≫ (KO r).ι = curry σ := Subcomplex.lift_ι _ _
  refine ⟨e, ?_, ?_, hι.symm ▸ hc, ?_⟩
  · apply (cancel_mono (KO r).ι).1
    rw [Category.assoc, hι, stdSimplex.δ_one_eq_const, SSet.const_comp, hsource, SSet.const_comp]
    rfl
  · rw [e₀, ← Category.assoc, hι, comp_evalAtVertex, uncurry_curry, ← hs.top]
    exact hf₀
  · change IsCocartesianEdge ((KO r).ι ≫ arrowEndpoint O 0) e
    exact HigherAlgebra.Operads.isCocartesianEdge_comp _ _ _
      (isCocartesianEdge_fullSubcategory_ι e) (hι.symm ▸ hc)

/-- Condition (5) of HA 3.3.3.18. Source evaluation over an inert diagram is a
coCartesian fibration. In particular this applies to the inert squares of the
categorical pattern. -/
theorem isCocartesianFibration_source_of_inert (hr : IsInfinityOperad r)
    {D : SSet.{u}} (d : D ⟶ O)
    (hd : ∀ e : (Δ[1] : SSet.{u}) ⟶ D, IsInertEdge r (e ≫ d)) :
    IsCocartesianFibration (pullback.snd (e₀ r) d) := by
  let : InnerFibration (arrowEndpoint O 0) := innerFibration_arrowSource O
  let : InnerFibration (evalAtVertex v0 O) := innerFibration_arrowSource O
  let : InnerFibration (e₀ r) := innerFibration_fullSubcategory_ι_comp
  let q := pullback.snd (e₀ r) d
  let a := pullback.fst (e₀ r) d
  have sq : IsPullback a q (e₀ r) d := IsPullback.of_hasPullback _ _
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge q).2 ⟨
    (innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations _)), ?_⟩
  intro u x hx
  let v := SSet.yonedaEquiv (x ≫ a)
  have hv : x ≫ a = SSet.const v := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hsrc : stdSimplex.δ 1 ≫ u ≫ d = SSet.const ((e₀ r).app (op ⦋0⦌) v) := by
    rw [← Category.assoc, ← hx, Category.assoc, ← sq.w, ← Category.assoc, hv, SSet.const_comp]
  obtain ⟨u', hs, hu', -, hc⟩ := exists_cocartesianEdge_e₀ hr (u ≫ d) (hd u) v hsrc
  let l := sq.lift u' u hu'
  refine ⟨l, ?_, sq.lift_snd _ _ _, ?_⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, hs, hv]
    · rw [Category.assoc, sq.lift_snd, hx]
  · exact HigherToposTheory.isCocartesianEdge_of_isPullback sq l
      (show IsCocartesianEdge (e₀ r) (l ≫ a) by rwa [sq.lift_fst])

private theorem isCocartesianEdge_arrowSource_of_KO (hr : IsInfinityOperad r)
    {u : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})}
    (h₀ : IsInertEdge r (u ≫ e₀ r)) (hu : IsCocartesianEdge (e₀ r) u) :
    IsCocartesianEdge (arrowEndpoint O 0) (u ≫ (KO r).ι) := by
  let : (Arr O).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : InnerFibration (evalAtVertex v0 O) := innerFibration_arrowSource O
  let f := Edge.mk' (SSet.yonedaEquiv u)
  let x := ((KO r : SSet.{u}).δ 1 f.edge)
  have hs : stdSimplex.δ 1 ≫ (u ≫ e₀ r) = SSet.const ((e₀ r).app (op ⦋0⦌) x) := by
    rw [← Category.assoc, ← show SSet.yonedaEquiv.symm f.edge = u from Equiv.symm_apply_apply _ _,
      f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  obtain ⟨g, hg, hg₀, hcc, -⟩ := exists_cocartesianEdge_e₀ hr (u ≫ e₀ r) h₀ x hs
  let g' : Edge x ((KO r : SSet.{u}).δ 0 (SSet.yonedaEquiv g)) :=
    Edge.mk (SSet.yonedaEquiv g)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hg, SSet.yonedaEquiv_const]) rfl
  have hcc' : IsCocartesianEdge (evalAtVertex v0 O)
      (SSet.yonedaEquiv.symm (g'.map (KO r).ι).edge) := by
    change IsCocartesianEdge (arrowEndpoint O 0) (SSet.yonedaEquiv.symm
      ((KO r).ι.app (op ⦋1⦌) (SSet.yonedaEquiv g)))
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    exact hcc
  have hbase : (evalAtVertex v0 O).app (op ⦋1⦌) (g'.map (KO r).ι).edge =
      (evalAtVertex v0 O).app (op ⦋1⦌) (f.map (KO r).ι).edge :=
    congrArg SSet.yonedaEquiv hg₀
  have hf := (isCocartesianEdge_fullSubcategory_ι_comp_iff hcc' hbase
    (prop_fullSubcategory ((KO r : SSet.{u}).δ 0 (SSet.yonedaEquiv g)))).1
      (show IsCocartesianEdge (e₀ r) (SSet.yonedaEquiv.symm f.edge) from
        (Equiv.symm_apply_apply _ _).symm ▸ hu)
  change IsCocartesianEdge (arrowEndpoint O 0) (SSet.yonedaEquiv.symm
    ((KO r).ι.app (op ⦋1⦌) (SSet.yonedaEquiv u))) at hf
  rwa [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at hf

private theorem nerveArrowSquare_hasSides
    {A B : Arrow FinitePointed.{u}} (m : A ⟶ B) :
    IsSquareOf A.hom m.left m.right B.hom
      (uncurry (nerveEdge m ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom)) := by
  let U := nerveEdge m ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom
  have hchart : (nerveArrowCategoryIso FinitePointed.{u}).hom =
      ordinaryArrowNerveComparison FinitePointed.{u} := by
    rw [nerveArrowCategoryIso, Iso.trans_hom, arrowDiagramNerveIso, ordinaryArrowNerveComparison]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ColimitPreservingBifunctors.sliceLeft (uncurry U) v0 = _
    rw [ColimitPreservingBifunctors.sliceLeft_uncurry]
    dsimp only [U]
    rw [hchart]
    change (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve.{u}).symm
      ((ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌)
        ((nerveEdge m).app (op ⦋0⦌) v0)) = _
    rw [show (nerveEdge m).app (op ⦋0⦌) v0 = nerveVertex A from ComposableArrows.ext₀ rfl]
    rcases A with ⟨L, R, f⟩
    change (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve.{u}).symm
      ((ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌) (nerveVertex (Arrow.mk f))) =
        nerveEdge f
    rw [ordinaryArrowNerveComparison_vertex, ← functionSpaceVertexEquiv_eq_arrowVertex,
      Equiv.symm_apply_apply]
  · change CartesianMonoidalCategory.lift (SSet.const v0) (𝟙 _) ≫ uncurry U = _
    rw [← comp_evalAtVertex]
    change (nerveEdge m ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom) ≫
      arrowEndpoint FinitePointed.nerve.{u} 0 = _
    rw [Category.assoc, nerveArrowCategoryIso_hom_source]
    exact nerveEdge_comp_nerveMap _ _
  · change CartesianMonoidalCategory.lift (SSet.const v1) (𝟙 _) ≫ uncurry U = _
    rw [← comp_evalAtVertex]
    change (nerveEdge m ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom) ≫
      arrowEndpoint FinitePointed.nerve.{u} 1 = _
    rw [Category.assoc, nerveArrowCategoryIso_hom_target]
    exact nerveEdge_comp_nerveMap _ _
  · change ColimitPreservingBifunctors.sliceLeft (uncurry U) v1 = _
    rw [ColimitPreservingBifunctors.sliceLeft_uncurry]
    dsimp only [U]
    rw [hchart]
    change (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve.{u}).symm
      ((ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌)
        ((nerveEdge m).app (op ⦋0⦌) v1)) = _
    rw [show (nerveEdge m).app (op ⦋0⦌) v1 = nerveVertex B from ComposableArrows.ext₀ rfl]
    rcases B with ⟨L, R, f⟩
    change (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve.{u}).symm
      ((ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌) (nerveVertex (Arrow.mk f))) =
        nerveEdge f
    rw [ordinaryArrowNerveComparison_vertex, ← functionSpaceVertexEquiv_eq_arrowVertex,
      Equiv.symm_apply_apply]

private theorem e₀_cocartesian_transport
    (hr : IsInfinityOperad r) {A B : Arrow FinitePointed.{u}} {m : A ⟶ B}
    {e : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})}
    (h₀ : IsInertEdge r (e ≫ e₀ r)) (he : IsCocartesianEdge (e₀ r) e)
    (hm : (e ≫ (KO r).ι) ≫ (ihom (Δ[1] : SSet.{u})).map r =
      nerveEdge m ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom) :
    IsInertEdge r (e ≫ e₁ r) ∧ IsInert m.right ∧ atMostOnePreimage A.hom ∧
      HasInertPushoutKernel A.hom m.left m.right := by
  let u := e ≫ (KO r).ι
  let σ := uncurry u
  obtain ⟨a, f₀, f₁, b, hs⟩ := HigherAlgebra.Limits.exists_isSquareWithSides σ
  have hbase : IsSquareOf A.hom m.left m.right B.hom (σ ≫ r) := by
    rw [show σ ≫ r = uncurry (u ≫ (ihom (Δ[1] : SSet.{u})).map r) from
      (uncurry_natural_right _ _).symm, hm]
    exact nerveArrowSquare_hasSides m
  obtain ⟨ha, h₀', h₁, hb⟩ := (isSquareOf_comp_iff hs).1 hbase
  have h₀eq : SSet.yonedaEquiv.symm f₀.edge = e ≫ e₀ r := by
    rw [e₀, ← Category.assoc, comp_evalAtVertex]
    exact hs.top
  have h₁eq : SSet.yonedaEquiv.symm f₁.edge = e ≫ e₁ r := by
    rw [e₁, ← Category.assoc, comp_evalAtVertex]
    exact hs.bottom
  have h₀'' := (HigherAlgebra.Operad.isInertEdge_iff_of_edgeOver h₀').1 (h₀eq.symm ▸ h₀)
  have hu := isCocartesianEdge_arrowSource_of_KO hr h₀ he
  have hcc : IsCocartesianEdge (arrowEndpoint O 0) (curry σ) := by
    change IsCocartesianEdge (arrowEndpoint O 0) (curry (uncurry u))
    rwa [curry_uncurry]
  obtain ⟨hc, hi, hk⟩ := (isCocartesianEdge_source_iff hr ⟨h₀', h₀''.2⟩ h₀''.1
    ha hb h₁ hs).1 hcc
  refine ⟨h₁eq ▸ isInertEdge_of_lift hc hi, hi, ?_, hk⟩
  have hsemi : SemiInertEdgeMap r (SSet.yonedaEquiv.symm a.edge) := by
    have hv := prop_fullSubcategory (e.app (op ⦋0⦌) v0)
    change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm
      (u.app (op ⦋0⦌) v0)) at hv
    rw [← curry_uncurry u] at hv
    rw [← curry_source_eq hs]
    exact hv
  have hα := ((semiInertEdgeMap_iff_isSemiInertEdge a).1 hsemi).1
  rwa [show r.app (op ⦋1⦌) a.edge = ComposableArrows.mk₁ A.hom from ha] at hα

private abbrev FinSquare (C : Type u) [SmallCategory C] := SquarePoset.{u} ⥤ C

private abbrev square00 : SquarePoset.{u} := ⟨(0, 0)⟩
private abbrev square10 : SquarePoset.{u} := ⟨(1, 0)⟩
private abbrev square01 : SquarePoset.{u} := ⟨(0, 1)⟩
private abbrev square11 : SquarePoset.{u} := ⟨(1, 1)⟩

private abbrev squareTop : square00.{u} ⟶ square10.{u} :=
  homOfLE ⟨by decide, by decide⟩

private abbrev squareLeft : square00.{u} ⟶ square01.{u} :=
  homOfLE ⟨by decide, by decide⟩

private abbrev squareRight : square10.{u} ⟶ square11.{u} :=
  homOfLE ⟨by decide, by decide⟩

private abbrev squareBottom : square01.{u} ⟶ square11.{u} :=
  homOfLE ⟨by decide, by decide⟩

private abbrev squareNerveEdge {i j : SquarePoset.{u}} (m : i ⟶ j) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := nerveEdge m ≫ squareIsoNerve.inv

private theorem squareNerveEdge_image {C : Type u} [SmallCategory C] (F : FinSquare C)
    {i j : SquarePoset.{u}} (m : i ⟶ j) :
    squareNerveEdge m ≫ squareIsoNerve.hom ≫ nerveMap F = nerveEdge (F.map m) := by
  rw [squareNerveEdge, Category.assoc, Iso.inv_hom_id_assoc]
  exact nerveEdge_comp_nerveMap F m

private theorem isSquareOf_nerveMap (F : FinSquare FinitePointed.{u}) :
    IsSquareOf (F.map squareTop) (F.map squareLeft) (F.map squareRight) (F.map squareBottom)
      (squareIsoNerve.hom ≫ nerveMap F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | change CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v0) ≫
        squareIsoNerve.hom ≫ nerveMap F = _
    | change CartesianMonoidalCategory.lift (SSet.const v0) (𝟙 _) ≫
        squareIsoNerve.hom ≫ nerveMap F = _
    | change CartesianMonoidalCategory.lift (SSet.const v1) (𝟙 _) ≫
        squareIsoNerve.hom ≫ nerveMap F = _
    | change CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v1) ≫
        squareIsoNerve.hom ≫ nerveMap F = _
  all_goals
    rw [← Category.assoc]
    refine Eq.trans (congrArg (· ≫ nerveMap F) ?_) (nerveEdge_comp_nerveMap F _)
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    · apply Subsingleton.elim

private theorem inertPushoutSquare_of_common_image
    {M N K L M' N' K' L' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ K}
    {h : N ⟶ L} {k : K ⟶ L} {f' : M' ⟶ N'} {g' : M' ⟶ K'} {h' : N' ⟶ L'} {k' : K' ⟶ L'}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}
    (hs : IsSquareOf f g h k σ) (hs' : IsSquareOf f' g' h' k' σ)
    (H : FinitePointed.IsInertPushoutSquare f g h k) :
    FinitePointed.IsInertPushoutSquare f' g' h' k' := by
  have eq {A B A' B' : FinitePointed.{u}} {a : A ⟶ B} {b : A' ⟶ B'}
      (e : nerveEdge a = nerveEdge b) : Arrow.mk a = Arrow.mk b :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective e)
  have hf := eq (hs.1.symm.trans hs'.1)
  have hk := eq (hs.2.2.2.symm.trans hs'.2.2.2)
  obtain rfl : M = M' := congrArg Arrow.left hf
  obtain rfl : N = N' := congrArg Arrow.right hf
  obtain rfl : K = K' := congrArg Arrow.left hk
  obtain rfl : L = L' := congrArg Arrow.right hk
  obtain rfl := (Arrow.mk_inj _ _).1 hf
  obtain rfl := (Arrow.mk_inj _ _).1 hk
  obtain rfl := (Arrow.mk_inj _ _).1 (eq (hs.2.1.symm.trans hs'.2.1))
  obtain rfl := (Arrow.mk_inj _ _).1 (eq (hs.2.2.1.symm.trans hs'.2.2.1))
  exact H

omit [O.Quasicategory] in
private theorem exists_arrowDiagram (F : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (KO r : SSet.{u})) :
    ∃ A : FinSquare (Arrow FinitePointed.{u}),
      squareIsoNerve.hom ≫ nerveMap A ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom =
        F ≫ (KO r).ι ≫ (ihom (Δ[1] : SSet.{u})).map r := by
  let i := nerveArrowCategoryIso FinitePointed.{u}
  let p := (KO r).ι ≫ (ihom (Δ[1] : SSet.{u})).map r
  let a := squareIsoNerve.inv ≫ F ≫ p ≫ i.inv
  let A := (nerveFunctor.preimage (X := Cat.of SquarePoset.{u})
    (Y := Cat.of (Arrow FinitePointed.{u})) a).toFunctor
  have hA : nerveMap A = a := nerveFunctor.map_preimage _
  refine ⟨A, ?_⟩
  rw [hA, ← Category.assoc]
  change squareIsoNerve.hom ≫ (squareIsoNerve.inv ≫ F ≫ p ≫ i.inv) ≫ i.hom = F ≫ p
  simp only [Category.assoc]
  rw [← Category.assoc squareIsoNerve.hom, Iso.hom_inv_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

private theorem isInertPushoutSquare_target_of_section
    (hr : IsInfinityOperad r)
    (F : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (KO r : SSet.{u}))
    (h₀ : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsInertEdge r (a ≫ F ≫ e₀ r))
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsCocartesianEdge (e₀ r) (a ≫ F))
    {M N K L : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ K} {h : N ⟶ L} {k : K ⟶ L}
    (H : FinitePointed.IsInertPushoutSquare f g h k)
    (hs : IsSquareOf f g h k (F ≫ e₀ r ≫ r)) :
    ∃ (M' N' K' L' : FinitePointed.{u}) (f' : M' ⟶ N') (g' : M' ⟶ K')
      (h' : N' ⟶ L') (k' : K' ⟶ L'),
      FinitePointed.IsInertPushoutSquare f' g' h' k' ∧
        IsSquareOf f' g' h' k' (F ≫ e₁ r ≫ r) := by
  obtain ⟨A, hA⟩ := exists_arrowDiagram F
  let A₀ := A ⋙ Arrow.leftFunc
  let A₁ := A ⋙ Arrow.rightFunc
  have hb₀ : squareIsoNerve.hom ≫ nerveMap A₀ = F ≫ e₀ r ≫ r := by
    calc
      squareIsoNerve.hom ≫ nerveMap A₀ =
          (squareIsoNerve.hom ≫ nerveMap A ≫ (nerveArrowCategoryIso _).hom) ≫
            arrowEndpoint FinitePointed.nerve.{u} 0 := by
        simp only [Category.assoc, nerveArrowCategoryIso_hom_source]
        rfl
      _ = _ := by
        rw [hA]
        simp only [Category.assoc, e₀, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
        rfl
  have hb₁ : squareIsoNerve.hom ≫ nerveMap A₁ = F ≫ e₁ r ≫ r := by
    calc
      squareIsoNerve.hom ≫ nerveMap A₁ =
          (squareIsoNerve.hom ≫ nerveMap A ≫ (nerveArrowCategoryIso _).hom) ≫
            arrowEndpoint FinitePointed.nerve.{u} 1 := by
        simp only [Category.assoc, nerveArrowCategoryIso_hom_target]
        rfl
      _ = _ := by
        rw [hA]
        simp only [Category.assoc, e₁, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
        rfl
  have H₀ := inertPushoutSquare_of_common_image hs (hb₀ ▸ isSquareOf_nerveMap A₀) H
  have step {i j : SquarePoset.{u}} (a : i ⟶ j) :
      IsInert (A.map a).right ∧ atMostOnePreimage (A.obj i).hom ∧
        HasInertPushoutKernel (A.obj i).hom (A.map a).left (A.map a).right := by
    let e := squareNerveEdge a
    have ha : ((e ≫ F) ≫ (KO r).ι) ≫ (ihom (Δ[1] : SSet.{u})).map r =
        nerveEdge (A.map a) ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom := by
      calc
        ((e ≫ F) ≫ (KO r).ι) ≫ (ihom (Δ[1] : SSet.{u})).map r =
            (e ≫ squareIsoNerve.hom ≫ nerveMap A) ≫ (nerveArrowCategoryIso _).hom := by
          simpa only [Category.assoc] using congrArg (e ≫ ·) hA.symm
        _ = _ := congrArg (· ≫ (nerveArrowCategoryIso _).hom) (squareNerveEdge_image A a)
    exact (e₀_cocartesian_transport hr
      (show IsInertEdge r ((e ≫ F) ≫ e₀ r) by rw [Category.assoc]; exact h₀ e) (hc e) ha).2
  have hTop := step squareTop
  have hLeft := step squareLeft
  have hRight := step squareRight
  have hBottom := step squareBottom
  have hDiag := step (squareTop ≫ squareRight)
  have w : A₁.map squareTop ≫ A₁.map squareRight =
      A₁.map squareLeft ≫ A₁.map squareBottom := by
    rw [← A₁.map_comp, ← A₁.map_comp]
    exact congrArg A₁.map (Subsingleton.elim _ _)
  refine ⟨_, _, _, _, _, _, _, _, isInertPushoutSquare_of_transport H₀ hTop.2.1 w
    hTop.1 hLeft.1 hRight.1 hBottom.1 hTop.2.2 hLeft.2.2 ?_, hb₁ ▸ isSquareOf_nerveMap A₁⟩
  rw [A.map_comp] at hDiag
  exact hDiag.2.2

private theorem isCocartesianEdge_source_of_pullback
    (hr : IsInfinityOperad r) {D : SSet.{u}} [D.Quasicategory] (d : D ⟶ O)
    {u : (Δ[1] : SSet.{u}) ⟶ pullback (e₀ r) d}
    (h₀ : IsInertEdge r ((u ≫ pullback.snd (e₀ r) d) ≫ d))
    (hu : IsCocartesianEdge (pullback.snd (e₀ r) d) u) :
    IsCocartesianEdge (e₀ r) (u ≫ pullback.fst (e₀ r) d) := by
  let a := pullback.fst (e₀ r) d
  let q := pullback.snd (e₀ r) d
  have sq : IsPullback a q (e₀ r) d := IsPullback.of_hasPullback _ _
  let l := Edge.mk' (SSet.yonedaEquiv u)
  let x := a.app (op ⦋0⦌) ((pullback (e₀ r) d).δ 1 l.edge)
  have heq : (u ≫ q) ≫ d = (u ≫ a) ≫ e₀ r := by
    rw [Category.assoc, Category.assoc, sq.w]
  have hsrc : stdSimplex.δ 1 ≫ ((u ≫ q) ≫ d) = SSet.const ((e₀ r).app (op ⦋0⦌) x) := by
    rw [heq, ← Category.assoc, ← Category.assoc,
      ← show SSet.yonedaEquiv.symm l.edge = u from Equiv.symm_apply_apply _ _,
      l.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.const_comp]
    rfl
  obtain ⟨g, hgsrc, hg, -, hgc⟩ := exists_cocartesianEdge_e₀ hr ((u ≫ q) ≫ d) h₀ x hsrc
  let g' : Edge x ((KO r : SSet.{u}).δ 0 (SSet.yonedaEquiv g)) :=
    Edge.mk (SSet.yonedaEquiv g)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hgsrc, SSet.yonedaEquiv_const]) rfl
  let : InnerFibration (evalAtVertex v0 O) := innerFibration_arrowSource O
  let : InnerFibration (e₀ r) := innerFibration_fullSubcategory_ι_comp
  have hbase : (e₀ r).app (op ⦋1⦌) g'.edge = d.app (op ⦋1⦌) (q.app (op ⦋1⦌) l.edge) :=
    congrArg SSet.yonedaEquiv hg
  have hu' : IsCocartesianEdge q (SSet.yonedaEquiv.symm l.edge) :=
    (Equiv.symm_apply_apply _ _).symm ▸ hu
  have hgc' : IsCocartesianEdge (e₀ r) (SSet.yonedaEquiv.symm g'.edge) :=
    (Equiv.symm_apply_apply _ _).symm ▸ hgc
  have H := isCocartesianEdge_map_of_isPullback sq l hu' g' hgc' hbase
  change IsCocartesianEdge (e₀ r)
    (SSet.yonedaEquiv.symm (a.app (op ⦋1⦌) (SSet.yonedaEquiv u))) at H
  rwa [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at H

private theorem isInertEdge_e₁_of_sourceCocartesian (hr : IsInfinityOperad r)
    {e : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u})}
    (h₀ : IsInertEdge r (e ≫ e₀ r)) (he : IsCocartesianEdge (e₀ r) e) :
    IsInertEdge r (e ≫ e₁ r) := by
  let i := nerveArrowCategoryIso FinitePointed.{u}
  let b := (e ≫ (KO r).ι) ≫ (ihom (Δ[1] : SSet.{u})).map r
  let m := ComposableArrows.arrowEquiv (SSet.yonedaEquiv (b ≫ i.inv))
  have hm : nerveEdge m.hom = b ≫ i.inv := by
    exact (congrArg SSet.yonedaEquiv.symm (Equiv.symm_apply_apply ComposableArrows.arrowEquiv _)).trans
      (Equiv.symm_apply_apply _ _)
  exact (e₀_cocartesian_transport hr h₀ he (by
    change b = nerveEdge m.hom ≫ i.hom
    rw [hm, Category.assoc, Iso.inv_hom_id, Category.comp_id])).1

private theorem source_cocartesianSection_edges
    (hr : IsInfinityOperad r) {D : SSet.{u}} [D.Quasicategory] (d : D ⟶ O)
    (hd : ∀ a : (Δ[1] : SSet.{u}) ⟶ D, IsInertEdge r (a ≫ d))
    (s : D ⟶ pullback (e₀ r) d) (hs : s ≫ pullback.snd (e₀ r) d = 𝟙 _)
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ D,
      IsCocartesianEdge (pullback.snd (e₀ r) d) (a ≫ s)) (a : (Δ[1] : SSet.{u}) ⟶ D) :
    IsInertEdge r (a ≫ s ≫ pullback.fst (e₀ r) d ≫ e₀ r) ∧
      IsCocartesianEdge (e₀ r) (a ≫ s ≫ pullback.fst (e₀ r) d) := by
  have heq : ((a ≫ s) ≫ pullback.snd (e₀ r) d) ≫ d = a ≫ d := by
    rw [Category.assoc a, hs, Category.comp_id]
  have h'a : IsInertEdge r (((a ≫ s) ≫ pullback.snd (e₀ r) d) ≫ d) :=
    heq.symm ▸ hd a
  have ha := isCocartesianEdge_source_of_pullback hr d h'a (hc a)
  refine ⟨?_, by simpa only [Category.assoc] using ha⟩
  rw [pullback.condition, ← Category.assoc s, hs, Category.id_comp]
  exact hd a

/-- Condition (6) of HA 3.3.3.18. Evaluating a coCartesian section at the target gives
an inert square over an inert pushout square. -/
theorem targetSquare_of_cocartesianSection
    (hr : IsInfinityOperad r) (d : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O)
    (hd : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsInertEdge r (a ≫ d))
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ pullback (e₀ r) d)
    (hs : s ≫ pullback.snd (e₀ r) d = 𝟙 _)
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1],
      IsCocartesianEdge (pullback.snd (e₀ r) d) (a ≫ s))
    {M N K L : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ K} {h : N ⟶ L} {k : K ⟶ L}
    (H : FinitePointed.IsInertPushoutSquare f g h k) (hσ : IsSquareOf f g h k (d ≫ r)) :
    let d' := s ≫ pullback.fst (e₀ r) d ≫ e₁ r
    (∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsInertEdge r (a ≫ d')) ∧
      ∃ (M' N' K' L' : FinitePointed.{u}) (f' : M' ⟶ N') (g' : M' ⟶ K')
        (h' : N' ⟶ L') (k' : K' ⟶ L'),
        FinitePointed.IsInertPushoutSquare f' g' h' k' ∧ IsSquareOf f' g' h' k' (d' ≫ r) := by
  let : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_tensorSquare _
  have he := source_cocartesianSection_edges hr d hd s hs hc
  let F := s ≫ pullback.fst (e₀ r) d
  have hF : F ≫ e₀ r = d := by
    change (s ≫ pullback.fst (e₀ r) d) ≫ e₀ r = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  refine ⟨fun a => ?_, ?_⟩
  · have h' := isInertEdge_e₁_of_sourceCocartesian hr
      ((Category.assoc a F (e₀ r)).symm ▸ (he a).1) (he a).2
    simpa only [F, Category.assoc] using h'
  · have w := isInertPushoutSquare_target_of_section hr F (fun a => (he a).1)
        (fun a => (he a).2) H (by rwa [← Category.assoc, hF])
    simpa only [F, Category.assoc] using w

private theorem isInertEdge_last_iff_long_of_first
    {σ : (Δ[2] : SSet.{u}) ⟶ O}
    (hf : IsInertEdge r (stdSimplex.δ 2 ≫ σ)) :
    IsInertEdge r (stdSimplex.δ 0 ≫ σ) ↔ IsInertEdge r (stdSimplex.δ 1 ≫ σ) := by
  let t : HigherAlgebra.Quasicategories.IsTriangle (stdSimplex.δ 2 ≫ σ)
      (stdSimplex.δ 0 ≫ σ) (stdSimplex.δ 1 ≫ σ) := ⟨σ, rfl, rfl, rfl⟩
  obtain ⟨x, y, z, f, g, h, ef, eg, eh, ⟨T⟩⟩ := t.exists_edges
  rw [← eg, ← eh]
  exact (HigherAlgebra.Operad.compare_composites T (ef.symm ▸ hf)).2.2

/-- Condition (8) of HA 3.3.3.18. The first edge of the triangle is coCartesian
over an inert edge. Cancellation of its inert evaluations compares the markings
of the second edge and the composite. -/
theorem isInertEdgeKO_last_iff_long
    (hr : IsInfinityOperad r) {D : SSet.{u}} [D.Quasicategory] (d : D ⟶ O)
    (hd : ∀ e : (Δ[1] : SSet.{u}) ⟶ D, IsInertEdge r (e ≫ d))
    {σ : (Δ[2] : SSet.{u}) ⟶ pullback (e₀ r) d}
    (hσ : IsCocartesianEdge (pullback.snd (e₀ r) d) (stdSimplex.δ 2 ≫ σ)) :
    IsInertEdgeKO r ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst (e₀ r) d) ↔
      IsInertEdgeKO r ((stdSimplex.δ 1 ≫ σ) ≫ pullback.fst (e₀ r) d) := by
  let a := pullback.fst (e₀ r) d
  let q := pullback.snd (e₀ r) d
  let f := stdSimplex.δ 2 ≫ σ
  have h₀ : IsInertEdge r ((f ≫ q) ≫ d) := hd (f ≫ q)
  have h₀' : IsInertEdge r ((f ≫ a) ≫ e₀ r) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact h₀
  have hc := isCocartesianEdge_source_of_pullback hr d h₀ hσ
  have h₁' := isInertEdge_e₁_of_sourceCocartesian hr h₀' hc
  have k₀ := isInertEdge_last_iff_long_of_first
    (σ := σ ≫ a ≫ e₀ r) (by simpa only [f, Category.assoc] using h₀')
  have k₁ := isInertEdge_last_iff_long_of_first
    (σ := σ ≫ a ≫ e₁ r) (by simpa only [f, Category.assoc] using h₁')
  simpa only [IsInertEdgeKO, Category.assoc] using (and_congr k₀ k₁)

/-- Lift a coherent cylinder while keeping its prescribed restriction fixed. -/
private theorem lift_coherentCylinder_fixed {A B C O : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : C ⟶ O) (hq : categoricalFibrations q) (s : B ⟶ C) {t : A ⟶ C}
    (hst : i ≫ s = t) (H : B ⊗ coherentIso ⟶ O)
    (h₀ : lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = s ≫ q)
    (hA : (i ▷ coherentIso) ≫ H = fst _ _ ≫ t ≫ q) :
    ∃ L : B ⊗ coherentIso ⟶ C,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ L = s ∧
        (i ▷ coherentIso) ≫ L = fst _ _ ≫ t ∧ L ≫ q = H := by
  let j := coherentIso.sourceInclusion.{u}
  let : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hP : Mono P.ι := mono_pushoutProduct P
  have hj : categoricalEquivalences j := coherentIso.categoricalEquivalence_sourceInclusion
  have hi : Mono (((curriedTensor SSet.{u}).map i).app (Δ[0] : SSet.{u})) :=
    inferInstanceAs (Mono ((tensorRight (Δ[0] : SSet.{u})).map i))
  have hp : categoricalEquivalences P.inl :=
    categoricalEquivalences_of_isPushout_of_mono P.isPushout.flip (hj.whiskerLeft A)
  have hp' : categoricalEquivalences P.ι := categoricalEquivalences.of_precomp P.inl P.ι hp
    (by rw [P.inl_ι]; exact hj.whiskerLeft B)
  let a := fst B (Δ[0] : SSet.{u}) ≫ s
  let b := fst A coherentIso.{u} ≫ t
  have hab : (i ▷ (Δ[0] : SSet.{u})) ≫ a = (A ◁ j) ≫ b := by
    rw [show a = fst B (Δ[0] : SSet.{u}) ≫ s from rfl,
      show b = fst A coherentIso.{u} ≫ t from rfl,
      whiskerRight_fst_assoc, whiskerLeft_fst_assoc, hst]
  have hj₀ : (B ◁ j) = fst B (Δ[0] : SSet.{u}) ≫ lift (𝟙 B) (SSet.const coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [j, coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  have sq : CommSq (P.isPushout.desc a b hab) P.ι q H := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      change fst B (Δ[0] : SSet.{u}) ≫ s ≫ q = (B ◁ j) ≫ H
      rw [hj₀, Category.assoc, h₀]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      change fst A coherentIso.{u} ≫ t ≫ q = (i ▷ coherentIso) ≫ H
      exact hA.symm⟩
  obtain ⟨L⟩ := ((hq P.ι ⟨hP, hp'⟩).sq_hasLift sq).exists_lift
  have hl : (B ◁ j) ≫ L.l = a := by
    exact (congrArg (· ≫ L.l) P.inl_ι).symm.trans (by
      rw [Category.assoc, L.fac_left, P.isPushout.inl_desc])
  have hr : (i ▷ coherentIso) ≫ L.l = b := by
    exact (congrArg (· ≫ L.l) P.inr_ι).symm.trans (by
      rw [Category.assoc, L.fac_left, P.isPushout.inr_desc])
  refine ⟨L.l, ?_, hr, L.fac_right⟩
  have epi : Epi (fst B (Δ[0] : SSet.{u})) := by
    let : IsIso (fst B (Δ[0] : SSet.{u})) :=
      ⟨lift (𝟙 B) (stdSimplex.isTerminalObj₀.from _), CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
        (stdSimplex.isTerminalObj₀.hom_ext _ _), lift_fst _ _⟩
    infer_instance
  apply (cancel_epi (fst B (Δ[0] : SSet.{u}))).1
  rw [← Category.assoc, ← hj₀]
  exact hl

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private abbrev ModuleCorner := (Λ[2, 2] : SSet.{u})

private def moduleSquareIso : simplicialLeftCone ModuleCorner.{u} ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  horn22LeftConeIsoSquare

private theorem moduleCorner_in_square :
    simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ moduleSquareIso.hom = bookCospanInSquare :=
  rfl

/-- Inertness and the finite pointed shape of a square, indexed by its left cone. -/
private def IsModuleLimitCone {Y : SSet.{u}} (p : Y ⟶ FinitePointed.nerve.{u})
    (d : simplicialLeftCone ModuleCorner.{u} ⟶ Y) : Prop :=
  (∀ a : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u}, IsInertEdge p (a ≫ d)) ∧
    ∃ (M N K L : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ K) (h : N ⟶ L) (k : K ⟶ L),
      FinitePointed.IsInertPushoutSquare f g h k ∧
        IsSquareOf f g h k (moduleSquareIso.inv ≫ d ≫ p)

open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses

private theorem isRelativeLimitDiagram_of_moduleCone
    {Y : SSet.{u}} {p : Y ⟶ FinitePointed.nerve.{u}}
    (h : HasRelativeLimitSquares p p) {d : simplicialLeftCone ModuleCorner.{u} ⟶ Y}
    (hd : IsModuleLimitCone p d) : IsRelativeLimitDiagram p d := by
  obtain ⟨hi, M, N, K, L, f, g, h', k, H, hs⟩ := hd
  let b := moduleSquareIso.inv ≫ d
  have hcc (a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
      IsCocartesianEdge p (a ≫ b) :=
    (show IsInertEdge p (a ≫ b) by
      rw [show a ≫ b = (a ≫ moduleSquareIso.inv) ≫ d from (Category.assoc _ _ _).symm]
      exact hi _).2
  have hb := h M N K L f g h' k H (b ≫ p) b (by
    change IsSquareOf f g h' k ((moduleSquareIso.inv ≫ d) ≫ p)
    rwa [Category.assoc]) rfl
    (by simpa only [squareTopEdge, Category.id_comp, Category.comp_id] using hcc (squareTopEdge (𝟙 _)))
    (by simpa only [squareLeftEdge, Category.id_comp, Category.comp_id] using hcc (squareLeftEdge (𝟙 _)))
    (by simpa only [squareRightEdge, Category.id_comp, Category.comp_id] using hcc (squareRightEdge (𝟙 _)))
    (by simpa only [squareBottomEdge, Category.id_comp, Category.comp_id] using hcc (squareBottomEdge (𝟙 _)))
  change IsRelativeLimitDiagram p (moduleSquareIso.hom ≫
    moduleSquareIso.inv ≫ d) at hb
  rwa [Iso.hom_inv_id_assoc] at hb

omit [O.Quasicategory] [C.Quasicategory] in
private theorem isModuleLimitCone_lift
    {d : simplicialLeftCone ModuleCorner.{u} ⟶ O}
    {s : simplicialLeftCone ModuleCorner.{u} ⟶ C}
    (hs : s ≫ q = d) (hd : IsModuleLimitCone r d)
    (h : ∀ a : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u},
      IsInertEdge (q ≫ r) (a ≫ s)) : IsModuleLimitCone (q ≫ r) s := by
  refine ⟨h, ?_⟩
  have eq : moduleSquareIso.inv ≫ s ≫ q ≫ r = moduleSquareIso.inv ≫ d ≫ r := by
    rw [← Category.assoc s q, hs]
  rw [eq]
  exact hd.2

omit [C.Quasicategory] in
private theorem isRelativeLimitDiagram_of_lift_moduleCone
    (hq : IsOperadFibration (q ≫ r) r q)
    (hC : IsGeneralizedOperad (q ≫ r)) (hO : IsGeneralizedOperad r)
    {d : simplicialLeftCone ModuleCorner.{u} ⟶ O}
    {s : simplicialLeftCone ModuleCorner.{u} ⟶ C}
    (hs : s ≫ q = d) (hd : IsModuleLimitCone r d)
    (h : ∀ a : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u},
      IsInertEdge (q ≫ r) (a ≫ s)) : IsRelativeLimitDiagram q s := by
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  exact (isRelativeLimitDiagram_iff_comp q r (hs.symm ▸
    isRelativeLimitDiagram_of_moduleCone hO.2.2 hd)).2
      (isRelativeLimitDiagram_of_moduleCone hC.2.2 (isModuleLimitCone_lift hs hd h))

/-- Strict lifting of an inert corner across a fibration of generalized operads,
over the specified inert square of the target. -/
private theorem extends_moduleCorner
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hO : IsGeneralizedOperad r) {d : simplicialLeftCone ModuleCorner.{u} ⟶ O}
    (hd : IsModuleLimitCone r d)
    (t : ModuleCorner.{u} ⟶ C)
    (ht : t ≫ q = simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ d)
    (hti : ∀ e : (Δ[1] : SSet.{u}) ⟶ ModuleCorner.{u}, IsInertEdge (q ≫ r) (e ≫ t)) :
    ∃ s : simplicialLeftCone ModuleCorner.{u} ⟶ C, s ≫ q = d ∧
      simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ s = t ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u},
          IsInertEdge (q ≫ r) (e ≫ s) := by
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let : InnerFibration (q ≫ r) := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  let ι := simplicialLeftConeDiagram.app ModuleCorner.{u}
  let p := q ≫ r
  let b := moduleSquareIso.inv ≫ d ≫ r
  let : Mono ι := mono_simplicialLeftConeDiagram _
  have hExt := (hasPullbackFibers_iff hC.1 hC.2.2).1 hC.2.1
  obtain ⟨M, N, K, L, f, g, h, k, hshape, hs⟩ := hd.2
  have hb : t ≫ p = bookCospanInSquare ≫ b := by
    have eq : bookCospanInSquare ≫ moduleSquareIso.inv = ι := by
      rw [← moduleCorner_in_square, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [p, b]
    rw [← Category.assoc t, ht, ← Category.assoc bookCospanInSquare, eq, Category.assoc]
  obtain ⟨c, hc, hcc, hct⟩ := hExt.exists_extension hshape hs hb (fun e => (hti e).2)
  let s : simplicialLeftCone ModuleCorner.{u} ⟶ C := moduleSquareIso.hom ≫ c
  have hst : ι ≫ s = t := by
    rw [show s = moduleSquareIso.hom ≫ c from rfl, ← Category.assoc,
      moduleCorner_in_square, hct]
  have hsr : s ≫ p = d ≫ r := by
    rw [show s = moduleSquareIso.hom ≫ c from rfl, Category.assoc, hc,
      ← Category.assoc moduleSquareIso.hom, Iso.hom_inv_id, Category.id_comp]
  have hsi (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u}) :
      IsInertEdge p (e ≫ s) := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hsr, ← Category.assoc]
      exact (hd.1 e).1
    · change IsCocartesianEdge p (e ≫ moduleSquareIso.hom ≫ c)
      rw [← Category.assoc]
      exact hcc (e ≫ moduleSquareIso.hom)
  have hsq : IsModuleLimitCone r (s ≫ q) := by
    refine ⟨fun e => ?_, ?_⟩
    · rw [← Category.assoc]
      exact hq.1.2 _ (hsi e)
    · have eq : moduleSquareIso.inv ≫ (s ≫ q) ≫ r = moduleSquareIso.inv ≫ d ≫ r := by
        rw [Category.assoc s, ← show p = q ≫ r from rfl, hsr]
      rw [eq]
      exact hd.2
  obtain ⟨H, h₀, h₁, hA, -⟩ := exists_homotopy_of_isRelativeLimitDiagram r
    (isRelativeLimitDiagram_of_moduleCone hO.2.2 hsq)
    (isRelativeLimitDiagram_of_moduleCone hO.2.2 hd)
    (by rw [← Category.assoc, hst, ht]) hsr
  have hA' : (ι ▷ coherentIso) ≫ H = fst _ _ ≫ t ≫ q := by
    rw [hA]
    change fst ModuleCorner.{u} coherentIso ≫ ι ≫ s ≫ q = _
    rw [← Category.assoc ι s, hst]
  obtain ⟨L, hL₀, hLA, hLq⟩ := lift_coherentCylinder_fixed ι q
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2)
    s hst H h₀ hA'
  let s' := lift (𝟙 (simplicialLeftCone ModuleCorner.{u})) (SSet.const coherentIso.x₁) ≫ L
  have hsq' : s' ≫ q = d := by rw [show s' = _ from rfl, Category.assoc, hLq, h₁]
  refine ⟨s', hsq', ?_, fun e => ?_⟩
  · have hi : ι ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) =
        lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ (ι ▷ coherentIso) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    change ι ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ L = t
    rw [← Category.assoc, hi, Category.assoc, hLA, lift_fst_assoc, Category.id_comp]
  · let j := SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge
    let η : SSet.Homotopy s s' :=
      { h := (simplicialLeftCone ModuleCorner.{u} ◁ j) ≫ L
        h₀ := by
          change ι₀ ≫ (simplicialLeftCone ModuleCorner.{u} ◁ j) ≫ L = s
          rw [← Category.assoc, HigherAlgebra.Localization.ι₀_comp_edge, hL₀]
        h₁ := by
          change ι₁ ≫ (simplicialLeftCone ModuleCorner.{u} ◁ j) ≫ L = s'
          rw [← Category.assoc, HigherAlgebra.Localization.ι₁_comp_edge]
        rel := by ext d ⟨x, _⟩; exact x.property.elim }
    have hη (x) : IsIso (HomotopyCategory.homMk (SliceClassification.homEdge η x)) := by
      let F := lift (SSet.const x) (𝟙 (coherentIso.{u})) ≫ L
      have hw : (SliceClassification.homEdge η x).edge = (coherentIso.hom.map F).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SliceClassification.homEdge_yoneda]
        change lift (SSet.const x) (𝟙 _) ≫ ((simplicialLeftCone ModuleCorner.{u} ◁ j) ≫ L) =
          SSet.yonedaEquiv.symm (F.app (op ⦋1⦌) coherentIso.hom.edge)
        rw [← SSet.yonedaEquiv_symm_comp]
        change lift (SSet.const x) (𝟙 _) ≫ (_ ◁ j) ≫ L = j ≫ F
        rw [← Category.assoc, lift_whiskerLeft, Category.id_comp,
          show F = lift (SSet.const x) (𝟙 (coherentIso.{u})) ≫ L from rfl, ← Category.assoc j]
        apply congrArg (· ≫ L)
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        ⟨(coherentIso.invStructHom.map F).ofEq hw.symm⟩
    refine ⟨?_, (isCocartesianEdge_comp_iff_of_homotopy (q := p) η hη e).1 (hsi e).2⟩
    rw [Category.assoc, ← Category.assoc s' q r, hsq', ← Category.assoc]
    exact (hd.1 e).1

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

private theorem moduleInput_over_targetCone
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hO : IsGeneralizedOperad r)
    {b : simplicialLeftCone ModuleCorner.{u} ⟶ (KO r : SSet.{u})}
    (hb : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u}, IsInertEdgeKO r (e ≫ b))
    (hd : IsModuleLimitCone r (b ≫ e₁ r)) :
    CocartesianSectionsAreLimits (pullback.snd q (e₁ r)) b ∧
      IsClassifiedByLimitDiagram (pullback.snd (pullback.snd q (e₁ r)) b) := by
  let X := moduleInput (r := r) (q := q) (e₀ r) (e₁ r)
  let p := pullback.snd q (e₁ r)
  let a := pullback.fst q (e₁ r)
  have sq : IsPullback a p q (e₁ r) := IsPullback.of_hasPullback q (e₁ r)
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hX := moduleInput_hasCocartesianMarking hq hC.1 (e₀ r) (e₁ r)
  have hL : CocartesianSectionsAreLimits p b := by
    intro s hs he
    have hM := (HigherAlgebra.forall_marked_iff hX hb
      (fun _ => Set.mem_univ _) (s := s) hs).2 he
    apply isRelativeLimitDiagram_of_isPullback sq
    refine isRelativeLimitDiagram_of_lift_moduleCone hq hC hO ?_ hd ?_
    · rw [Category.assoc, sq.w, ← Category.assoc, hs]
    · intro e
      rw [← Category.assoc]
      exact (hM e).2
  refine ⟨hL, isClassifiedByLimitDiagram_of_marked_extensions hX hb
    (fun _ => Set.mem_univ _) hL ?_⟩
  intro t ht hm
  let ι := simplicialLeftConeDiagram.app ModuleCorner.{u}
  change t ≫ p = ι ≫ b at ht
  have ht' : (t ≫ a) ≫ q = ι ≫ b ≫ e₁ r := by
    rw [Category.assoc, sq.w, ← Category.assoc, ht, Category.assoc]
  obtain ⟨s, hs, hst, hsi⟩ := extends_moduleCorner hq hC hO hd (t ≫ a) ht'
    (fun e => by
      rw [← Category.assoc]
      exact (hm e).2)
  let l := sq.lift s b hs
  refine ⟨l, sq.lift_snd _ _ _, ?_, ?_⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, hst]
    · rw [Category.assoc, sq.lift_snd, ht]
  · intro e
    change ((e ≫ l) ≫ p ∈ (endpointMarking (r := r) (e₀ r) (e₁ r)).marked) ∧
      IsInertEdge (q ≫ r) ((e ≫ l) ≫ a)
    rw [Category.assoc, sq.lift_snd, Category.assoc, sq.lift_fst]
    exact ⟨hb e, hsi e⟩

private theorem target_moduleCone
    (hr : IsInfinityOperad r)
    (d : simplicialLeftCone ModuleCorner.{u} ⟶ O)
    (hd : IsModuleLimitCone r d)
    (s : simplicialLeftCone ModuleCorner.{u} ⟶ pullback (e₀ r) d)
    (hs : s ≫ pullback.snd (e₀ r) d = 𝟙 _)
    (hc : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u},
      IsCocartesianEdge (pullback.snd (e₀ r) d) (e ≫ s)) :
    let b := s ≫ pullback.fst (e₀ r) d
    (∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u}, IsInertEdgeKO r (e ≫ b)) ∧
      IsModuleLimitCone r (b ≫ e₁ r) := by
  let : ModuleCorner.{u}.Quasicategory := quasicategory_of_iso horn22IsoNerveCospan
  let : (simplicialLeftCone ModuleCorner.{u}).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] ModuleCorner.{u}
  let b := s ≫ pullback.fst (e₀ r) d
  have hb (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u}) :
      IsInertEdgeKO r (e ≫ b) := by
    obtain ⟨h₀, hcc⟩ := source_cocartesianSection_edges hr d hd.1 s hs hc e
    refine ⟨?_, isInertEdge_e₁_of_sourceCocartesian hr ?_ hcc⟩ <;>
      simpa only [b, Category.assoc] using h₀
  refine ⟨hb, fun e => ?_, ?_⟩
  · simpa only [b, Category.assoc] using (hb e).2
  let e := moduleSquareIso
  let d₀ := e.inv ≫ d
  have hd₀ : d = e.hom ≫ d₀ := by rw [show d₀ = e.inv ≫ d from rfl, Iso.hom_inv_id_assoc]
  let I := pullbackPrecompIso (e₀ r) e hd₀
  have hI : I.hom ≫ pullback.snd (e₀ r) d₀ = pullback.snd (e₀ r) d ≫ e.hom :=
    pullbackPrecompIso_hom_snd _ _ _
  have hI' : I.inv ≫ pullback.snd (e₀ r) d = pullback.snd (e₀ r) d₀ ≫ e.inv := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc I.inv, ← hI, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let s₀ := e.inv ≫ s ≫ I.hom
  have hs₀ : s₀ ≫ pullback.snd (e₀ r) d₀ = 𝟙 _ := by
    change (e.inv ≫ s ≫ I.hom) ≫ pullback.snd (e₀ r) d₀ = _
    rw [Category.assoc, Category.assoc, hI, ← Category.assoc s, hs, Category.id_comp, Iso.inv_hom_id]
  have hcc₀ (a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
      IsCocartesianEdge (pullback.snd (e₀ r) d₀) (a ≫ s₀) := by
    have sq : IsPullback I.inv (pullback.snd (e₀ r) d₀) (pullback.snd (e₀ r) d) e.inv :=
      IsPullback.of_horiz_isIso ⟨hI'⟩
    apply isCocartesianEdge_of_isPullback sq
    change IsCocartesianEdge (pullback.snd (e₀ r) d) ((a ≫ e.inv ≫ s ≫ I.hom) ≫ I.inv)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa only [Category.assoc] using hc (a ≫ e.inv)
  obtain ⟨M, N, K, L, f, g, h, k, H, hshape⟩ := hd.2
  obtain ⟨-, hm⟩ := targetSquare_of_cocartesianSection hr d₀
    (fun a => by simpa only [d₀, Category.assoc] using hd.1 (a ≫ e.inv)) s₀ hs₀ hcc₀ H hshape
  have w : s₀ ≫ pullback.fst (e₀ r) d₀ = e.inv ≫ b := by
    change (e.inv ≫ s ≫ I.hom) ≫ pullback.fst (e₀ r) d₀ = e.inv ≫ b
    rw [Category.assoc, Category.assoc, pullbackPrecompIso_hom_fst]
  simpa only [← Category.assoc s₀, w, b, Category.assoc, e] using hm

private theorem moduleMarkedPushforward_cones
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (d : simplicialLeftCone ModuleCorner.{u} ⟶ O) (hd : IsModuleLimitCone r d) :
    let π := markedSource (r := r) (e₀ r) (e₁ r)
    let X := moduleInput (r := r) (q := q) (e₀ r) (e₁ r)
    let W := markedPushforwardObj π X
    let w := (markedPushforwardProj π X).hom
    HasCocartesianMarking (inertMarking r).marked Set.univ (MarkedSSetOver.mk W w) ∧
      CocartesianSectionsAreLimits w d ∧
      ∀ t : ModuleCorner.{u} ⟶ W.obj, t ≫ w = simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ d →
        (∀ e, e ≫ t ∈ W.marked) → ∃ s, s ≫ w = d ∧
          simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ s = t ∧ ∀ e, e ≫ s ∈ W.marked := by
  let π := markedSource (r := r) (e₀ r) (e₁ r)
  let X := moduleInput (r := r) (q := q) (e₀ r) (e₁ r)
  let : InnerFibration ((KO r).ι ≫ sourceEval O) := SimplicialMap.IsCategoricalFibration.innerFibration
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 ha)
  let : InnerFibration π.hom := inferInstanceAs (InnerFibration ((KO r).ι ≫ sourceEval O))
  let : ModuleCorner.{u}.Quasicategory := quasicategory_of_iso horn22IsoNerveCospan
  let : (simplicialLeftCone ModuleCorner.{u}).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] ModuleCorner.{u}
  have hcat := (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hq.2
  have hcatX := categoricalFibrations.of_isPullback (IsPullback.of_hasPullback q (e₁ r)) hcat
  have hX := moduleInput_hasCocartesianMarking hq hC.1 (e₀ r) (e₁ r)
  have h4 (f) (hf : IsInertEdge r f) := isCartesianFibration_source_over_inert hasInertSourceLifts_KO
    HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hf
  have hcart (f) (hf : IsInertEdge r (f ≫ e₀ r)) := cartesianSource_iff hasInertSourceLifts_KO
    HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hf
  have hcomp := endpointMarking_comp (r := r) (e₀ r) (e₁ r)
  have hW := hasCocartesianMarking_markedPushforward (T := Set.univ) π ha hflat h4
    (fun _ _ => trivial) hcomp (endpointMarking_first_iff_long hcart) X hX hcatX
  have h5 := isCocartesianFibration_source_of_inert hr d hd.1
  have h8 (σ : (Δ[2] : SSet.{u}) ⟶ pullback (e₀ r) d) (hσ) :
      IsInertEdgeKO r ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst (e₀ r) d) ↔
        IsInertEdgeKO r ((stdSimplex.δ 1 ≫ σ) ≫ pullback.fst (e₀ r) d) :=
    isInertEdgeKO_last_iff_long hr d hd.1 hσ
  have hO := (isInfinityOperad_iff_isGeneralizedOperad.1 hr).1
  have hs (s : simplicialLeftCone ModuleCorner.{u} ⟶ pullback (e₀ r) d)
      (hs : s ≫ pullback.snd (e₀ r) d = 𝟙 _)
      (hsc : ∀ a : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone ModuleCorner.{u},
        IsCocartesianEdge (pullback.snd (e₀ r) d) (a ≫ s)) :=
    let h := target_moduleCone hr d hd s hs hsc
    moduleInput_over_targetCone hq hC hO h.1 h.2
  exact ⟨hW, cocartesianSectionsAreLimits_markedPushforward (T := Set.univ) π d hd.1 (fun _ => trivial) h5
    (fun σ hσ _ => h8 σ hσ) X hX hcatX (fun s hs' hc => (hs s hs' hc).1) hW,
    exists_markedPushforward_extension (T := Set.univ) π d hd.1 (fun _ => trivial) hcomp h5
      (fun σ hσ _ => h8 σ hσ) X hX hcatX
      (fun s hs' hc => (hs s hs' hc).1) (fun s hs' hc => (hs s hs' hc).2)⟩

variable {P : SSet.{u}} {πM : P ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
  {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}

private theorem modTilde_cones
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hP : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM)
    (d : simplicialLeftCone ModuleCorner.{u} ⟶ O) (hd : IsModuleLimitCone r d) :
    let D := ModTilde r q πM evM
    let p := D.ι ≫ πM
    CocartesianSectionsAreLimits p d ∧
      ∀ t : ModuleCorner.{u} ⟶ (D : SSet.{u}), t ≫ p = simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ d →
        (∀ e, InertEdgeModTilde r q πM evM (e ≫ t)) →
        ∃ s, s ≫ p = d ∧ simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ s = t ∧
          ∀ e, InertEdgeModTilde r q πM evM (e ≫ s) := by
  let D := ModTilde r q πM evM
  let p := D.ι ≫ πM
  let π := markedSource (r := r) (e₀ r) (e₁ r)
  let X := moduleInput (r := r) (q := q) (e₀ r) (e₁ r)
  let W := markedPushforwardObj π X
  let w := (markedPushforwardProj π X).hom
  let α : (D : SSet.{u}) ≅ W.obj := modulePushforwardIso (r := r) hP
  have hal : α.hom ≫ w = p := modulePushforwardIso_over hP
  have har : α.inv ≫ p = w := by rw [← hal, ← Category.assoc, α.inv_hom_id, Category.id_comp]
  have hpb : IsPullback α.hom p w (𝟙 O) :=
    IsPullback.of_horiz_isIso ⟨hal.trans (Category.comp_id _).symm⟩
  let : InnerFibration ((KO r).ι ≫ sourceEval O) := SimplicialMap.IsCategoricalFibration.innerFibration
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 ha)
  let : InnerFibration (e₀ r) := inferInstanceAs (InnerFibration ((KO r).ι ≫ sourceEval O))
  have h4 (f) (hf : IsInertEdge r f) := isCartesianFibration_source_over_inert hasInertSourceLifts_KO
    HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hf
  have hcart (f) (hf : IsInertEdge r (f ≫ e₀ r)) := cartesianSource_iff hasInertSourceLifts_KO
    HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hf
  have hX := moduleInput_hasCocartesianMarking hq hC.1 (e₀ r) (e₁ r)
  have hmark (e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u})) :
      e ≫ α.hom ∈ W.marked ↔ InertEdgeModTilde r q πM evM e :=
    modulePushforwardIso_marked_iff hP h4 hcart hX e
  obtain ⟨hW, hlim, hext⟩ := moduleMarkedPushforward_cones hr ha hflat hq hC d hd
  let : InnerFibration w := hW.1
  refine ⟨?_, ?_⟩
  · intro s hs hc
    apply isRelativeLimitDiagram_of_isPullback hpb
    have hsa : (s ≫ α.hom) ≫ w = d := by rw [Category.assoc, hal, hs]
    refine hlim _ hsa (fun e => ?_)
    have hFib : IsCocartesianFibration (pullback.snd w d) :=
      hW.isCocartesianFibration_pullback_snd d hd.1 (fun _ => trivial)
    apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hFib
    · rw [Category.assoc, hsa]
    · have h' := (isLocallyCocartesianEdge_iff_of_isPullback hpb (e ≫ s)).1
        (hc e).isLocallyCocartesianEdge
      simpa only [Category.assoc] using h'
  · intro t ht hm
    have hta : (t ≫ α.hom) ≫ w = simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ d := by
      rw [Category.assoc, hal, ht]
    obtain ⟨s, hs, hst, hsm⟩ := hext (t ≫ α.hom) hta (fun e => by
      rw [← Category.assoc]
      exact (hmark _).2 (hm e))
    refine ⟨s ≫ α.inv, ?_, ?_, fun e => ?_⟩
    · rw [Category.assoc, har, hs]
    · rw [← Category.assoc, hst, Category.assoc, α.hom_inv_id, Category.comp_id]
    · apply (hmark _).1
      rw [Category.assoc, Category.assoc, α.inv_hom_id, Category.comp_id]
      exact hsm e

/-- HA Proposition 3.3.3.10, for a fibration of generalized operads. Operadic modules over
a coherent operad form a generalized operad. Coherence is used through flatness and categorical
fibrancy of the source evaluation on semi-inert arrows. -/
theorem isGeneralizedOperad_modTilde
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hP : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM) :
    IsGeneralizedOperad ((ModTilde r q πM evM).ι ≫ πM ≫ r) := by
  let D := ModTilde r q πM evM
  let p : (D : SSet.{u}) ⟶ O := D.ι ≫ πM
  let p' := p ≫ r
  have hp := categoricalFibrations_fiberInert (r := r) ha hflat
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2) hP
  let : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2 hp)
  let : (D : SSet.{u}).Quasicategory := quasicategory_of_innerFibration p
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  let : InnerFibration p' := (innerFibration_nerve_iff_quasicategory p').2 ‹_›
  obtain ⟨hI, hTest⟩ := modTilde_inert_edges hr ha hflat hq hC.1 hP
  have hRel := (modTilde_cocartesian_inert_edges ha hflat hq hC.1 hP).1
  have hO := (isInfinityOperad_iff_isGeneralizedOperad.1 hr).1
  have hOext := (hasPullbackFibers_iff hO.1 hO.2.2).1 hO.2.1
  have hImage (e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u})) (he : IsInertEdge p' e) :
      IsInertEdge r (e ≫ p) ∧ IsCocartesianEdge p e := (hRel e).1 ((hTest e).1 he)
  have hS : HasRelativeLimitSquares p' p' := by
    intro M N K L f g h k H σ c hσ hc hc₁ hc₂ hc₃ hc₄
    have hcc (a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
        IsCocartesianEdge p' (a ≫ c) :=
      isCocartesianEdge_comp_square (q := p')
        (fun i => by
          fin_cases i
          · exact hc₁
          · exact hc₄)
        (fun i => by
          fin_cases i
          · exact hc₂
          · exact hc₃) a
    have hi (a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsInertEdge p' (a ≫ c) := by
      obtain ⟨M', N', b, hb, eq⟩ := hσ.exists_isInert H a
      exact ⟨⟨M', N', b, (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hc).trans eq), hb⟩, hcc a⟩
    let s : simplicialLeftCone ModuleCorner.{u} ⟶ (D : SSet.{u}) := moduleSquareIso.hom ≫ c
    let d := s ≫ p
    have hd : IsModuleLimitCone r d := by
      refine ⟨fun a => ?_, M, N, K, L, f, g, h, k, H, ?_⟩
      · simpa only [s, d, Category.assoc] using (hImage _ (hi (a ≫ moduleSquareIso.hom))).1
      · change IsSquareOf f g h k (moduleSquareIso.inv ≫ (moduleSquareIso.hom ≫ c) ≫ p ≫ r)
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rwa [show c ≫ p ≫ r = σ from hc]
    have hlim := (modTilde_cones hr ha hflat hq hC hP d hd).1
    have hs : IsRelativeLimitDiagram p s := by
      apply hlim s rfl
      intro e
      have hcp : IsCocartesianEdge p (e ≫ s) := by
        simpa only [s, Category.assoc] using (hImage _ (hi (e ≫ moduleSquareIso.hom))).2
      refine ⟨Category.assoc _ _ _, ?_⟩
      apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p d)
      rwa [pullback.lift_fst]
    exact (isRelativeLimitDiagram_iff_comp p r
      (isRelativeLimitDiagram_of_moduleCone hO.2.2 hd)).1 hs
  have hE : HasInertSquareExtensions p' := by
    intro M N K L f g h k H y y' z a b hAedge hBedge
    obtain ⟨σ, hσ⟩ := exists_isSquareOf H
    obtain ⟨T, hT, hTa, hTb, hTc⟩ := exists_hornMap hI H hσ hAedge hBedge
    let t := T ≫ pullback.fst p' σ
    have ht : t ≫ p' = bookCospanInSquare ≫ σ := by
      change (T ≫ pullback.fst p' σ) ≫ p' = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, hT]
    have hti (e : (Δ[1] : SSet.{u}) ⟶ ModuleCorner.{u}) : IsInertEdge p' (e ≫ t) := by
      obtain ⟨M', N', m, hm, eq⟩ := hσ.exists_isInert H (e ≫ bookCospanInSquare)
      refine ⟨⟨M', N', m, ?_, hm⟩, ?_⟩
      · rw [Category.assoc, ht, ← Category.assoc]
        exact eq
      · change IsCocartesianEdge p' (e ≫ (T ≫ pullback.fst p' σ))
        rw [← Category.assoc]
        exact (isCocartesianEdge_pullbackSnd_iff hI H hσ (e ≫ T)).1 (hTc e)
    obtain ⟨d₀, hd₀, hdc, hdt⟩ := hOext.exists_extension H hσ
      (t := t ≫ p) (Category.assoc _ _ _ |>.trans ht) (fun e => by
        rw [← Category.assoc]
        exact (hImage _ (hti e)).1.2)
    let d : simplicialLeftCone ModuleCorner.{u} ⟶ O := moduleSquareIso.hom ≫ d₀
    have hd : IsModuleLimitCone r d := by
      refine ⟨fun e => ?_, M, N, K, L, f, g, h, k, H, ?_⟩
      · obtain ⟨M', N', m, hm, eq⟩ := hσ.exists_isInert H (e ≫ moduleSquareIso.hom)
        refine ⟨⟨M', N', m, ?_, hm⟩, ?_⟩
        · rw [show d = moduleSquareIso.hom ≫ d₀ from rfl, ← Category.assoc e,
            Category.assoc, hd₀]
          exact eq
        · change IsCocartesianEdge r (e ≫ (moduleSquareIso.hom ≫ d₀))
          rw [← Category.assoc]
          exact hdc _
      · change IsSquareOf f g h k (moduleSquareIso.inv ≫ (moduleSquareIso.hom ≫ d₀) ≫ r)
        simpa only [Category.assoc, Iso.inv_hom_id_assoc, hd₀] using hσ
    have htd : t ≫ p = simplicialLeftConeDiagram.app ModuleCorner.{u} ≫ d := by
      rw [show d = moduleSquareIso.hom ≫ d₀ from rfl,
        ← Category.assoc (simplicialLeftConeDiagram.app ModuleCorner.{u}), moduleCorner_in_square, hdt]
    obtain ⟨s, hs, hst, hsc⟩ := (modTilde_cones hr ha hflat hq hC hP d hd).2 t htd
      (fun e => (hTest _).1 (hti e))
    let c := moduleSquareIso.inv ≫ s
    have hcb : c ≫ p' = σ := by
      change (moduleSquareIso.inv ≫ s) ≫ p ≫ r = _
      rw [Category.assoc, ← Category.assoc s p, hs, show d = moduleSquareIso.hom ≫ d₀ from rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hd₀]
    have hct : bookCospanInSquare ≫ c = t := by
      change bookCospanInSquare ≫ moduleSquareIso.inv ≫ s = _
      rw [← moduleCorner_in_square, Category.assoc, Iso.hom_inv_id_assoc, hst]
    have hci (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsInertEdge p' (e ≫ c) := by
      rw [show e ≫ c = (e ≫ moduleSquareIso.inv) ≫ s from (Category.assoc _ _ _).symm]
      exact (hTest _).2 (hsc _)
    obtain ⟨x, a', b', h₅⟩ := HigherAlgebra.Limits.exists_isSquareWithSides_of_cospan (σ := c) (ac := a) (bc := b)
      (by
        calc
          _ = horn₂₂.ι₀₂ ≫ t := hTa.symm
          _ = _ := by rw [← hct, reassoc_of% bookCospanInSquare_first]; rfl)
      (by
        calc
          _ = horn₂₂.ι₁₂ ≫ t := hTb.symm
          _ = _ := by rw [← hct, reassoc_of% bookCospanInSquare_second]; rfl)
    obtain ⟨g', hg', hg'', -⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides h₅
    obtain ⟨ha', hb', -, -⟩ := (isSquareOf_comp_iff h₅).1 (hcb.symm ▸ hσ)
    refine ⟨x, a', b', g', ⟨ha', ?_⟩, ⟨hb', ?_⟩, hg', hg''⟩
    · rw [h₅.left]
      exact (hci _).2
    · rw [h₅.top]
      exact (hci _).2
  change IsGeneralizedOperad (D.ι ≫ πM ≫ r)
  rw [← Category.assoc]
  exact ⟨hI, (hasPullbackFibers_iff hI hS).2 hE, hS⟩

end

noncomputable section

open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open FinitePointed (IsInert)

section Equivalence

open CategoryTheory.MorphismProperty
open HigherToposTheory.CartesianIntervalCorrespondence
  (exists_retractedFactorization isCocartesianEdge_iff_of_equivalence_over)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (simplicialJoinInl)

/-- Lift a coCartesian diagram along an equivalence over the base, keeping a
prescribed restriction in the source. -/
private theorem lift_cocartesianDiagram_of_equivalence {X Y B A T : SSet.{u}}
    {F : X ⟶ Y} {p : Y ⟶ B} (hp : categoricalFibrations p)
    (hX : categoricalFibrations (F ≫ p)) (hF : categoricalEquivalences F)
    (j : A ⟶ T) [Mono j] (a : A ⟶ X) (d : T ⟶ Y) (w : a ≫ F = j ≫ d) :
    ∃ l : T ⟶ X, j ≫ l = a ∧ l ≫ F ≫ p = d ≫ p ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ T,
        IsCocartesianEdge p (e ≫ d) → IsCocartesianEdge (F ≫ p) (e ≫ l) := by
  obtain ⟨W, i, r, v, hir, hi, hr, hiv, hv⟩ := exists_retractedFactorization F p hX hF
  have sq : CommSq (a ≫ i) j r d := ⟨by rw [Category.assoc, hir, w]⟩
  obtain ⟨L⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
  have hr' : categoricalEquivalences r := categoricalEquivalence_of_rlp_monomorphisms hr
  have hv' : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hi
    (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hW : categoricalFibrations (r ≫ p) :=
    categoricalFibrations.comp_mem _ _ (fun _ _ k hk ↦ hr k hk.1) hp
  refine ⟨L.l ≫ v, ?_, ?_, fun e he => ?_⟩
  · rw [← Category.assoc, L.fac_left, Category.assoc, hiv, Category.comp_id]
  · rw [Category.assoc, hv, ← Category.assoc, L.fac_right]
  · have hL : IsCocartesianEdge (r ≫ p) (e ≫ L.l) :=
      (isCocartesianEdge_iff_of_equivalence_over r p hp hW hr' _).2 (by
        rw [Category.assoc, L.fac_right]
        exact he)
    rw [← Category.assoc]
    apply (isCocartesianEdge_iff_of_equivalence_over v (F ≫ p) hX (hv.symm ▸ hW) hv' _).1
    exact hv.symm ▸ hL

private theorem isRelativeLimitDiagram_iff_of_moduleEquivalence {I X Y B : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [B.Quasicategory] {F : X ⟶ Y} {p : Y ⟶ B}
    [InnerFibration p] [InnerFibration (F ≫ p)] (hF : categoricalEquivalences F)
    (c : simplicialLeftCone I ⟶ X) :
    IsRelativeLimitDiagram (F ≫ p) c ↔ IsRelativeLimitDiagram p (c ≫ F) := by
  have hcomp : opFunctor.map (F ≫ p) = opFunctor.map F ≫ opFunctor.map p :=
    Functor.map_comp _ _ _
  let : InnerFibration (opFunctor.map p) := HigherAlgebra.Quasicategory.innerFibration_op p
  let : InnerFibration (opFunctor.map (F ≫ p)) :=
    HigherAlgebra.Quasicategory.innerFibration_op (F ≫ p)
  rw [HigherAlgebra.Quasicategory.isRelativeLimitDiagram_iff_op,
    HigherAlgebra.Quasicategory.isRelativeLimitDiagram_iff_op,
    HigherAlgebra.Quasicategory.oppositeLimitConeDiagram_comp]
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    (by rw [Category.comp_id, hcomp]) ((categoricalEquivalences_op_iff F).2 hF)
    (categoricalEquivalences.id_mem _) _

/-- Generalized operad structure transports along an equivalence of
categorical fibrations over the finite pointed nerve. -/
private theorem isGeneralizedOperad_of_moduleEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y} {p : Y ⟶ FinitePointed.nerve.{u}}
    (hp : IsGeneralizedOperad p) (hX : categoricalFibrations (F ≫ p))
    (hF : categoricalEquivalences F) :
    IsGeneralizedOperad (F ≫ p) := by
  have hY := hp.1.categoricalFibrations
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let : InnerFibration (F ≫ p) := (innerFibration_nerve_iff_quasicategory (F ≫ p)).2 ‹_›
  have hEdge (e : (Δ[1] : SSet.{u}) ⟶ X) :=
    isCocartesianEdge_iff_of_equivalence_over F p hY hX hF e
  have hI : HasInertLifts (F ≫ p) := by
    intro M N f hf x hx
    obtain ⟨y, E, hE, hEc⟩ := hp.1 _ _ f hf (F.app _ x) hx
    let d := SSet.yonedaEquiv.symm E.edge
    obtain ⟨l, hl, hlp, hlc⟩ := lift_cocartesianDiagram_of_equivalence hY hX hF
      (stdSimplex.δ (1 : Fin 2)) (SSet.const x) d (by
        rw [SSet.const_comp, Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    let e := Edge.mk' (SSet.yonedaEquiv l)
    have he : SSet.yonedaEquiv.symm e.edge = l := Equiv.symm_apply_apply _ _
    have hs : X.δ 1 e.edge = x := by
      have hs' := congrArg SSet.yonedaEquiv hl
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hs'
      exact hs'
    let l' : Edge x (X.δ 0 e.edge) := ⟨e.edge, hs, rfl⟩
    refine ⟨_, l', ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ?_⟩⟩
    · change SSet.yonedaEquiv.symm e.edge ≫ (F ≫ p) = nerveEdge f
      rw [he, hlp]
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 hE
    · change IsCocartesianEdge (F ≫ p) (SSet.yonedaEquiv.symm e.edge)
      rw [he, ← Category.id_comp l]
      apply hlc
      rwa [Category.id_comp]
  have hS : HasRelativeLimitSquares (F ≫ p) (F ≫ p) := by
    intro M N K L f g h k H σ d hσ hd h₁ h₂ h₃ h₄
    have hLim : IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.{u}.hom ≫ (d ≫ F)) := by
      apply hp.2.2 M N K L f g h k H σ (d ≫ F) hσ ((Category.assoc _ _ _).trans hd)
      · simpa only [squareTopEdge, Category.assoc] using (hEdge _).1 h₁
      · simpa only [squareLeftEdge, Category.assoc] using (hEdge _).1 h₂
      · simpa only [squareRightEdge, Category.assoc] using (hEdge _).1 h₃
      · simpa only [squareBottomEdge, Category.assoc] using (hEdge _).1 h₄
    exact (isRelativeLimitDiagram_iff_of_moduleEquivalence hF _).2
      ((Category.assoc horn22LeftConeIsoSquare.{u}.hom d F).symm ▸ hLim)

  have hExt := (hasPullbackFibers_iff hp.1 hp.2.2).1 hp.2.1
  have hE : HasInertSquareExtensions (F ≫ p) := by
    intro M N K L f g h k H y y' z a b ha hb
    obtain ⟨σ, hσ⟩ := exists_isSquareOf H
    obtain ⟨T, hT, hTa, hTb, hTc⟩ := exists_hornMap hI H hσ ha hb
    let t := T ≫ pullback.fst (F ≫ p) σ
    have ht : t ≫ F ≫ p = bookCospanInSquare ≫ σ := by
      change (T ≫ pullback.fst (F ≫ p) σ) ≫ (F ≫ p) = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, hT]
    obtain ⟨d, hd, hc, hdt⟩ := hExt.exists_extension H hσ (t := t ≫ F)
      ((Category.assoc _ _ _).trans ht) (fun e => by
        rw [← Category.assoc]
        apply (hEdge _).1
        change IsCocartesianEdge (F ≫ p) (e ≫ (T ≫ pullback.fst (F ≫ p) σ))
        rw [← Category.assoc]
        exact (isCocartesianEdge_pullbackSnd_iff hI H hσ (e ≫ T)).1 (hTc e))
    let : Mono (bookCospanInSquare.{u}) := by
      let k := HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]
      have : Mono k := mono_simplicialLeftConeDiagram _
      change Mono (k ≫ horn22LeftConeIsoSquare.{u}.hom)
      exact mono_comp _ _
    obtain ⟨c, hct, hcb, hcc⟩ := lift_cocartesianDiagram_of_equivalence hY hX hF
      bookCospanInSquare t d hdt.symm
    obtain ⟨x, a', b', h₅⟩ := HigherAlgebra.Limits.exists_isSquareWithSides_of_cospan
      (σ := c) (ac := a) (bc := b)
      (by
        calc
          _ = horn₂₂.ι₀₂ ≫ t := hTa.symm
          _ = _ := by rw [← hct, reassoc_of% bookCospanInSquare_first]; rfl)
      (by
        calc
          _ = horn₂₂.ι₁₂ ≫ t := hTb.symm
          _ = _ := by rw [← hct, reassoc_of% bookCospanInSquare_second]; rfl)
    obtain ⟨g', hg', hg'', -⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides h₅
    obtain ⟨ha', hb', -, -⟩ := (isSquareOf_comp_iff h₅).1 ((hcb.trans hd).symm ▸ hσ)
    refine ⟨x, a', b', g', ⟨ha', ?_⟩, ⟨hb', ?_⟩, hg', hg''⟩
    · rw [h₅.left]
      exact hcc _ (hc _)
    · rw [h₅.top]
      exact hcc _ (hc _)
  exact ⟨hI, (hasPullbackFibers_iff hI hS).2 hE, hS⟩

end Equivalence

section AlgebraPullback

open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)

private theorem moduleAlgebraPullback
    {O C P AAlg : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : P ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    {πA : AAlg ⟶ O} {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r) q AAlg πA evA hevA)
    {Alg : SSet.{u}} [Alg.Quasicategory]
    (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hθ : θ ≫ (partialAlgebras r q πA evA).ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πA (nullSource r)
        (θ ≫ (partialAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
          ((Category.comp_id _).trans ((Category.assoc _ _ _).trans hθ).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (Category.comp_id _) (Category.comp_id _) ≫ evM)
    {φ : Alg ⊗ O ⟶ (partialAlgebras r q πA evA : SSet.{u})}
    (hφ : φ ≫ (partialAlgebras r q πA evA).ι ≫ πA = snd Alg O)
    (hφe : categoricalEquivalences φ)
    {B : SSet.{u}} {i : B ⟶ (ModTilde r q πM evM : SSet.{u})} {b : B ⟶ Alg ⊗ O}
    (sq : IsPullback i b θ φ) :
    (∃ _ : B.Quasicategory, IsGeneralizedOperad (b ≫ snd Alg O ≫ r)) ∧
      IsOperadFibration (b ≫ snd Alg O ≫ r) (snd Alg O ≫ r) b ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ B, IsInertEdge (b ≫ snd Alg O ≫ r) e →
        IsEquivalenceEdge (e ≫ b ≫ fst Alg O) := by
  let D := ModTilde r q πM evM
  let Q := partialAlgebras r q πA evA
  let p := D.ι ≫ πM
  let t := Q.ι ≫ πA
  have hq' := (isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hN := isCartesianFibration_nullArrows_source hr
  have hpf : categoricalFibrations p := categoricalFibrations_fiberInert (r := r) ha hflat hq' hM
  have htf : categoricalFibrations t :=
    categoricalFibrations_fiberInert (r := r) hN.categoricalFibrations (isFlat_of_isCartesianFibration hN) hq' hA
  have hθf := categoricalFibrations_nullArrowRestriction hr ha hflat hq' hM hA Q θ hθ hθev
  have hbf := categoricalFibrations.of_isPullback sq hθf
  have ho : categoricalFibrations (snd Alg O) := by
    apply categoricalFibrations.of_isPullback
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct Alg O) terminalIsTerminal)
    exact (quasicategory_iff_categoricalFibrations_terminal_from Alg).1 inferInstance
  have hf (U V : SSet.{u}) (g : U ⟶ V) (hg : categoricalFibrations g) : InnerFibration g :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations g).2 hg)
  let : InnerFibration p := hf _ _ p hpf
  let : InnerFibration t := hf _ _ t htf
  let : InnerFibration b := hf _ _ b hbf
  let : InnerFibration (snd Alg O) := hf _ _ _ ho
  have hD : (D : SSet.{u}).Quasicategory := quasicategory_of_innerFibration p
  have hQ : (Q : SSet.{u}).Quasicategory := quasicategory_of_innerFibration t
  have hProd : (Alg ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd Alg O)
  have hB : B.Quasicategory := quasicategory_of_innerFibration b
  have hi : i ≫ p = b ≫ snd Alg O := by
    change i ≫ D.ι ≫ πM = _
    rw [← hθ, ← Category.assoc, sq.w, Category.assoc, hφ]
  have hie : categoricalEquivalences i := by
    have hθ' := (categoricalFibrations_iff_quasicategoryIsofibrations θ).1 hθf
    exact categoricalEquivalences_of_pullbackMap sq.flip (IsPullback.id_horiz θ).flip hθ' hθ'
      (r := φ) (p := 𝟙 _) (q := 𝟙 _) rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
      hφe (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) sq.w rfl
  have hp' : IsGeneralizedOperad (p ≫ r) := by
    rw [Category.assoc]
    exact isGeneralizedOperad_modTilde hr ha hflat hq hC hM
  have hp'f := hp'.1.categoricalFibrations
  have hBf : categoricalFibrations (i ≫ p ≫ r) := by
    rw [← Category.assoc i, hi, Category.assoc b]
    exact categoricalFibrations.comp_mem _ _ hbf
      (categoricalFibrations.comp_mem _ _ ho hr.1.categoricalFibrations)
  have heq : i ≫ p ≫ r = b ≫ snd Alg O ≫ r := by rw [← Category.assoc i, hi, Category.assoc b]
  have hPres (e : (Δ[1] : SSet.{u}) ⟶ B) (he : IsInertEdge (b ≫ snd Alg O ≫ r) e) :
      IsInertEdge (snd Alg O ≫ r) (e ≫ b) ∧ IsEquivalenceEdge (e ≫ b ≫ fst Alg O) := by
    have he' : IsInertEdge (p ≫ r) (e ≫ i) :=
      ⟨by rw [Category.assoc, heq]; exact he.1,
        (isCocartesianEdge_iff_of_equivalence_over i (p ≫ r) hp'f hBf hie e).1 (heq.symm ▸ he.2)⟩
    have hm := ((modTilde_cocartesian_inert_edges ha hflat hq hC.1 hM).1 (e ≫ i)).1
      (((modTilde_inert_edges hr ha hflat hq hC.1 hM).2 (e ≫ i)).1 he')
    have hθc := nullArrowRestriction_cocartesian hr ha hflat hq hC.1 hM hA θ hθ hθev hm.1 hm.2
    rw [Category.assoc, sq.w, ← Category.assoc] at hθc
    have hbc : IsCocartesianEdge (snd Alg O) (e ≫ b) :=
      hφ ▸ (isCocartesianEdge_iff_of_equivalence_over φ t htf (hφ.symm ▸ ho) hφe _).2 hθc
    refine ⟨⟨by rw [Category.assoc]; exact he.1, ?_⟩, ?_⟩
    swap
    · rw [← Category.assoc]
      exact (isCocartesianEdge_snd_iff _).1 hbc
    apply HigherAlgebra.Operads.isCocartesianEdge_comp (snd Alg O) r
    · exact hbc
    · rw [Category.assoc e b, ← hi, ← Category.assoc]
      exact hm.1.2
  exact ⟨⟨hB, heq ▸ isGeneralizedOperad_of_moduleEquivalence hp' hBf hie⟩,
    ⟨⟨rfl, fun e he => (hPres e he).1⟩, (isCategoricalFibration_iff_categoricalFibrations b).2 hbf⟩,
    fun e he => (hPres e he).2⟩

end AlgebraPullback

section Zero

variable {O X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}

private abbrev overZero (X : SSet.{u}) : X ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))

/-- Over the zero object every arrow out of the source is null. -/
private theorem range_le_nullArrows_of_overZero (g : X ⟶ (KO r : SSet.{u}))
    (hg : g ≫ e₀ r ≫ r = overZero X) : Subcomplex.range g ≤ nullArrows r := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  let x := g.app (op ⦋0⦌) v
  let e := (functionSpaceVertexEquiv Δ[1] O).symm x.val
  have hx : r.app (op ⦋0⦌) ((e₀ r).app (op ⦋0⦌) x) =
      ComposableArrows.mk₀ (FinitePointed.obj 0) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) v
  have hs : stdSimplex.δ 1 ≫ e = SSet.const ((e₀ r).app (op ⦋0⦌) x) := by
    have h := evalAtVertex_functionSpaceVertexEquiv e v0
    rw [show functionSpaceVertexEquiv Δ[1] O e = x.val from Equiv.apply_symm_apply _ _] at h
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
    exact congrArg (fun z => SSet.const z) h.symm
  have hsemi : SemiInertEdgeMap r e := (mem_fullSubcategory_obj_zero _ _).1 x.property
  obtain ⟨⟨M, N, m, hm, -⟩, -⟩ := hsemi
  have hM : M = FinitePointed.obj 0 := by
    have h := congrArg (stdSimplex.δ 1 ≫ ·) hm
    rw [← Category.assoc, hs, SSet.const_comp, hx, δ_one_nerveEdge] at h
    have h' : nerveVertex M = nerveVertex (FinitePointed.obj 0) :=
      const_vertex_injective h.symm
    exact congrArg (fun z : FinitePointed.nerve.{u} _⦋0⦌ => z.obj 0) h'
  subst M
  change IsNullEdge r e
  refine ⟨_, _, m, hm, ?_⟩
  intro a
  cases a with
  | none => exact m.map_point
  | some a => exact Fin.elim0 a.down

private abbrev nullPullbackMap (f : X ⟶ O) :
    pullback f (nullSource r) ⟶ pullback f (e₀ r) :=
  pullback.map f (nullSource r) f (e₀ r) (𝟙 X) (nullArrows r).ι (𝟙 O)
    (by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _)

private theorem nullPullbackMap_isIso (f : X ⟶ O) (hf : f ≫ r = overZero X) :
    IsIso (nullPullbackMap (r := r) f) := by
  let a := nullSource r
  let w := Subcomplex.lift (pullback.snd f (e₀ r)) (range_le_nullArrows_of_overZero _ (by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, hf]
    exact SSet.comp_const _ _))
  have hw : w ≫ (nullArrows r).ι = pullback.snd f (e₀ r) := Subcomplex.lift_ι _ _
  let l : pullback f (e₀ r) ⟶ pullback f a :=
    pullback.lift (pullback.fst f (e₀ r)) w (by rw [pullback.condition, ← hw, Category.assoc])
  let j := nullPullbackMap (r := r) f
  have hj₀ : j ≫ pullback.fst f (e₀ r) = pullback.fst f a := by
    change _ = pullback.fst f (nullSource r)
    rw [show j ≫ pullback.fst f (e₀ r) = pullback.fst f a ≫ 𝟙 X from pullback.lift_fst _ _ _,
      Category.comp_id]
  have hj₁ : j ≫ pullback.snd f (e₀ r) = pullback.snd f a ≫ (nullArrows r).ι :=
    pullback.lift_snd _ _ _
  have hl₀ : l ≫ pullback.fst f a = pullback.fst f (e₀ r) := pullback.lift_fst _ _ _
  have hl₁ : l ≫ pullback.snd f a = w := pullback.lift_snd _ _ _
  change IsIso j
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hl₀, hj₀, Category.id_comp]
    · rw [Category.assoc, hl₁, Category.id_comp, ← cancel_mono (nullArrows r).ι,
        Category.assoc, hw, hj₁]
  · apply pullback.hom_ext
    · rw [Category.assoc, hj₀, hl₀, Category.id_comp]
    · rw [Category.assoc, hj₁, ← Category.assoc, hl₁, hw, Category.id_comp]

end Zero

section ZeroRestriction

variable {O C : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private theorem nullPullbackMap_naturality {Y Z : SSet.{u}} (f : Z ⟶ O) (w : Y ⟶ Z) :
    pullback.map (w ≫ f) (nullSource r) f (nullSource r) w (𝟙 _) (𝟙 O)
        (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp]) ≫ nullPullbackMap f =
      nullPullbackMap (w ≫ f) ≫
        pullback.map (w ≫ f) (e₀ r) f (e₀ r) w (𝟙 _) (𝟙 O)
          (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp]) := by
  apply pullback.hom_ext <;> simp [nullPullbackMap]

private theorem nullPullbackMap_snd_comp {Y : SSet.{u}} (f : Y ⟶ O)
    (k : (KO r : SSet.{u}) ⟶ O) :
    nullPullbackMap f ≫ pullback.snd f (e₀ r) ≫ k =
      pullback.snd f (nullSource r) ≫ (nullArrows r).ι ≫ k := by
  rw [← Category.assoc, show nullPullbackMap f ≫ pullback.snd f (e₀ r) =
    pullback.snd f (nullSource r) ≫ (nullArrows r).ι from pullback.lift_snd _ _ _, Category.assoc]

private theorem fiberPreservesInert_iff_transpose
    {K Z : SSet.{u}} {a₀ a₁ : K ⟶ O} {π : Z ⟶ O} {ε : pullback π a₀ ⟶ C}
    {v : Z _⦋0⦌} {f : (Δ[0] : SSet.{u}) ⟶ O} (hx : SSet.yonedaEquiv.symm v ≫ π = f) :
    FiberPreservesInert r q K a₀ a₁ Z π ε v ↔
      ∀ d : (Δ[1] : SSet.{u}) ⟶ pullback f a₀,
        IsInertEdge r (d ≫ pullback.snd f a₀ ≫ a₀) →
        IsInertEdge r (d ≫ pullback.snd f a₀ ≫ a₁) →
        IsInertEdge (q ≫ r) (d ≫ transpose ε (SSet.yonedaEquiv.symm v) hx) := by
  subst f
  rfl

set_option maxHeartbeats 600000 in
/-- Restricting module objects to null arrows is invertible on diagrams over zero. -/
private theorem existsUnique_nullArrowRestriction_of_overZero
    {O C P AAlg : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : P ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    {πA : AAlg ⟶ O} {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r) q AAlg πA evA hevA)
    (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hθ : θ ≫ (partialAlgebras r q πA evA).ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πA (nullSource r)
        (θ ≫ (partialAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
          ((Category.comp_id _).trans ((Category.assoc _ _ _).trans hθ).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (Category.comp_id _) (Category.comp_id _) ≫ evM)
    {Y : SSet.{u}} (f : Y ⟶ O) (hf : f ≫ r = overZero Y)
    (y : Y ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hy : y ≫ (partialAlgebras r q πA evA).ι ≫ πA = f) :
    ∃! x : Y ⟶ (ModTilde r q πM evM : SSet.{u}), x ≫ θ = y := by
  let D := ModTilde r q πM evM
  let Q := partialAlgebras r q πA evA
  let p := D.ι ≫ πM
  let j := nullPullbackMap (r := r) f
  let : IsIso j := nullPullbackMap_isIso f hf
  have hy' : (y ≫ Q.ι) ≫ πA = f := (Category.assoc _ _ _).trans hy
  let E := transpose evA (y ≫ Q.ι) hy'
  have hE : E ≫ q = pullback.snd f (nullSource r) ≫ nullTarget r :=
    transpose_comp_q hevA _ _
  have hj₁ : j ≫ pullback.snd f (e₀ r) ≫ e₁ r =
      pullback.snd f (nullSource r) ≫ nullTarget r := nullPullbackMap_snd_comp f (e₁ r)
  obtain ⟨g, hg, hgev⟩ := exists_transpose_eq hM f (inv j ≫ E) (by
    rw [Category.assoc, hE, ← hj₁, IsIso.inv_hom_id_assoc])
  have hrestrict : j ≫ transpose evM g hg = E := by rw [hgev, IsIso.hom_inv_id_assoc]
  have hmem : Subcomplex.range g ≤ D := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let w : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const v
    have hv (Z : SSet.{u}) (a : Y ⟶ Z) : SSet.yonedaEquiv.symm (a.app (op ⦋0⦌) v) = w ≫ a := by
      rw [show w = SSet.yonedaEquiv.symm v from (SSet.yonedaEquiv_symm_zero _).symm,
        SSet.yonedaEquiv_symm_comp]
    have hwM : (w ≫ g) ≫ πM = w ≫ f := (Category.assoc _ _ _).trans (congrArg (w ≫ ·) hg)
    have hwA : (w ≫ (y ≫ Q.ι)) ≫ πA = w ≫ f := (Category.assoc _ _ _).trans (congrArg (w ≫ ·) hy')
    have hwf : (w ≫ f) ≫ r = overZero _ := by
      rw [Category.assoc, hf]
      exact SSet.comp_const _ _
    let j₀ := nullPullbackMap (r := r) (w ≫ f)
    let : IsIso j₀ := nullPullbackMap_isIso _ hwf
    have hrestr : j₀ ≫ transpose evM (w ≫ g) hwM =
        transpose evA (w ≫ (y ≫ Q.ι)) hwA := by
      rw [← map_transpose w g hg, ← map_transpose w (y ≫ Q.ι) hy',
        ← Category.assoc, ← nullPullbackMap_naturality, Category.assoc]
      exact congrArg (_ ≫ ·) hrestrict
    have hAQ := (mem_fullSubcategory_obj_zero _ _).1 (y.app (op ⦋0⦌) v).property
    change FiberPreservesInert r q _ _ _ _ πA evA ((y ≫ Q.ι).app (op ⦋0⦌) v) at hAQ
    change FiberPreservesInert r q _ _ _ _ πM evM (g.app (op ⦋0⦌) v)
    have hGM := hv _ g
    have hYA := hv _ (y ≫ Q.ι)
    have hg₀ := (congrArg (· ≫ πM) hGM).trans hwM
    have hy₀ := (congrArg (· ≫ πA) hYA).trans hwA
    apply (fiberPreservesInert_iff_transpose hg₀).2
    have hAQ' := (fiberPreservesInert_iff_transpose hy₀).1 hAQ
    rw [transpose_congr hYA hy₀ hwA] at hAQ'
    intro e he₀ he₁
    rw [transpose_congr hGM hg₀ hwM]
    let e' := e ≫ inv j₀
    have hp (k : (KO r : SSet.{u}) ⟶ O) :
        e' ≫ pullback.snd (w ≫ f) (nullSource r) ≫ (nullArrows r).ι ≫ k =
          e ≫ pullback.snd (w ≫ f) (e₀ r) ≫ k := by
      change (e ≫ inv j₀) ≫ _ = _
      rw [Category.assoc, ← nullPullbackMap_snd_comp _ k, IsIso.inv_hom_id_assoc]
    have h₀ : IsInertEdge r (e' ≫ pullback.snd (w ≫ f) (nullSource r) ≫ nullSource r) :=
      (hp (e₀ r)).symm ▸ he₀
    have h₁ : IsInertEdge r (e' ≫ pullback.snd (w ≫ f) (nullSource r) ≫ nullTarget r) :=
      (hp (e₁ r)).symm ▸ he₁
    have h := hAQ' e' h₀ h₁
    change IsInertEdge (q ≫ r) (e' ≫ transpose evA (w ≫ (y ≫ Q.ι)) hwA) at h
    rw [← hrestr, show e' = e ≫ inv j₀ from rfl, Category.assoc, IsIso.inv_hom_id_assoc] at h
    exact h
  let x := Subcomplex.lift g hmem
  have hx : x ≫ D.ι = g := Subcomplex.lift_ι _ _
  have H (v : Y ⟶ (D : SSet.{u})) (hv : (v ≫ D.ι) ≫ πM = f)
      (hvA : ((v ≫ θ) ≫ Q.ι) ≫ πA = f) :
      transpose evA ((v ≫ θ) ≫ Q.ι) hvA = j ≫ transpose evM (v ≫ D.ι) hv := by
    have hV : v ≫ p = f := (Category.assoc v D.ι πM).symm.trans hv
    let m := pullback.map f (nullSource r) p (nullSource r) v (𝟙 _) (𝟙 O)
      ((Category.comp_id _).trans hV.symm) (by rw [Category.comp_id, Category.id_comp])
    have eA : transpose evA ((v ≫ θ) ≫ Q.ι) hvA =
        m ≫ (pullback.map p (nullSource r) πA (nullSource r)
          (θ ≫ Q.ι) (𝟙 _) (𝟙 O) (by
            change p ≫ 𝟙 O = (θ ≫ Q.ι) ≫ πA
            rw [Category.comp_id, Category.assoc, hθ])
          (by rw [Category.comp_id, Category.id_comp]) ≫ evA) := by
      unfold transpose
      rw [← Category.assoc]
      apply congrArg (· ≫ evA)
      apply pullback.hom_ext <;> simp [m]
    rw [eA, hθev, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ evM)
    have hm₀ : m ≫ pullback.fst p (nullSource r) = pullback.fst f (nullSource r) ≫ v :=
      pullback.lift_fst _ _ _
    have hm₁ : m ≫ pullback.snd p (nullSource r) = pullback.snd f (nullSource r) := by
      rw [show m ≫ pullback.snd p (nullSource r) =
        pullback.snd f (nullSource r) ≫ 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.map, pullback.lift_fst, j, nullPullbackMap, Category.comp_id]
      change m ≫ pullback.fst p (nullSource r) ≫ D.ι = _
      have hj₀ : j ≫ pullback.fst f (e₀ r) = pullback.fst f (nullSource r) := by
        rw [show j ≫ pullback.fst f (e₀ r) = pullback.fst f (nullSource r) ≫ 𝟙 _ from
          pullback.lift_fst _ _ _, Category.comp_id]
      change _ = j ≫ pullback.fst f (e₀ r) ≫ v ≫ D.ι
      rw [← Category.assoc m, hm₀, Category.assoc, ← Category.assoc j, hj₀]
    · simp only [Category.assoc, pullback.map, pullback.lift_snd, j, nullPullbackMap, Category.comp_id]
      change m ≫ pullback.snd p (nullSource r) ≫ (nullArrows r).ι = _
      rw [← Category.assoc, hm₁]
  have hx' : (x ≫ D.ι) ≫ πM = f := hx.symm ▸ hg
  have hcomp (v : Y ⟶ (D : SSet.{u})) (hv : (v ≫ D.ι) ≫ πM = f) :
      ((v ≫ θ) ≫ Q.ι) ≫ πA = f := by
    rw [Category.assoc, Category.assoc, hθ, ← Category.assoc, hv]
  have eq : x ≫ θ = y := by
    apply (cancel_mono Q.ι).1
    apply eq_of_transpose_eq hA _ hy'
    rw [H x hx' (hcomp x hx'), transpose_congr hx hx' hg, hrestrict]
  refine ⟨x, eq, fun v hv => ?_⟩
  have hv' : (v ≫ D.ι) ≫ πM = f := by
    rw [Category.assoc, ← hθ, ← Category.assoc, hv, hy]
  apply (cancel_mono D.ι).1
  apply eq_of_transpose_eq hM hv' hx'
  apply (cancel_epi j).1
  rw [← H v hv' (hcomp v hv'), ← H x hx' (hcomp x hx')]
  exact transpose_congr (congrArg (· ≫ Q.ι) (hv.trans eq.symm)) _ _

end ZeroRestriction

section ModuleFamily

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)

private theorem moduleZeroFiber_product {O Alg B : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {b : B ⟶ Alg ⊗ O}
    (hL : ∀ (Y : SSet.{u}) (z : Y ⟶ Alg ⊗ O), z ≫ snd Alg O ≫ r = overZero Y →
      ∃! x : Y ⟶ B, x ≫ b = z) :
    ∃ e : nerveFiber (b ≫ snd Alg O ≫ r) (FinitePointed.obj 0) ≅
        Alg ⊗ nerveFiber r (FinitePointed.obj 0),
      e.hom ≫ fst _ _ = nerveFiberι _ _ ≫ b ≫ fst Alg O := by
  let p := b ≫ snd Alg O ≫ r
  let Z := nerveFiber p (FinitePointed.obj 0)
  let W := nerveFiber r (FinitePointed.obj 0)
  let ν := nerveFiberι p (FinitePointed.obj 0)
  let ω := nerveFiberι r (FinitePointed.obj 0)
  let c : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := overZero Δ[0]
  let s : Z ⟶ (Δ[0] : SSet.{u}) := pullback.snd p c
  let t : W ⟶ (Δ[0] : SSet.{u}) := pullback.snd r c
  have hν : ν ≫ p = overZero Z := pullback.condition.trans (SSet.comp_const _ _)
  have hω : ω ≫ r = overZero W := pullback.condition.trans (SSet.comp_const _ _)
  let a : Alg ⊗ W ⟶ Alg ⊗ O := Alg ◁ ω
  have ha : a ≫ snd Alg O ≫ r = overZero (Alg ⊗ W) := by
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc, hω]
    exact SSet.comp_const _ _
  obtain ⟨x, hx, hu⟩ := hL (Alg ⊗ W) a ha
  let ψ : Z ⟶ Alg ⊗ W := lift (ν ≫ b ≫ fst Alg O)
    (pullback.lift (ν ≫ b ≫ snd Alg O) s (by
      change (ν ≫ b ≫ snd Alg O) ≫ r = s ≫ c
      rw [Category.assoc, Category.assoc]
      exact pullback.condition))
  have hψ₀ : ψ ≫ fst Alg W = ν ≫ b ≫ fst Alg O := lift_fst _ _
  have hψ₁ : (ψ ≫ snd Alg W) ≫ ω = ν ≫ b ≫ snd Alg O := by
    rw [show ψ ≫ snd Alg W = _ from lift_snd _ _]
    exact pullback.lift_fst _ _ _
  have hψ : ψ ≫ a = ν ≫ b := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, hψ₀, Category.assoc ν]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, hψ₁, Category.assoc]
  let l : Alg ⊗ W ⟶ Z := pullback.lift x (snd Alg W ≫ t) (by
    change x ≫ b ≫ snd Alg O ≫ r = (snd Alg W ≫ t) ≫ c
    rw [← Category.assoc x b, hx, ha]
    exact (SSet.comp_const _ _).symm)
  have hl : l ≫ ν = x := pullback.lift_fst _ _ _
  have h₀ : l ≫ ψ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hψ₀, ← Category.assoc l, hl, ← Category.assoc x, hx,
        whiskerLeft_fst, Category.id_comp]
    · apply pullback.hom_ext
      · change ((l ≫ ψ) ≫ snd Alg W) ≫ ω = (𝟙 _ ≫ snd Alg W) ≫ ω
        rw [Category.assoc l ψ, Category.assoc l, hψ₁, ← Category.assoc l, hl,
          ← Category.assoc x, hx, whiskerLeft_snd, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : ψ ≫ l = 𝟙 _ := by
    apply pullback.hom_ext
    · have hZ : (ν ≫ b) ≫ snd Alg O ≫ r = overZero Z :=
        (Category.assoc ν b _).trans hν
      obtain ⟨z, hz, hz'⟩ := hL Z (ν ≫ b) hZ
      rw [Category.assoc, hl, Category.id_comp]
      exact (hz' (ψ ≫ x) (by
        change (ψ ≫ x) ≫ b = ν ≫ b
        rw [Category.assoc, hx, hψ])).trans (hz' ν rfl).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨⟨ψ, l, h₁, h₀⟩, hψ₀⟩

private theorem moduleOperadFamily_of_pairedComparison
    {O C P AAlg : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : P ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    {πA : AAlg ⟶ O} {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r) q AAlg πA evA hevA)
    {Alg : SSet.{u}} [Alg.Quasicategory]
    (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hθ : θ ≫ (partialAlgebras r q πA evA).ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πA (nullSource r)
        (θ ≫ (partialAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
          ((Category.comp_id _).trans ((Category.assoc _ _ _).trans hθ).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (Category.comp_id _) (Category.comp_id _) ≫ evM)
    {φ : Alg ⊗ O ⟶ (partialAlgebras r q πA evA : SSet.{u})}
    (hφ : φ ≫ (partialAlgebras r q πA evA).ι ≫ πA = snd Alg O)
    (hφe : categoricalEquivalences φ)
    {B : SSet.{u}} {i : B ⟶ (ModTilde r q πM evM : SSet.{u})} {b : B ⟶ Alg ⊗ O}
    (sq : IsPullback i b θ φ) :
    (∃ _ : B.Quasicategory, IsGeneralizedOperad (b ≫ snd Alg O ≫ r)) ∧
      IsOperadFibration (b ≫ snd Alg O ≫ r) (snd Alg O ≫ r) b ∧
      IsCategoricalFibration (b ≫ fst Alg O) ∧
      IsOperadFamily (b ≫ (Alg ◁ r)) := by
  obtain ⟨⟨hB, hGen⟩, hOp, hEq⟩ := moduleAlgebraPullback hr ha hflat hq hC hM hA θ hθ hθev hφ hφe sq
  have hp' : IsPullback (snd Alg O) (Alg ◁ r) r (snd Alg FinitePointed.nerve) := by
    refine IsPullback.of_bot ?_ (whiskerLeft_snd _ _).symm
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct Alg _) terminalIsTerminal).flip
    rw [whiskerLeft_fst, terminalIsTerminal.hom_ext (r ≫ terminalIsTerminal.from _) (terminalIsTerminal.from O)]
    exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct Alg O) terminalIsTerminal).flip
  have hp := categoricalFibrations.of_isPullback hp' hr.1.categoricalFibrations
  have hpf : IsCategoricalFibration (b ≫ (Alg ◁ r)) :=
    (isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations.comp_mem _ _ ((isCategoricalFibration_iff_categoricalFibrations _).1 hOp.2) hp)
  have hAlg : categoricalFibrations (fst Alg O) :=
    categoricalFibrations.of_isPullback
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct Alg O) terminalIsTerminal).flip
      ((quasicategory_iff_categoricalFibrations_terminal_from O).1 inferInstance)
  refine ⟨⟨hB, hGen⟩, hOp, (isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations.comp_mem _ _
      ((isCategoricalFibration_iff_categoricalFibrations _).1 hOp.2) hAlg), ?_⟩
  have hs : (b ≫ (Alg ◁ r)) ≫ snd Alg FinitePointed.nerve = b ≫ snd Alg O ≫ r := by
    rw [Category.assoc, whiskerLeft_snd]
  have ht : (b ≫ (Alg ◁ r)) ≫ fst Alg FinitePointed.nerve = b ≫ fst Alg O := by
    rw [Category.assoc, whiskerLeft_fst]
  apply (isOperadFamily_iff_isGeneralizedOperad hpf).2
  refine ⟨⟨hB, hs.symm ▸ hGen⟩, fun e he => ?_, ?_⟩
  · apply (isInertEdge_snd_iff _).2
    refine ⟨by rw [Category.assoc, hs]; exact (hs ▸ he).1, ?_⟩
    rw [Category.assoc, ht]
    exact hEq e (hs ▸ he)
  · have hL (Y : SSet.{u}) (z : Y ⟶ Alg ⊗ O) (hz : z ≫ snd Alg O ≫ r = overZero Y) :
        ∃! x : Y ⟶ B, x ≫ b = z := by
      obtain ⟨y, hy, hy'⟩ := existsUnique_nullArrowRestriction_of_overZero hM hA θ hθ hθev
        (z ≫ snd Alg O) ((Category.assoc _ _ _).trans hz) (z ≫ φ) (by rw [Category.assoc, hφ])
      refine ⟨sq.lift y z hy, sq.lift_snd _ _ _, fun x hx => ?_⟩
      apply sq.hom_ext
      · rw [sq.lift_fst]
        apply hy'
        rw [Category.assoc, sq.w, ← Category.assoc, hx]
      · rw [sq.lift_snd, hx]
    obtain ⟨e, he⟩ := moduleZeroFiber_product hL
    have h0 := (isInfinityOperad_iff_isGeneralizedOperad.1 hr).2
    have h0' := (kanComplex_and_isWeaklyContractible_iff (stdSimplex.isTerminalObj₀.from _)).1 h0
    intro n
    rw [ht, hs, ← he]
    have hprod : IsPullback (snd Alg (nerveFiber r (FinitePointed.obj 0))) (fst Alg _)
        (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from Alg) :=
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct Alg _) stdSimplex.isTerminalObj₀).flip
    let : HasLiftingProperty (boundary.{u} n).ι
        (stdSimplex.isTerminalObj₀.from (nerveFiber r (FinitePointed.obj 0))) := h0' n
    have hπ := hprod.hasLiftingProperty (boundary.{u} n).ι
    exact (HasLiftingProperty.iff_of_arrow_iso_right _
      (Arrow.isoMk' (e.hom ≫ fst Alg _) (fst Alg _) e (Iso.refl Alg) (Category.comp_id _).symm)).2 hπ

end ModuleFamily

section OperadicAlgebras

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (IsPointed)

/-- HA Remark 3.3.3.16 and Theorem 3.3.3.9. The pullback defining modules over
algebras is a generalized operad. Its projection is a fibration of generalized
operads, and it forms a family of ∞-operads over the category of algebras.
In particular, the operad of modules over a fixed algebra is an ∞-operad
by `IsOperadFamily`'s fiber condition. -/
theorem moduleOperadFamily
    {O C P AAlg : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : P ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    {πA : AAlg ⟶ O} {evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA ((nullArrows r).ι ≫ e₀ r) ≫ (nullArrows r).ι ≫ e₁ r}
    (hr : IsInfinityOperad r) (hO : IsPointed O)
    (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hC : IsGeneralizedOperad (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q P πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA) :
    let D := ModTilde r q πM evM
    let a₀ := (nullArrows r).ι ≫ e₀ r
    let a₁ := (nullArrows r).ι ≫ e₁ r
    let Q := fullSubcategory AAlg fun v ↦ FiberPreservesInert r q
      (nullArrows r : SSet.{u}) a₀ a₁ AAlg πA evA (HomotopyCategory.objEquiv v)
    let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory F fun v ↦ IsOperadMap r (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (HomotopyCategory.objEquiv v)).left
    let evAlg := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    ∀ (θ : (D : SSet.{u}) ⟶ (Q : SSet.{u})) (hθ : θ ≫ Q.ι ≫ πA = D.ι ≫ πM),
      (pullback.map (D.ι ≫ πM) a₀ πA a₀ (θ ≫ Q.ι) (𝟙 _) (𝟙 O)
          ((Category.comp_id _).trans ((Category.assoc _ _ _).trans hθ).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ evA =
        pullback.map (D.ι ≫ πM) a₀ πM (e₀ r) D.ι (nullArrows r).ι (𝟙 O)
          (Category.comp_id _) (Category.comp_id _) ≫ evM) →
    ∀ (φ : (Alg : SSet.{u}) ⊗ O ⟶ (Q : SSet.{u})) (hφ : φ ≫ Q.ι ≫ πA = snd (Alg : SSet.{u}) O),
      (pullback.map (snd (Alg : SSet.{u}) O) a₀ πA a₀ (φ ≫ Q.ι)
          (𝟙 _) (𝟙 O) (by rw [Category.assoc, hφ, Category.comp_id])
          (by rw [Category.id_comp, Category.comp_id]) ≫ evA =
        lift (pullback.snd _ _ ≫ a₁) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫ evAlg) →
    ∀ {B : SSet.{u}} {i : B ⟶ (D : SSet.{u})} {b : B ⟶ (Alg : SSet.{u}) ⊗ O},
      IsPullback i b θ φ →
        (∃ _ : B.Quasicategory, IsGeneralizedOperad (b ≫ snd (Alg : SSet.{u}) O ≫ r)) ∧
        IsOperadFibration (b ≫ snd (Alg : SSet.{u}) O ≫ r) (snd (Alg : SSet.{u}) O ≫ r) b ∧
        IsCategoricalFibration (b ≫ fst (Alg : SSet.{u}) O) ∧
        IsOperadFamily (b ≫ ((Alg : SSet.{u}) ◁ r)) := by
  intro D a₀ a₁ Q F Alg evAlg θ hθ hθev φ hφ hφev B i b sq
  have hN := isCartesianFibration_nullArrows_source hr
  have hq' := (isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hπA := categoricalFibrations_of_isPushforward hN.categoricalFibrations
    (isFlat_of_isCartesianFibration hN) hq' hA
  let : InnerFibration πA := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hπA)
  let : AAlg.Quasicategory := quasicategory_of_innerFibration πA
  let : F.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 O)
  let : (Alg : SSet.{u}).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory _
  have hφe : categoricalEquivalences φ :=
    categoricalEquivalences_nullArrowAlgebraComparison (trivialKanFibrations_nullArrowEvaluation hr hO)
      hN.categoricalFibrations hA φ hφ hφev
  exact moduleOperadFamily_of_pairedComparison hr ha hflat hq hC hM hA θ hθ hθev hφ hφe sq

end OperadicAlgebras

end

end HigherAlgebra.Module
