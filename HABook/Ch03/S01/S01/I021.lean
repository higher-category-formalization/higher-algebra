module

public import HASpec.Ch03.S01.S01.I021
import HABook.Ch02.S01.S02.I004
import all HABook.Ch03.S01.S01.I002
import all HABook.Ch03.S01.S01.I015
import all HABook.Ch03.S01.S01.I016
import all HABook.Ch03.S01.S01.I020
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsForward
import all HigherAlgebra.Operad.ConcatenationUniqueness
import all HigherAlgebra.Operad.Generalized.PullbackFibers
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import all HigherAlgebra.Operad.StrictConcatenation
import all HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.TensorFunctorStability
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherAlgebra.Operad.MultimorphismSpace
import Mathlib.Logic.Equiv.Sum
import all HABook.Ch03.S01.S01.I010
import all HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.Generalized.RightFibrations
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.AlgebraLimits.InertLift
import HigherAlgebra.Quasicategory.RelativeLimitArrows
import HigherAlgebra.Limits.SquareSimplices
import HigherToposTheory.Chapter7.PullbackSquareFibres

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.HomotopicCones

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.Operad.StrictConcatenation (actSub)
open HigherAlgebra.Monoidal.RelativeTensorFunctor
  (activeSubcomplex activeSubcomplex_eq_actSub activeMap activeMap_ι isActive isActive_iff_preimage)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsEquivalenceEdge fullSubcategory nerveEdge relativeSimplicialUndercategory simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeVertex simplicialUndercategoryProjection
  simplicialUndercategoryRelativeComparison trivialKanFibrations)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge_yoneda)
open HigherToposTheory.NerveSimplices (edge_exists eq_of_edge_eq)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open SmashPattern (Decomposition ordinary)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose)
open HigherToposTheory (IsSquareWithSides simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)
open HigherToposTheory.SliceClassification (exists_square_of_comp_eq)
open MonoidalClosed (curry_uncurry)
open scoped Simplicial

universe u v

namespace HABook

private theorem isActive_iff_nonbasepoint {M N : FinitePointed.{v}} (f : M ⟶ N) :
    isActive f ↔ ∀ i : ULift.{v} (Fin M.arity), f.toFun (some i) ≠ none := by
  refine forall_congr' fun i ↦ ?_
  exact (exists_congr fun _ ↦ eq_comm).trans Option.ne_none_iff_exists.symm

/-- The active subcomplex presented using the pointwise test in HA 3.1.1.21. -/
private def pointwiseActive {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) : X.Subcomplex where
  obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
    ∃ (M N : FinitePointed.{v}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (X.map e.op s) ≫ p = nerveEdge f ∧
        ∀ i : ULift.{v} (Fin M.arity), f.toFun (some i) ≠ none}
  map g s hs e := by
    have h := hs (e ≫ g.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

private theorem pointwiseActive_eq {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    pointwiseActive p = actSub p := by
  refine Eq.trans ?_ (activeSubcomplex_eq_actSub p)
  ext n s
  change (∀ e : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{v}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (X.map e.op s) ≫ p = nerveEdge f ∧
        ∀ i, f.toFun (some i) ≠ none) ↔
    (∀ e : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{v}) (f : M ⟶ N),
      p.app (op ⦋1⦌) (X.map e.op s) = ComposableArrows.mk₁ f ∧ isActive f)
  refine forall_congr' fun e ↦ exists_congr fun M ↦ exists_congr fun N ↦
    exists_congr fun f ↦ and_congr ?_ (isActive_iff_nonbasepoint f).symm
  rw [← SSet.yonedaEquiv.apply_eq_iff_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    HigherToposTheory.yonedaEquiv_nerveEdge]

private def activeIso {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    (pointwiseActive p : SSet.{v}) ≅ (actSub p : SSet.{v}) :=
  eqToIso (congrArg (fun A : X.Subcomplex ↦ (A : SSet.{v})) (pointwiseActive_eq p))

private theorem activeIso_hom_ι {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    (activeIso p).hom ≫ (actSub p).ι = (pointwiseActive p).ι := by
  have inclusion {A B : X.Subcomplex} (h : A = B) :
      (eqToIso (congrArg (fun T : X.Subcomplex ↦ (T : SSet.{v})) h)).hom ≫ B.ι = A.ι := by
    cases h
    exact Category.id_comp _
  exact inclusion (pointwiseActive_eq p)

private theorem activeIso_inv_ι {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    (activeIso p).inv ≫ (pointwiseActive p).ι = (actSub p).ι := by
  rw [← activeIso_hom_ι p, Iso.inv_hom_id_assoc]

private theorem activeSquare {K C O : SSet.{v}} {q : C ⟶ O}
    {r : O ⟶ FinitePointed.nerve.{v}}
    {qAct : (actSub (q ≫ r) : SSet.{v}) ⟶ (actSub r : SSet.{v})}
    (hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    {p : K ⟶ (pointwiseActive (q ≫ r) : SSet.{v})}
    {p₀ : simplicialRightCone K ⟶ (pointwiseActive r : SSet.{v})}
    (h : simplicialRightConeDiagram.app K ≫ p₀ ≫ (pointwiseActive r).ι =
      p ≫ (pointwiseActive (q ≫ r)).ι ≫ q) :
    simplicialRightConeDiagram.app K ≫ p₀ ≫ (activeIso r).hom =
      (p ≫ (activeIso (q ≫ r)).hom) ≫ qAct := by
  apply (cancel_mono (actSub r).ι).1
  rwa [Category.assoc, Category.assoc, activeIso_hom_ι, Category.assoc, Category.assoc,
    hqAct, ← Category.assoc (activeIso (q ≫ r)).hom, activeIso_hom_ι]

/-- Insert the moving coordinate into the product, with the other coordinates fixed. -/
private noncomputable def slice {I : Type v} [DecidableEq I] {A : I → SSet.{v}} (i : I)
    (x : ∀ j, (A j) _⦋0⦌) : A i ⟶ ∏ᶜ A :=
  Pi.lift fun j ↦ if h : j = i then eqToHom (congrArg A h.symm) else SSet.const (x j)

private theorem exists_slice_of_section {I : Type v} [DecidableEq I]
    {A : I → SSet.{v}} {i : I} {s : A i ⟶ ∏ᶜ A} (a : (A i) _⦋0⦌)
    (hs : s ≫ Pi.π A i = 𝟙 _) (hconst : ∀ j, j ≠ i → ∃ x, s ≫ Pi.π A j = SSet.const x) :
    ∃ x, s = slice i x := by
  choose z hz using hconst
  let x (j : I) : (A j) _⦋0⦌ :=
    if h : j = i then (congrArg (fun k ↦ (A k) _⦋0⦌) h.symm) ▸ a else z j h
  refine ⟨x, Pi.hom_ext _ _ fun j ↦ ?_⟩
  rw [slice, Pi.lift_comp_π]
  by_cases h : j = i
  · subst j
    rw [dite_eq_left rfl, eqToHom_refl, hs]
  · rw [dite_eq_right h, hz j h]
    congr 1
    exact (dite_eq_right h).symm

private theorem tensorPreservesSections {K O C : SSet.{v}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{v}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hc : IsInfinityOperad (q ≫ r))
    {N : FinitePointed.{v}} {T U : O _⦋0⦌} {Z : ULift.{v} (Fin N.arity) → O _⦋0⦌}
    {g : ∀ i, Edge T (Z i)} {f : Edge T U} (hsum : IsDirectSum r Z T g)
    {G₀ G : (∏ᶜ fun j ↦ strictFiber q (Z j)) ⟶ strictFiber q U}
    (hG₀ : IsTensorFunctor q g f G₀) (hG : IsTensorFunctor q g f G)
    (hpres : ∀ i (x : ∀ j, (strictFiber q (Z j)) _⦋0⦌) (c : simplicialRightCone K ⟶ strictFiber q (Z i)),
      IsColimitDiagram c → IsColimitDiagram (c ≫ slice i x ≫ G₀))
    (i : ULift.{v} (Fin N.arity)) (s : strictFiber q (Z i) ⟶ ∏ᶜ fun j ↦ strictFiber q (Z j))
    (hs : s ≫ Pi.π _ i = 𝟙 _) (hconst : ∀ j, j ≠ i → ∃ x, s ≫ Pi.π _ j = SSet.const x)
    (c : simplicialRightCone K ⟶ strictFiber q (Z i)) (hcol : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ s ≫ G) := by
  let : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (strictFiber q U).Quasicategory := quasicategory_strictFiber U
  have h := hr.areHomotopic_of_isTensorFunctor hq hc hsum
    (fun j ↦ Edge.CompStruct.idComp (g j)) (Edge.CompStruct.idComp f) hG₀ hG
  obtain ⟨x, hx⟩ := exists_slice_of_section (A := fun j ↦ strictFiber q (Z j)) (i := i)
    (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) hs hconst
  apply (HigherToposTheory.isColimitDiagram_comp_iff_of_areHomotopic (h.comp_left s) c).1
  rw [hx]
  exact hpres i x c hcol

section Envelope

private abbrev one : FinitePointed.{v} := FinitePointed.obj 1
private abbrev two : FinitePointed.{v} := FinitePointed.obj 2

/-- The envelope tensor predicate of HA 3.1.1.20. -/
private abbrev IsEnvelopeTensor {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
    (G : (actSub p : SSet.{v}) ⊗ (actSub p : SSet.{v}) ⟶ (actSub p : SSet.{v})) : Prop :=
  let q := monoidalEnvelopeProj p
  let D := nerveFiber q two
  let U := nerveFiber q one
  ∃ e : U ≅ (actSub p : SSet.{v}),
    e.hom ≫ (actSub p).ι = nerveFiberι q one ≫ RelativeEnvelope.source (𝟙 _) p ∧
    ∃ (P : ULift.{v} (Fin 2) → (D ⟶ U)) (L : D ⟶ U),
      (∀ i, ∃ H, IsEdgeTransport q (nerve.edgeMk (FinitePointed.ρ two i)) (P i) H) ∧
      (∃ H, IsEdgeTransport q (nerve.edgeMk (FinitePointed.allToOne two)) L H) ∧
      AreHomotopic (lift (P ⟨0⟩ ≫ e.hom) (P ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem envelopeTensor_areHomotopic {X : SSet.{v}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{v}} (hp : IsInfinityOperad p)
    {F G : (actSub p : SSet.{v}) ⊗ (actSub p : SSet.{v}) ⟶ (actSub p : SSet.{v})}
    (hF : IsEnvelopeTensor p F) (hG : IsEnvelopeTensor p G) : AreHomotopic F G := by
  let q := monoidalEnvelopeProj p
  let A : SSet.{v} := actSub p
  let U := nerveFiber q one
  let I := ULift.{v} (Fin 2)
  let P : SSet.{v} := ∏ᶜ fun _ : I ↦ U
  obtain ⟨hEnv, hq, hqOp⟩ := monoidalEnvelope_isSymmetricMonoidal p hp
  let : (monoidalEnvelope p).Quasicategory := hEnv
  obtain ⟨e, he, R, L, hR, hL, hF⟩ := hF
  obtain ⟨e', he', R', L', hR', hL', hG⟩ := hG
  have ee : e = e' := Iso.ext ((cancel_mono (actSub p).ι).1 (he.trans he'.symm))
  subst e'
  let b : P ⟶ A ⊗ A := lift (Pi.π _ (⟨0⟩ : I) ≫ e.hom) (Pi.π _ (⟨1⟩ : I) ≫ e.hom)
  let a : A ⊗ A ⟶ P := Pi.lift fun i : I ↦
    (if i.down = 0 then fst A A else snd A A) ≫ e.inv
  have hab : a ≫ b = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc a, Pi.lift_comp_π]
      rw [ite_eq_left rfl, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc a, Pi.lift_comp_π]
      have h : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  let g (i : I) := nerve.edgeMk (FinitePointed.ρ two i)
  let f := nerve.edgeMk (FinitePointed.allToOne two)
  have pack (B : A ⊗ A ⟶ A) (E : I → (nerveFiber q two ⟶ U)) (M : nerveFiber q two ⟶ U)
      (hE : ∀ i, ∃ H, IsEdgeTransport q (g i) (E i) H)
      (hM : ∃ H, IsEdgeTransport q f M H)
      (hB : AreHomotopic (lift (E ⟨0⟩ ≫ e.hom) (E ⟨1⟩ ≫ e.hom) ≫ B) (M ≫ e.hom)) :
      IsTensorFunctor q g f (b ≫ B ≫ e.inv) := by
    refine ⟨E, M, hE, hM, ?_⟩
    have hpair : Pi.lift E ≫ b = lift (E ⟨0⟩ ≫ e.hom) (E ⟨1⟩ ≫ e.hom) := by
      rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc, ← Category.assoc, Pi.lift_comp_π,
        Pi.lift_comp_π]
    change AreHomotopic (Pi.lift E ≫ (b ≫ B ≫ e.inv)) M
    rw [← Category.assoc (Pi.lift E) b, hpair]
    have h := hB.comp_right e.inv
    rwa [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  have hq' : IsInfinityOperad (q ≫ 𝟙 _) := by rwa [Category.comp_id]
  have h := isInfinityOperad_id.areHomotopic_of_isTensorFunctor hq hq'
    (isDirectSum_edgeMk_ρ two) (fun i ↦ Edge.CompStruct.idComp (g i)) (Edge.CompStruct.idComp f)
    (pack F R L hR hL hF) (pack G R' L' hR' hL' hG)
  have h' := (h.comp_left a).comp_right e.hom
  have reduce (W : A ⊗ A ⟶ A) : (a ≫ b ≫ W ≫ e.inv) ≫ e.hom = W := by
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc a b W, hab, Category.id_comp]
  rwa [reduce F, reduce G] at h'

end Envelope

private def strictActiveMap {C O : SSet.{v}} (q : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{v}) :
    (actSub (q ≫ r) : SSet.{v}) ⟶ (actSub r : SSet.{v}) :=
  Subcomplex.homOfLE (activeSubcomplex_eq_actSub (q ≫ r)).ge ≫
    activeMap q rfl ≫ Subcomplex.homOfLE (activeSubcomplex_eq_actSub r).le

private theorem strictActiveMap_ι {C O : SSet.{v}} (q : C ⟶ O)
    (r : O ⟶ FinitePointed.nerve.{v}) :
    strictActiveMap q r ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q := by
  dsimp only [strictActiveMap]
  rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι, activeMap_ι,
    ← Category.assoc, Subcomplex.homOfLE_ι]

/-- Apply the comparison of HA 3.1.1.15 to a diagram equivalence. -/
private theorem restrictedComparison_of_areHomotopic {K X Y V : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] (v : V ⟶ X)
    {c d : simplicialRightCone K ⟶ X} (h : AreHomotopic c d) :
    trivialKanFibrations (Operad.ActiveFiberComparison.restrictedComparison
      (simplicialRightConeDiagram.app K) c q v) ↔
      trivialKanFibrations (Operad.ActiveFiberComparison.restrictedComparison
        (simplicialRightConeDiagram.app K) d q v) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  let J := (β_ (Δ[1] : SSet.{v}) (simplicialRightCone K)).hom ≫ H.h
  have hJ (x : (simplicialRightCone K) _⦋0⦌) :
      lift (𝟙 Δ[1]) (SSet.const x) ≫ J = lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
  have heq (x : (simplicialRightCone K) _⦋0⦌) :
      IsEquivalenceEdge (lift (𝟙 Δ[1]) (SSet.const x) ≫ J) := by
    rw [hJ, ← homEdge_yoneda, isEquivalenceEdge_edge_iff]
    exact hH x
  have hco (x : (simplicialRightCone K) _⦋0⦌) :
      IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ J) := by
    rw [hJ, ← homEdge_yoneda]
    let := hH x
    exact isCocartesianEdge_of_isIso_homMk q _
  have ha : IsEquivalenceEdge ((coneApexEdge K ≫ J) ≫ q) := by
    rw [coneApexEdge_eq]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor (heq _) q
  have h₀ : leftEndpoint 0 _ ≫ J = d := by
    rw [← Category.assoc, leftEndpoint, CartesianMonoidalCategory.lift_braiding_hom,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact H.h₁
  have h₁ : leftEndpoint 1 _ ≫ J = c := by
    rw [← Category.assoc, leftEndpoint, CartesianMonoidalCategory.lift_braiding_hom,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
    exact H.h₀
  have hh := restrictedComparison_iff_of_cocartesianCylinder q v J hco ha
  rwa [h₀, h₁] at hh

/-- The envelope weak test of HA 3.1.1.20, with its selected target subcomplex. -/
private abbrev envelopeWeak {K X Y : SSet.{v}} {p : X ⟶ FinitePointed.nerve.{v}}
    (qA : (actSub p : SSet.{v}) ⟶ Y) (d : simplicialRightCone K ⟶ (actSub p : SSet.{v})) :
    Prop :=
  let i := simplicialRightConeDiagram.app K
  let U : (relativeSimplicialUndercategory i d qA).Subcomplex :=
    fullSubcategory _ fun x ↦ p.app (op ⦋0⦌) ((actSub p).ι.app (op ⦋0⦌)
      ((pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ d)).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv x))) = unaryArity
  trivialKanFibrations (pullback.snd (simplicialUndercategoryRelativeComparison i d qA) U.ι)

open HigherAlgebra.Operad.ActiveFiberComparison (restrictedComparison) in
set_option backward.isDefEq.respectTransparency false in
/-- Reuse the envelope realization of an ordered tensor from HA 3.1.1.20 and
transfer the weak test to that tensor. -/
private theorem weak_of_orderedTensor {K C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {r : O ⟶ FinitePointed.nerve.{v}}
    (hc : IsInfinityOperad (q ≫ r))
    {d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})}
    {G : (actSub (q ≫ r) : SSet.{v}) ⊗ (actSub (q ≫ r) : SSet.{v}) ⟶
      (actSub (q ≫ r) : SSet.{v})}
    (hG : IsEnvelopeTensor (q ≫ r) G)
    (hweak : ∀ z : (actSub (q ≫ r) : SSet.{v}) _⦋0⦌,
      envelopeWeak (strictActiveMap q r) (d ≫ lift (𝟙 _) (SSet.const z) ≫ G))
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{v})) ⟶ (actSub (q ≫ r) : SSet.{v})}
    (hF : StrictConcatenation.IsConcat 2 (q ≫ r) F)
    (z : (actSub (q ≫ r) : SSet.{v}) _⦋0⦌)
    (v : strictFiber (q ≫ r) unaryArity ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hv : v ≫ (actSub (q ≫ r)).ι = pullback.fst _ _) :
    trivialKanFibrations (restrictedComparison (simplicialRightConeDiagram.app K)
      (d ≫ lift (𝟙 _) (SSet.const z) ≫ OrderedBinary.pairToFinTwo _ ≫ F) (strictActiveMap q r) v) := by
  let A := (actSub (q ≫ r) : SSet.{v})
  let F' := OrderedBinary.pairToFinTwo A ≫ F
  have hF' : StrictConcatenation.IsConcat 2 (q ≫ r) (OrderedBinary.finTwoToPair A ≫ F') := by
    change StrictConcatenation.IsConcat 2 (q ≫ r)
      (OrderedBinary.finTwoToPair A ≫ OrderedBinary.pairToFinTwo A ≫ F)
    rw [← Category.assoc, OrderedBinary.finTwoToPair_pairToFinTwo, Category.id_comp]
    exact hF
  have hTensor : IsEnvelopeTensor (q ≫ r) F' := orderedConcatenation_isEnvelopeTensor hc hF'
  let : InnerFibration (actSub (q ≫ r)).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : (actSub (q ≫ r) : SSet.{v}).Quasicategory :=
    quasicategory_of_innerFibration (actSub (q ≫ r)).ι
  let : (actSub r : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
  let : InnerFibration (strictActiveMap q r) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (ActiveFiberComparison.isPullback_activeSub r q _
      (strictActiveMap_ι q r)) (mem_innerFibrations q))
  let l := d ≫ lift (𝟙 A) (SSet.const z)
  have h := (envelopeTensor_areHomotopic hc hG hTensor).comp_left l
  have hTest := (envelopeWeak_iff_restrictedComparison
    (simplicialRightConeDiagram.app K) (d ≫ lift (𝟙 A) (SSet.const z) ≫ G)
    (strictActiveMap q r) v hv).1 (hweak z)
  have h₀ : l ≫ G = d ≫ lift (𝟙 A) (SSet.const z) ≫ G := Category.assoc _ _ _
  have h₁ : l ≫ F' = d ≫ lift (𝟙 A) (SSet.const z) ≫ OrderedBinary.pairToFinTwo A ≫ F :=
    Category.assoc _ _ _
  rw [h₀, h₁] at h
  exact (restrictedComparison_of_areHomotopic (strictActiveMap q r) v h).1 hTest

private theorem restrictedComparison_subcomplexCongr {K C O V : SSet.{v}}
    {A A' : C.Subcomplex} {B B' : O.Subcomplex} (eA : A = A') (eB : B = B')
    {d : simplicialRightCone K ⟶ (A : SSet.{v})}
    {d' : simplicialRightCone K ⟶ (A' : SSet.{v})}
    {q : (A : SSet.{v}) ⟶ (B : SSet.{v})} {q' : (A' : SSet.{v}) ⟶ (B' : SSet.{v})}
    {v : V ⟶ (A : SSet.{v})} {v' : V ⟶ (A' : SSet.{v})}
    (f : C ⟶ O) (hd : d ≫ A.ι = d' ≫ A'.ι)
    (hq : q ≫ B.ι = A.ι ≫ f) (hq' : q' ≫ B'.ι = A'.ι ≫ f)
    (hv : v ≫ A.ι = v' ≫ A'.ι) :
    trivialKanFibrations (ActiveFiberComparison.restrictedComparison
      (simplicialRightConeDiagram.app K) d q v) ↔
    trivialKanFibrations (ActiveFiberComparison.restrictedComparison
      (simplicialRightConeDiagram.app K) d' q' v') := by
  subst A' B'
  obtain rfl := (cancel_mono A.ι).1 hd
  obtain rfl := (cancel_mono B.ι).1 (hq.trans hq'.symm)
  obtain rfl := (cancel_mono A.ι).1 hv
  rfl

/-- The weak test in HA 3.1.1.21 writes the source projection as the
composite through the relative undercategory. -/
private theorem weakPullbackLift_iff {K X Y V : SSet.{v}}
    (d : simplicialRightCone K ⟶ X) (q : X ⟶ Y) (v : V ⟶ X) :
    let i := simplicialRightConeDiagram.app K
    let comp := simplicialUndercategoryRelativeComparison i d q
    let projRel := pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ d)
    trivialKanFibrations (pullback.lift
      (pullback.fst (comp ≫ projRel) v ≫ comp)
      (pullback.snd (comp ≫ projRel) v)
      (by exact (Category.assoc _ _ _).trans pullback.condition) :
        pullback (comp ≫ projRel) v ⟶ pullback projRel v) ↔
    trivialKanFibrations (ActiveFiberComparison.restrictedComparison i d q v) := by
  intro i comp projRel
  let s := simplicialUndercategoryProjection d
  let a := ActiveFiberComparison.restrictedComparison i d q v
  have hbase : comp ≫ projRel = s :=
    HigherToposTheory.simplicialUndercategoryRelativeComparison_projection i d q
  let e := pullback.congrHom (g₁ := v) hbase rfl
  let b : pullback (comp ≫ projRel) v ⟶ pullback projRel v :=
    pullback.lift (pullback.fst _ _ ≫ comp) (pullback.snd _ _)
      (by exact (Category.assoc _ _ _).trans pullback.condition)
  have hfst : e.hom ≫ pullback.fst s v = pullback.fst (comp ≫ projRel) v := by
    dsimp only [e]
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  have hsnd : e.hom ≫ pullback.snd s v = pullback.snd (comp ≫ projRel) v := by
    dsimp only [e]
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  have eq : e.hom ≫ a = b := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      change e.hom ≫ (ActiveFiberComparison.restrictedComparison i d q v ≫ pullback.fst _ _) =
        b ≫ pullback.fst _ _
      rw [ActiveFiberComparison.restrictedComparison, pullback.map, pullback.lift_fst, pullback.lift_fst]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ comp) hfst)
    · rw [Category.assoc]
      change e.hom ≫ (ActiveFiberComparison.restrictedComparison i d q v ≫ pullback.snd _ _) =
        b ≫ pullback.snd _ _
      rw [ActiveFiberComparison.restrictedComparison, pullback.map, pullback.lift_snd, pullback.lift_snd,
        Category.comp_id, hsnd]
  exact trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk e (Iso.refl _) (eq.trans (Category.comp_id _).symm))

section OrderedConcatenation

private abbrev B := FinitePointed.nerve.{v}
private abbrev I := (Δ[1] : SSet.{v})
private abbrev atEnd (i : Fin 2) {D : SSet.{v}} : D ⟶ D ⊗ I :=
  lift (𝟙 D) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private theorem nerveEdge_end_left {M N : FinitePointed.{v}} (f : M ⟶ N) :
    (nerveEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = ComposableArrows.mk₀ M := by
  exact ComposableArrows.ext₀ rfl

private theorem nerveEdge_end_right {M N : FinitePointed.{v}} (f : M ⟶ N) :
    (nerveEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ComposableArrows.mk₀ N := by
  exact ComposableArrows.ext₀ rfl

private theorem exists_nerveEdge_at {M N : FinitePointed.{v}} (e : I ⟶ B)
    (h₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = ComposableArrows.mk₀ M)
    (h₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ComposableArrows.mk₀ N) :
    ∃ f : M ⟶ N, e = nerveEdge f := by
  obtain ⟨M', N', f, hf⟩ := edge_exists e
  have hM : M' = M := congrArg (·.obj 0) ((nerveEdge_end_left f).symm.trans
    ((ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) _).trans h₀))
  have hN : N' = N := congrArg (·.obj 0) ((nerveEdge_end_right f).symm.trans
    ((ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) _).trans h₁))
  subst M' N'
  exact ⟨f, hf.symm⟩

private theorem squareOf_commutes {M N M' N' : FinitePointed.{v}}
    {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'} {σ : I ⊗ I ⟶ B}
    (hs : IsSquareOf f g h k σ) : f ≫ h = g ≫ k := by
  obtain ⟨a, b, d, e, hσ⟩ := HigherAlgebra.Limits.exists_isSquareWithSides σ
  obtain ⟨ha, hb, hd, he⟩ := (isSquareOf_comp_iff (q := 𝟙 _) hσ).1 (by rwa [Category.comp_id])
  obtain ⟨c, ⟨s⟩, ⟨t⟩, _⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides hσ
  exact eq_of_edge_eq
    (((symm_edge_comp_eq_nerveEdge_iff c _).2 (ha.comp s hd)).symm.trans
      ((symm_edge_comp_eq_nerveEdge_iff c _).2 (hb.comp t he)))

private theorem eq_of_decomposition_comp {J : Type v} {A M : FinitePointed.{v}}
    {N : J → FinitePointed.{v}} {f : ∀ i, M ⟶ N i} (hf : Decomposition f)
    {a b : A ⟶ M} (h : ∀ i, a ≫ f i = b ≫ f i) : a = b := by
  obtain ⟨hinert, α, hα⟩ := hf
  apply Pointed.Hom.ext
  funext x
  cases ha : a.toFun x with
  | none =>
    cases hb : b.toFun x with
    | none => rfl
    | some s =>
      obtain ⟨⟨i, y⟩, rfl⟩ := α.surjective s
      have e : (f i).toFun (a.toFun x) = (f i).toFun (b.toFun x) :=
        congrArg (fun k : A ⟶ N i ↦ k.toFun x) (h i)
      rw [ha, hb, (f i).map_point, hα ⟨i, y⟩] at e
      cases e
  | some s =>
    obtain ⟨⟨i, y⟩, rfl⟩ := α.surjective s
    have e : (f i).toFun (a.toFun x) = (f i).toFun (b.toFun x) :=
      congrArg (fun k : A ⟶ N i ↦ k.toFun x) (h i)
    rw [ha, hα ⟨i, y⟩] at e
    exact ((hinert i y).unique e.symm (hα ⟨i, y⟩)).symm

/-- A projection cylinder restricted to an edge gives an ordinary commutative square. -/
private theorem projectionSquare {D : SSet.{v}} (e : I ⟶ D) {H : D ⊗ I ⟶ B}
    {b a : D ⟶ B} (h₀ : atEnd 0 ≫ H = b) (h₁ : atEnd 1 ≫ H = a)
    {M M' N N' : FinitePointed.{v}}
    {f : M ⟶ M'} {g : M ⟶ N} {h : M' ⟶ N'} {k : N ⟶ N'}
    (hb : e ≫ b = nerveEdge f) (ha : e ≫ a = nerveEdge k)
    (hl : lift (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (𝟙 I) ≫ H = nerveEdge g)
    (hr : lift (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) (𝟙 I) ≫ H = nerveEdge h) :
    IsSquareOf f g h k ((e ▷ I) ≫ H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ι₀ ≫ ((e ▷ I) ≫ H) = _
    rw [← Category.assoc, ι₀_comp, Category.assoc]
    exact (congrArg (e ≫ ·) h₀).trans hb
  · rw [squareLeftEdge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hl
  · rw [squareRightEdge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hr
  · change ι₁ ≫ ((e ▷ I) ≫ H) = _
    rw [← Category.assoc, ι₁_comp, Category.assoc]
    exact (congrArg (e ≫ ·) h₁).trans ha

/-- In the base nerve the top maps of the projection squares are determined by
their common lower edges and by the block projections at the endpoints. -/
private theorem projectionCylinders_eq {D : SSet.{v}} {J : Type v}
    {a a' : D ⟶ B} {b : J → (D ⟶ B)} {H H' : J → (D ⊗ I ⟶ B)}
    (h₀ : ∀ j, atEnd 0 ≫ H j = a) (h₀' : ∀ j, atEnd 0 ≫ H' j = a')
    (h₁ : ∀ j, atEnd 1 ≫ H j = b j) (h₁' : ∀ j, atEnd 1 ≫ H' j = b j)
    {M : D _⦋0⦌ → FinitePointed.{v}} {N : D _⦋0⦌ → J → FinitePointed.{v}}
    (hM : ∀ x, a.app (op ⦋0⦌) x = ComposableArrows.mk₀ (M x))
    (hM' : ∀ x, a'.app (op ⦋0⦌) x = ComposableArrows.mk₀ (M x))
    (hN : ∀ x j, (b j).app (op ⦋0⦌) x = ComposableArrows.mk₀ (N x j))
    {p : ∀ x j, M x ⟶ N x j} (hp : ∀ x, Decomposition (p x))
    (hH : ∀ x j, lift (SSet.const x) (𝟙 I) ≫ H j = nerveEdge (p x j))
    (hH' : ∀ x j, lift (SSet.const x) (𝟙 I) ≫ H' j = nerveEdge (p x j)) :
    a = a' ∧ H = H' := by
  have compare (e : I ⟶ D) : e ≫ a = e ≫ a' ∧ ∀ j, (e ▷ I) ≫ H j = (e ▷ I) ≫ H' j := by
    let x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let y := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    obtain ⟨k, hk⟩ := exists_nerveEdge_at (e ≫ a) (hM x) (hM y)
    obtain ⟨k', hk'⟩ := exists_nerveEdge_at (e ≫ a') (hM' x) (hM' y)
    have chooseBottom (j : J) : ∃ l : N x j ⟶ N y j, e ≫ b j = nerveEdge l :=
      exists_nerveEdge_at (e ≫ b j) (hN x j) (hN y j)
    choose l hl using chooseBottom
    have s (j : J) := projectionSquare e (h₀ j) (h₁ j) hk (hl j) (hH x j) (hH y j)
    have s' (j : J) := projectionSquare e (h₀' j) (h₁' j) hk' (hl j) (hH' x j) (hH' y j)
    have eq : k = k' := eq_of_decomposition_comp (hp y) fun j ↦
      (squareOf_commutes (s j)).trans (squareOf_commutes (s' j)).symm
    subst k'
    exact ⟨hk.trans hk'.symm, fun j ↦ IsSquareOf.eq (s j) (s' j)⟩
  constructor
  · apply nerve_hom_ext_of_edges
    intro z
    have h := congrArg SSet.yonedaEquiv (compare (SSet.yonedaEquiv.symm z)).1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  · funext j
    apply nerve_hom_ext_of_edges
    rintro ⟨z, t⟩
    let e := SSet.yonedaEquiv.symm z
    let g := SSet.yonedaEquiv.symm t
    have h := congrArg (lift (𝟙 I) g ≫ ·) ((compare e).2 j)
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h'
    have pair : SSet.yonedaEquiv (lift e g) = (z, t) := Prod.ext
      (Equiv.apply_symm_apply SSet.yonedaEquiv z) (Equiv.apply_symm_apply SSet.yonedaEquiv t)
    rwa [pair] at h'

open OrderedBinary (binConcatObj binProj1 binProj2 binProjNerve)
open HigherAlgebra.Monoidal.RelativeTensorFunctor (finProj₁ finProj₂)

private theorem finProj_eq_binProj (M N : FinitePointed.{v}) :
    finProj₁ M N = binProj1 M N ∧ finProj₂ M N = binProj2 M N := by
  constructor <;> apply Pointed.Hom.ext <;> funext x
  all_goals change Option (ULift.{v} (Fin (M.arity + N.arity))) at x
  all_goals rcases x with _ | ⟨x⟩
  · rfl
  · obtain ⟨i⟩ := x
    obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i
    · simp [finProj₁, binProj1]
    · simp [finProj₁, binProj1]
  · rfl
  · obtain ⟨i⟩ := x
    obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i
    · simp [finProj₂, binProj2]
    · simp [finProj₂, binProj2]

private def binaryColors (M N : FinitePointed.{v}) : Fin 2 → FinitePointed.{v} :=
  ![M, N]

private def binaryProjection (M N : FinitePointed.{v}) (i : Fin 2) :
    binConcatObj M N ⟶ binaryColors M N i :=
  Fin.cases (binProj1 M N) (fun j ↦ Fin.cases (binProj2 M N) (Fin.elim0 ·) j) i

private theorem binaryDecomposition (M N : FinitePointed.{v}) :
    Decomposition (fun j : ULift.{v} (Fin 2) ↦ binaryProjection M N j.down) := by
  let Q := binaryColors M N
  let t := OrderedBinary.twoBlockCast Q
  let : IsIso t := inferInstanceAs (IsIso (OrderedBinary.twoBlockCast Q))
  have h := ConcatenationUniqueness.precomposeDecomposition
    (StrictConcatenation.orderedBlockDecomposition Q) (inv t)
  have he (j : ULift.{v} (Fin 2)) :
      inv t ≫ StrictConcatenation.orderedBlockProjection Q j.down = binaryProjection M N j.down := by
    obtain ⟨j⟩ := j
    fin_cases j
    · change inv t ≫ StrictConcatenation.orderedBlockProjection Q 0 = binProj1 M N
      rw [OrderedBinary.twoBlockProj_left]
      exact IsIso.inv_hom_id_assoc _ _
    · change inv t ≫ StrictConcatenation.orderedBlockProjection Q 1 = binProj2 M N
      rw [OrderedBinary.twoBlockProj_right]
      exact IsIso.inv_hom_id_assoc _ _
  rw [funext he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem binProjNerve_vertical (M N : FinitePointed.{v}) (i : Fin 2) :
    lift (SSet.const (ComposableArrows.mk₀ M, ComposableArrows.mk₀ N) : I ⟶ B ⊗ B)
      (𝟙 I) ≫ binProjNerve i = nerveEdge (binaryProjection M N i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveEdge, Equiv.apply_symm_apply]
  fin_cases i <;> exact ComposableArrows.ext₁ rfl rfl rfl

private theorem constant_at_vertex {A B : SSet.{v}} (y : B _⦋0⦌) (x : A _⦋0⦌) :
    (SSet.const y : A ⟶ B).app (op ⦋0⦌) x = y := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
  exact ConcreteCategory.congr_hom (B.map_id _) y

/-- The literal ordered concatenation test of HA 3.1.1.21. -/
private def IsOrderedConcatenation {D X : SSet.{v}} (p : X ⟶ B)
    (d : D ⟶ X) (z : X _⦋0⦌) (g : D ⟶ X) : Prop :=
  ∃ H₁ H₂ : D ⊗ I ⟶ X,
    ι₀ ≫ H₁ = g ∧ ι₁ ≫ H₁ = d ∧
    ι₀ ≫ H₂ = g ∧ ι₁ ≫ H₂ = SSet.const z ∧
    ∀ (x : D _⦋0⦌) (M N : FinitePointed.{v}),
      p.app (op ⦋0⦌) (d.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
      p.app (op ⦋0⦌) z = ComposableArrows.mk₀ N →
      let e₁ := lift (SSet.const x : I ⟶ D) (𝟙 I) ≫ H₁
      let e₂ := lift (SSet.const x : I ⟶ D) (𝟙 I) ≫ H₂
      e₁ ≫ p = nerveEdge (finProj₁ M N) ∧ IsCocartesianEdge p e₁ ∧
      e₂ ≫ p = nerveEdge (finProj₂ M N) ∧ IsCocartesianEdge p e₂

private theorem projectionVertex {D X : SSet.{v}} {p : X ⟶ B}
    {g : D ⟶ X} {H : D ⊗ I ⟶ X} (h : ι₀ ≫ H = g)
    (x : D _⦋0⦌) {M N : FinitePointed.{v}} {f : M ⟶ N}
    (hv : lift (SSet.const x) (𝟙 I) ≫ H ≫ p = nerveEdge f) :
    (g ≫ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
  let v := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  have he : (lift (SSet.const x) (𝟙 I) : I ⟶ D ⊗ I).app (op ⦋0⦌) v =
      (ι₀ : D ⟶ D ⊗ I).app (op ⦋0⦌) x := by
    change ((SSet.const x : I ⟶ D).app _ v, v) =
      (x, (SSet.const v : D ⟶ I).app _ x)
    rw [constant_at_vertex, constant_at_vertex]
  have hs := ConcreteCategory.congr_hom (congr_app hv (op ⦋0⦌)) v
  change (H ≫ p).app _ ((lift (SSet.const x) (𝟙 I)).app _ v) = _
    at hs
  rw [he, ← NatTrans.comp_app_apply, ← Category.assoc, h, nerveEdge_end_left] at hs
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- The coherent comparison of concatenations used in HA 3.1.1.8 and 3.1.1.16,
applied to the projection cylinders supplied with a particular diagram. -/
private theorem orderedConcatenation_homotopic {D X : SSet.{v}} [X.Quasicategory]
    {p : X ⟶ B} (hp : IsInfinityOperad p)
    {F : (∏ᶜ fun _ : Fin 2 ↦ (StrictConcatenation.actSub p : SSet.{v})) ⟶
      (StrictConcatenation.actSub p : SSet.{v})} (hF : StrictConcatenation.IsConcat 2 p F)
    (d : D ⟶ (StrictConcatenation.actSub p : SSet.{v}))
    (z : (StrictConcatenation.actSub p : SSet.{v}) _⦋0⦌)
    {g : D ⟶ X} (hg : IsOrderedConcatenation p (d ≫ (StrictConcatenation.actSub p).ι) z.val g) :
    ∃ gA : D ⟶ (StrictConcatenation.actSub p : SSet.{v}), gA ≫ (StrictConcatenation.actSub p).ι = g ∧
      AreHomotopic (lift d (SSet.const z) ≫ OrderedBinary.pairToFinTwo _ ≫ F) gA := by
  let A := (StrictConcatenation.actSub p : SSet.{v})
  let inc : A ⟶ X := (StrictConcatenation.actSub p).ι
  let t : D ⟶ A ⊗ A := lift d (SSet.const z)
  let g₀ := t ≫ OrderedBinary.pairToFinTwo A ≫ F
  let d' : Fin 2 → (D ⟶ A) := ![d, SSet.const z]
  let b' (j : ULift.{v} (Fin 2)) := d' j.down ≫ inc ≫ p
  let source (x : D _⦋0⦌) := ((b' ⟨0⟩).app (op ⦋0⦌) x).obj 0
  let right : FinitePointed.{v} := (p.app (op ⦋0⦌) z.val).obj 0
  let Bx (x : D _⦋0⦌) := binConcatObj (source x) right
  let N (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) := binaryColors (source x) right j.down
  let f (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) : Bx x ⟶ N x j :=
    binaryProjection (source x) right j.down
  let base := t ≫ ((inc ≫ p) ⊗ₘ (inc ≫ p))
  let β (j : ULift.{v} (Fin 2)) := (base ▷ I) ≫ binProjNerve j.down
  have src (x : D _⦋0⦌) :
      p.app (op ⦋0⦌) ((d ≫ inc).app (op ⦋0⦌) x) = ComposableArrows.mk₀ (source x) :=
    ComposableArrows.ext₀ rfl
  have tgt : p.app (op ⦋0⦌) z.val = ComposableArrows.mk₀ right := ComposableArrows.ext₀ rfl
  have hN (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) :
      (b' j).app (op ⦋0⦌) x = ComposableArrows.mk₀ (N x j) := by
    obtain ⟨j⟩ := j
    fin_cases j
    · exact src x
    · change ((SSet.const z ≫ inc ≫ p).app (op ⦋0⦌) x) = ComposableArrows.mk₀ right
      rw [SSet.const_comp]
      rw [constant_at_vertex]
      exact tgt
  have hβ (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) :
      lift (SSet.const x) (𝟙 I) ≫ β j = nerveEdge (f x j) := by
    change lift (SSet.const x) (𝟙 I) ≫ (base ▷ I) ≫ binProjNerve j.down = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    have hx : base.app (op ⦋0⦌) x = (ComposableArrows.mk₀ (source x), ComposableArrows.mk₀ right) := by
      refine Prod.ext (src x) ?_
      change p.app _ (inc.app _ ((SSet.const z : D ⟶ A).app _ x)) = _
      rw [constant_at_vertex]
      exact tgt
    rw [hx]
    exact binProjNerve_vertical (source x) right j.down
  have decomp (x : D _⦋0⦌) : Decomposition (f x) := binaryDecomposition (source x) right
  obtain ⟨_, hlegs⟩ := OrderedBinary.strictlyOrdered p F hF
  choose W hW₀ hW₁ hWp hWco using hlegs
  let H (j : ULift.{v} (Fin 2)) := (t ▷ I) ≫ W j.down
  have hh₀ (j : ULift.{v} (Fin 2)) : ι₀ ≫ H j = g₀ ≫ inc := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, hW₀, ← Category.assoc]
  have hh₁ (j : ULift.{v} (Fin 2)) : ι₁ ≫ H j = d' j.down ≫ inc := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, hW₁, ← Category.assoc]
    obtain ⟨j⟩ := j
    fin_cases j
    · change (t ≫ (if (0 : Fin 2) = 0 then fst A A else snd A A)) ≫ inc = d ≫ inc
      rw [ite_eq_left rfl, CartesianMonoidalCategory.lift_fst]
    · change (t ≫ (if (1 : Fin 2) = 0 then fst A A else snd A A)) ≫ inc = SSet.const z ≫ inc
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), CartesianMonoidalCategory.lift_snd]
  have hhP (j : ULift.{v} (Fin 2)) : H j ≫ p = β j := by
    rw [Category.assoc, hWp, ← Category.assoc]
    change ((t ▷ I) ≫ (((inc ≫ p) ⊗ₘ (inc ≫ p)) ▷ I)) ≫ binProjNerve j.down = _
    rw [← comp_whiskerRight]
  have hhCo (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) :
      IsCocartesianEdge p (lift (SSet.const x) (𝟙 I) ≫ H j) := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hWco j.down _
  obtain ⟨H₁, H₂, hg₀, hg₁, hg₂, hg₃, hVert⟩ := hg
  let H' (j : ULift.{v} (Fin 2)) := (![H₁, H₂] : Fin 2 → (D ⊗ I ⟶ X)) j.down
  have hgHead (j : ULift.{v} (Fin 2)) : ι₀ ≫ H' j = g := by
    obtain ⟨j⟩ := j
    fin_cases j
    · exact hg₀
    · exact hg₂
  have hgLeg (j : ULift.{v} (Fin 2)) : ι₁ ≫ H' j = d' j.down ≫ inc := by
    obtain ⟨j⟩ := j
    fin_cases j
    · exact hg₁
    · change ι₁ ≫ H₂ = SSet.const z ≫ inc
      rw [SSet.const_comp]
      exact hg₃
  have hgVert (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) :
      lift (SSet.const x) (𝟙 I) ≫ H' j ≫ p = nerveEdge (f x j) ∧
      IsCocartesianEdge p (lift (SSet.const x) (𝟙 I) ≫ H' j) := by
    have data := hVert x (source x) right (src x) tgt
    obtain ⟨j⟩ := j
    fin_cases j
    · change lift (SSet.const x) (𝟙 I) ≫ H₁ ≫ p = nerveEdge (binProj1 (source x) right) ∧ _
      rw [← (finProj_eq_binProj (source x) right).1]
      exact ⟨(Category.assoc _ _ _).symm.trans data.1, data.2.1⟩
    · change lift (SSet.const x) (𝟙 I) ≫ H₂ ≫ p = nerveEdge (binProj2 (source x) right) ∧ _
      rw [← (finProj_eq_binProj (source x) right).2]
      exact ⟨(Category.assoc _ _ _).symm.trans data.2.2.1, data.2.2.2⟩
  have hvert₀ (x : D _⦋0⦌) (j : ULift.{v} (Fin 2)) :
      lift (SSet.const x) (𝟙 I) ≫ H j ≫ p = nerveEdge (f x j) := by
    rw [hhP]
    exact hβ x j
  obtain ⟨he, he'⟩ := projectionCylinders_eq
    (fun j ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (hh₀ j)))
    (fun j ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (hgHead j)))
    (fun j ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) (hh₁ j)).trans (Category.assoc _ _ _)))
    (fun j ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) (hgLeg j)).trans (Category.assoc _ _ _)))
    (fun x ↦ projectionVertex (hh₀ ⟨0⟩) x (hvert₀ x ⟨0⟩))
    (fun x ↦ projectionVertex (hgHead ⟨0⟩) x (hgVert x ⟨0⟩).1)
    hN decomp hvert₀ (fun x j ↦ (hgVert x j).1)
  let b := (g₀ ≫ inc) ≫ p
  let proj (j : Fin 2) := β ⟨j⟩
  have block : ConcatenationUniqueness.IsBlockFamily b proj := by
    intro x
    exact ⟨Bx x, fun j ↦ N x ⟨j⟩, fun j ↦ f x ⟨j⟩,
      projectionVertex (hh₀ ⟨0⟩) x (hvert₀ x ⟨0⟩), decomp x, fun j ↦ hβ x ⟨j⟩⟩
  have data₀ : ConcatenationUniqueness.HasProjectionData p (g₀ ≫ inc) b d' proj :=
    ⟨rfl, block, fun j ↦ ⟨H ⟨j⟩, hh₀ ⟨j⟩, hh₁ ⟨j⟩, hhP ⟨j⟩, fun x ↦ hhCo x ⟨j⟩⟩⟩
  have data : ConcatenationUniqueness.HasProjectionData p g b d' proj :=
    ⟨he.symm, block, fun j ↦ ⟨H' ⟨j⟩, hgHead ⟨j⟩, hgLeg ⟨j⟩,
      (congrFun he' ⟨j⟩).symm.trans (hhP ⟨j⟩), fun x ↦ (hgVert x ⟨j⟩).2⟩⟩
  obtain ⟨k, hk₀, hk₁, _⟩ := ConcatenationUniqueness.exists_verticalEquivalence hp data₀ data
  have range : Subcomplex.range g ≤ StrictConcatenation.actSub p := by
    rintro n _ ⟨u, rfl⟩ e
    have h := (g₀.app n u).2 e
    have get (f : D ⟶ X) (z : D.obj n) :
        SSet.yonedaEquiv.symm (X.map e.op (f.app n z)) ≫ p =
          SSet.yonedaEquiv.symm (D.map e.op z) ≫ (f ≫ p) := by
      rw [← NatTrans.naturality_apply f e.op z, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    obtain ⟨M, N, u', hu, ha⟩ := h
    refine ⟨M, N, u', ?_, ha⟩
    rw [get, ← he, ← get]
    change SSet.yonedaEquiv.symm (X.map e.op ((g₀ ≫ inc).app n u)) ≫ p = _
    exact hu
  let gA := Subcomplex.lift g range
  have hgA : gA ≫ inc = g := Subcomplex.lift_ι _ _
  refine ⟨gA, hgA, HABook.OperadicComparison.activeAreHomotopic p ?_⟩
  change AreHomotopic (g₀ ≫ inc) (gA ≫ inc)
  rw [hgA]
  exact (HigherToposTheory.areHomotopic_iff_areLeftHomotopic _ _).2
    ⟨HigherToposTheory.coherentIsoCylinder D, k, hk₀, hk₁⟩


end OrderedConcatenation

/-- Lift the composite specified by an inner triangle in the base. -/
private theorem liftComposite {X O : SSet.{v}} (q : X ⟶ O) [InnerFibration q]
    {x y z : X _⦋0⦌} (a : Edge x y) (b : Edge y z)
    {e : Edge (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) z)}
    (τ : Edge.CompStruct (a.map q) (b.map q) e) :
    ∃ c : Edge x z, c.map q = e ∧ Nonempty (Edge.CompStruct a b c) := by
  let A := SSet.yonedaEquiv.symm a.edge
  let B := SSet.yonedaEquiv.symm b.edge
  let T := SSet.yonedaEquiv.symm τ.simplex
  have meet : stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ B := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      a.tgt_eq, b.src_eq]
  obtain ⟨u, hu₀, hu₁⟩ := horn₂₁.isPushout.exists_desc A B meet
  have ht₀ : stdSimplex.δ (2 : Fin 3) ≫ T = A ≫ q := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have ht₁ : stdSimplex.δ (0 : Fin 3) ≫ T = B ≫ q := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  let sq : CommSq u (horn 2 1).ι q T := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, hu₀, ← Category.assoc, horn.ι_ι, ht₀]
    · rw [← Category.assoc, hu₁, ← Category.assoc, horn.ι_ι, ht₁]⟩
  have hs := mem_innerFibrations q _ (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  obtain ⟨l⟩ := (hs.sq_hasLift sq).exists_lift
  let t := SSet.yonedaEquiv l.l
  have ht : l.l ≫ q = T := l.fac_right
  have h₂ : X.δ 2 t = a.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left, hu₀]
  have h₀ : X.δ 0 t = b.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left, hu₁]
  let c : Edge x z := Edge.mk (X.δ 1 t)
    ((X.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂).trans a.src_eq))
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).trans
      ((congrArg _ h₀).trans b.tgt_eq))
  refine ⟨c, Edge.ext ?_, ⟨Edge.CompStruct.mk t h₂ h₀ rfl⟩⟩
  change q.app (op ⦋1⦌) (X.δ 1 t) = e.edge
  rw [SSet.δ_naturality_apply]
  have hp := congrArg SSet.yonedaEquiv ht
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hp
  rw [hp]
  exact τ.d₁

/-- Inert lifts of an operad map can be straightened over the prescribed inert edge. -/
private theorem liftInertEdge {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadMap (q ≫ r) r q)
    (hCat : HigherToposTheory.SimplicialMap.IsCategoricalFibration q)
    {M N : FinitePointed.{v}} {a : M ⟶ N} (ha : FinitePointed.IsInert a)
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    (he : IsCocartesianLift r e a) :
    ∃ (z : C _⦋0⦌) (c : Edge x z),
      q.app (op ⦋0⦌) z = y ∧ q.app (op ⦋1⦌) c.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
  let : InnerFibration q := hCat.innerFibration
  let : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  obtain ⟨z, b, hb⟩ := hp.1 M N a ha x he.1.source
  have hi : IsInertEdge (q ≫ r) (SSet.yonedaEquiv.symm b.edge) :=
    isInertEdge_iff.2 ⟨M, N, a, ha, hb⟩
  have hm : IsInertEdge r (SSet.yonedaEquiv.symm (b.map q).edge) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact hq.2 _ hi
  have hb' : IsCocartesianLift r (b.map q) a :=
    ⟨hb.1, hm.2⟩
  have hbq : IsCocartesianEdge q (SSet.yonedaEquiv.symm b.edge) := by
    apply (isCocartesianEdge_comp_iff_of_image q r _ ?_).1 hb.2
    rw [SSet.yonedaEquiv_symm_comp]
    exact hb'.2
  obtain ⟨k, hk, ⟨τ⟩, _⟩ := hb'.exists_invStruct he
  have hLift := ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hCat)).2
  let K := SSet.yonedaEquiv.symm k.edge
  have hs : (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C) ≫ q =
      stdSimplex.δ (1 : Fin 2) ≫ K := by
    rw [SSet.const_comp, stdSimplex.δ_comp_yonedaEquiv_symm, k.src_eq, SSet.yonedaEquiv_symm_zero]
  obtain ⟨l, hl, hlq, hlInv⟩ :=
    hLift (SSet.const z) K hs (by
      rw [Equiv.apply_symm_apply]
      obtain ⟨J⟩ := hk
      exact ⟨J.ofEq rfl⟩)
  have hl₀ : C.δ 1 (SSet.yonedaEquiv l) = z := by
    have h := congrArg SSet.yonedaEquiv hl
    rwa [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h
  let l' := Edge.mk (SSet.yonedaEquiv l) hl₀ rfl
  have hlq' : q.app (op ⦋1⦌) l'.edge = k.edge := by
    have h := congrArg SSet.yonedaEquiv hlq
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  have htgt : q.app (op ⦋0⦌) (C.δ 0 l'.edge) = y := by
    rw [SSet.δ_naturality_apply, hlq', k.tgt_eq]
  -- Identify the target before lifting the exact triangle.
  have hTri : ∃ c : Edge x (C.δ 0 l'.edge),
      q.app (op ⦋1⦌) c.edge = e.edge ∧ IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
    generalize hz : C.δ 0 l'.edge = Z at htgt ⊢
    subst y
    let ll : Edge z Z := Edge.mk l'.edge l'.src_eq hz
    have eq : ll.map q = k := Edge.ext hlq'
    rw [← eq] at τ
    obtain ⟨c, hc, ⟨t⟩⟩ := liftComposite q b ll τ
    have hco : IsCocartesianEdge q (SSet.yonedaEquiv.symm ll.edge) := by
      change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv l))
      rw [Equiv.symm_apply_apply]
      exact (HigherToposTheory.isCocartesianEdge_iff_shared q _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q _ hlInv)
    exact ⟨c, congrArg Edge.edge hc, (isCocartesianEdge_iff_of_compStruct t hbq).1 hco⟩
  obtain ⟨c, hc, hco⟩ := hTri
  exact ⟨_, c, htgt, hc, hco⟩

/-- The inert-active factorization of HA 2.1.2.4, with all three edges typed. -/
private theorem factorEdge {O : SSet.{v}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{v}) (hr : IsInfinityOperad r)
    {x y : O _⦋0⦌} (e : Edge x y) :
    ∃ (t : O _⦋0⦌) (a : Edge x t) (b : Edge t y)
      (M N L : FinitePointed.{v}) (i : M ⟶ N) (f : N ⟶ L),
      Nonempty (Edge.CompStruct a b e) ∧ FinitePointed.IsInert i ∧
        IsCocartesianLift r a i ∧ EdgeOver r b f ∧ f.toFun ⁻¹' {none} = {none} := by
  obtain ⟨τ, h₁, h₂, N, L, f, hf, hf'⟩ :=
    (HABook.operadFactorizationSystem O r hr).exists_factorization (SSet.yonedaEquiv.symm e.edge)
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂ hf
  have h₁ : O.δ 1 s = e.edge := SSet.yonedaEquiv.symm.injective h₁
  let a : Edge x (O.δ 0 (O.δ 2 s)) := Edge.mk (O.δ 2 s)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) s).trans
      ((congrArg _ h₁).trans e.src_eq)) rfl
  let b : Edge (O.δ 0 (O.δ 2 s)) y := Edge.mk (O.δ 0 s)
    (O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) s).symm
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) s).symm.trans
      ((congrArg _ h₁).trans e.tgt_eq))
  have hb : EdgeOver r b f := (symm_edge_comp_eq_nerveEdge_iff b f).1 hf
  obtain ⟨M, N', i, hi, ha⟩ := isInertEdge_iff (e := a).1 h₂
  obtain rfl : N' = N := nerveEquiv.symm.injective (ha.1.target.symm.trans hb.source)
  exact ⟨_, a, b, M, N', L, i, f, ⟨Edge.CompStruct.mk s rfl rfl h₁⟩, hi, ha, hb, hf'⟩

private abbrev ExactCocartesianLift {C O : SSet.{v}} (q : C ⟶ O) (x : C _⦋0⦌)
    {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y) : Prop :=
  ∃ (z : C _⦋0⦌) (c : Edge x z),
    q.app (op ⦋0⦌) z = y ∧ q.app (op ⦋1⦌) c.edge = e.edge ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge)

/-- The inert-active factorization reduces the coCartesian lifting condition to active edges. -/
private theorem isCocartesianFibration_of_active_lifts {C O : SSet.{v}} [C.Quasicategory]
    [O.Quasicategory] {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (activeLift : ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
      {M N : FinitePointed.{v}} {f : M ⟶ N},
      EdgeOver r e f → f.toFun ⁻¹' {none} = {none} → ExactCocartesianLift q x e) :
    IsCocartesianFibration q := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).2
    ⟨inferInstance, ?_⟩
  intro f x' hx
  let x := SSet.yonedaEquiv x'
  have hx' : x' = SSet.const x := (show x' = SSet.yonedaEquiv.symm x from (Equiv.symm_apply_apply _ _).symm).trans
    (SSet.yonedaEquiv_symm_zero x)
  have liftEdge (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y) :
      ExactCocartesianLift q x e := by
    obtain ⟨t, a, b, M, N, L, i, g, ⟨τ⟩, hi, ha, hb, hg⟩ := factorEdge r hr e
    obtain ⟨z, a', hz, ha', hac⟩ := liftInertEdge hp hq.1 hq.2 hi x a ha
    subst t
    obtain ⟨w, b', hw, hb', hbc⟩ := activeLift z b hb hg
    subst y
    have h₁ : a'.map q = a := Edge.ext ha'
    have h₂ : b'.map q = b := Edge.ext hb'
    rw [← h₁, ← h₂] at τ
    obtain ⟨d, hd, ⟨T⟩⟩ := liftComposite q a' b' τ
    exact ⟨w, d, rfl, congrArg Edge.edge hd, (isCocartesianEdge_iff_of_compStruct T hac).1 hbc⟩
  let e : Edge (q.app (op ⦋0⦌) x) (O.δ 0 (SSet.yonedaEquiv f)) :=
    Edge.mk (SSet.yonedaEquiv f) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hx, hx', SSet.const_comp, SSet.yonedaEquiv_const]) rfl
  obtain ⟨w, d, hw, hd, hc⟩ := liftEdge x e
  refine ⟨SSet.yonedaEquiv.symm d.edge, ?_, ?_, hc⟩
  · rw [d.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, ← hx']
  · rw [SSet.yonedaEquiv_symm_comp, hd]
    exact Equiv.symm_apply_apply _ _

private noncomputable abbrev pointConeIso : simplicialRightCone (Δ[0] : SSet.{v}) ≅ Δ[1] := simplicialJoinStdIso 0 0

private theorem pointConeIso_source :
    simplicialRightConeDiagram.app (Δ[0] : SSet.{v}) ≫ pointConeIso.hom = stdSimplex.δ 1 :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl

private theorem pointConeIso_target :
    HigherToposTheory.simplicialRightConePoint.app (Δ[0] : SSet.{v}) ≫ pointConeIso.hom = stdSimplex.δ 0 :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr

private theorem range_const_le_pointwiseActive {L O : SSet.{v}}
    (r : O ⟶ FinitePointed.nerve.{v}) (x : O _⦋0⦌) :
    Subcomplex.range (SSet.const x : L ⟶ O) ≤ pointwiseActive r := by
  let a := r.app (op ⦋0⦌) x
  have h : a = ComposableArrows.mk₀ (a.obj 0) := ComposableArrows.ext₀ rfl
  rw [pointwiseActive_eq]
  exact range_le_activeSub_of_const ((SSet.const_comp x r).trans
    (congrArg (SSet.const (X := L)) h))

private theorem range_le_pointwiseActive_of_active {O : SSet.{v}}
    (r : O ⟶ FinitePointed.nerve.{v}) (e : (Δ[1] : SSet.{v}) ⟶ O)
    {M N : FinitePointed.{v}} {f : M ⟶ N}
    (he : e ≫ r = nerveEdge f) (hf : f.toFun ⁻¹' {none} = {none}) :
    Subcomplex.range e ≤ pointwiseActive r := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  apply (HABook.activeEdge_mem_iff (pointwiseActive r)
    (fun g ↦ ∃ (M N : FinitePointed.{v}) (f : M ⟶ N), g ≫ r = nerveEdge f ∧
      ∀ i, f.toFun (some i) ≠ none) (fun _ _ ↦ Iff.rfl) (fun x ↦ ?_) _).2
  · rw [Equiv.symm_apply_apply]
    exact ⟨M, N, f, he, (isActive_iff_nonbasepoint f).1 ((isActive_iff_preimage f).2 hf)⟩
  · exact range_const_le_pointwiseActive (L := (Δ[0] : SSet.{v})) r x _ ⟨stdSimplex.obj₀Equiv.symm 0, constant_at_vertex x _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The point-shaped case of the prescribed cone hypothesis gives a lift of a specified
active edge to a unary target, carrying the required property of its cone. -/
private theorem liftUnaryPoint {C O : SSet.{v}} (q : C ⟶ O)
    (r : O ⟶ FinitePointed.nerve.{v})
    (P : (simplicialRightCone (Δ[0] : SSet.{v}) ⟶ C) → Prop)
    (hLift : ∀ (p : (Δ[0] : SSet.{v}) ⟶ (pointwiseActive (q ≫ r) : SSet.{v}))
        (p₀ : simplicialRightCone (Δ[0] : SSet.{v}) ⟶ (pointwiseActive r : SSet.{v})),
        simplicialRightConeDiagram.app _ ≫ p₀ ≫ (pointwiseActive r).ι =
          p ≫ (pointwiseActive (q ≫ r)).ι ≫ q →
        r.app (op ⦋0⦌) ((p₀ ≫ (pointwiseActive r).ι).app (op ⦋0⦌)
          (simplicialRightConeVertex Δ[0])) = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        ∃ pBar, simplicialRightConeDiagram.app _ ≫ pBar = p ≫ (pointwiseActive (q ≫ r)).ι ∧
          pBar ≫ q = p₀ ≫ (pointwiseActive r).ι ∧ P pBar)
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    {M : FinitePointed.{v}} {f : M ⟶ FinitePointed.obj 1}
    (he : EdgeOver r e f) (hf : f.toFun ⁻¹' {none} = {none}) :
    ∃ (z : C _⦋0⦌) (c : Edge x z), q.app (op ⦋0⦌) z = y ∧
      q.app (op ⦋1⦌) c.edge = e.edge ∧ P (pointConeIso.hom ≫ SSet.yonedaEquiv.symm c.edge) := by
  let E := SSet.yonedaEquiv.symm e.edge
  let E' := Subcomplex.lift E
    (range_le_pointwiseActive_of_active r E ((symm_edge_comp_eq_nerveEdge_iff e f).2 he) hf)
  let p := Subcomplex.lift (SSet.const x : Δ[0] ⟶ C) (range_const_le_pointwiseActive (q ≫ r) x)
  let p₀ := pointConeIso.hom ≫ E'
  have h₀ : p₀ ≫ (pointwiseActive r).ι = pointConeIso.hom ≫ E :=
    (Category.assoc _ _ _).trans (congrArg (pointConeIso.hom ≫ ·) (Subcomplex.lift_ι _ _))
  have hp : p ≫ (pointwiseActive (q ≫ r)).ι = SSet.const x := Subcomplex.lift_ι _ _
  obtain ⟨c, hc, hcq, hP⟩ := hLift p p₀ (by
    rw [h₀, ← Category.assoc, pointConeIso_source, ← Category.assoc p, hp, SSet.const_comp,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) (by
    have h : HigherToposTheory.simplicialRightConePoint.app (Δ[0] : SSet.{v}) ≫
        (p₀ ≫ (pointwiseActive r).ι) = SSet.const y := by
      rw [h₀, ← Category.assoc, pointConeIso_target, e.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
    have hh := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hh
    change r.app _ ((p₀ ≫ (pointwiseActive r).ι).app _
      (SSet.yonedaEquiv (HigherToposTheory.simplicialRightConePoint.app (Δ[0] : SSet.{v})))) = _
    rw [hh]
    exact he.target)
  change simplicialRightConeDiagram.app (Δ[0] : SSet.{v}) ≫ c = p ≫ _ at hc
  let a : C _⦋1⦌ := SSet.yonedaEquiv (pointConeIso.inv ≫ c)
  have hs : C.δ 1 a = x := by
    have h := congrArg SSet.yonedaEquiv (hc.trans hp)
    rw [← SSet.yonedaEquiv_const x]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← pointConeIso_source, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact h
  let c' := Edge.mk a hs rfl
  have hq : q.app (op ⦋1⦌) c'.edge = e.edge := by
    change q.app _ (SSet.yonedaEquiv (pointConeIso.inv ≫ c)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hcq, h₀,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  refine ⟨_, c', ?_, hq, ?_⟩
  · exact (c'.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) hq).trans e.tgt_eq)
  · change P (pointConeIso.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pointConeIso.inv ≫ c)))
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
    exact hP

noncomputable section

open StrictConcatenation (finConcatObj finConcatMap orderedBlockProjection orderedBlockDecomposition)

private def pointedIso {M N : FinitePointed.{v}}
    (e : Fin M.arity ≃ Fin N.arity) : M ≅ N where
  hom := ⟨Option.map (fun i ↦ ⟨e i.down⟩), rfl⟩
  inv := ⟨Option.map (fun i ↦ ⟨e.symm i.down⟩), rfl⟩
  hom_inv_id := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i => exact congrArg (fun j ↦ some (ULift.up j)) (e.symm_apply_apply i.down)
  inv_hom_id := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i => exact congrArg (fun j ↦ some (ULift.up j)) (e.apply_symm_apply i.down)

private abbrev unaryBlocks (n : ℕ) : Fin n → FinitePointed.{v} := fun _ ↦ FinitePointed.obj 1

private def unaryBlocksEquiv (N : FinitePointed.{v}) :
    Fin (finConcatObj (unaryBlocks.{v} N.arity)).arity ≃ Fin N.arity :=
  finSigmaFinEquiv.symm.trans
    { toFun := Sigma.fst
      invFun := fun i ↦ ⟨i, 0⟩
      left_inv := fun ⟨i, k⟩ ↦ by rw [Fin.eq_zero k]
      right_inv := fun _ ↦ rfl }

private theorem active_blocks {M N : FinitePointed.{v}}
    (f : M ⟶ N) (hf : f.toFun ⁻¹' {none} = {none}) :
    ∃ (A : Fin N.arity → FinitePointed.{v}) (i : finConcatObj A ≅ M),
      (finConcatMap (N := unaryBlocks N.arity) (fun j ↦ FinitePointed.allToOne (A j))) ≫
        (pointedIso (unaryBlocksEquiv N)).hom = i.hom ≫ f := by
  classical
  obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists M N f).1 hf
  let a' : Fin M.arity → Fin N.arity := fun x ↦ (a ⟨x⟩).down
  let fibers (j : Fin N.arity) := { x : Fin M.arity // a' x = j }
  let A (j : Fin N.arity) : FinitePointed.{v} := FinitePointed.obj (Fintype.card (fibers j))
  let e (j : Fin N.arity) : Fin (A j).arity ≃ fibers j := (Fintype.equivFin (fibers j)).symm
  let E : Fin (finConcatObj A).arity ≃ Fin M.arity :=
    finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a'))
  refine ⟨A, pointedIso E, Pointed.Hom.ext (funext fun x ↦ ?_)⟩
  rcases x with _ | ⟨x⟩
  · exact f.map_point.symm
  · let s : Σ j, Fin (A j).arity := finSigmaFinEquiv.symm x.down
    change some (ULift.up ((unaryBlocksEquiv N) (finSigmaFinEquiv ⟨s.1, 0⟩))) =
      f.toFun (some ⟨(e s.1 s.2).1⟩)
    rw [ha]
    apply congrArg some
    apply ULift.down_injective
    change (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨s.1, 0⟩)).1 =
      a' (e s.1 s.2).1
    rw [Equiv.symm_apply_apply, (e s.1 s.2).2]

private theorem unaryConcat_eq (N : FinitePointed.{v}) : finConcatObj (unaryBlocks N.arity) = N := by
  cases N with
  | obj n => exact (HABook.unaryBlocksEq n).symm

private theorem unaryBlocksIso_hom (N : FinitePointed.{v}) :
    (pointedIso (unaryBlocksEquiv N)).hom = eqToHom (unaryConcat_eq N) := by
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · exact (eqToHom (unaryConcat_eq N)).map_point.symm
  · let a := (finSigmaFinEquiv.symm x.down : Σ _ : Fin N.arity, Fin 1)
    refine (FinitePointed.transport_index (unaryConcat_eq N) _ _ ?_).symm
    change x.down.val = a.1.val
    have hx : finSigmaFinEquiv a = x.down := Equiv.apply_symm_apply _ _
    rw [← hx, finSigmaFinEquiv_apply]
    obtain ⟨i, j⟩ := a
    rw [Fin.eq_zero j]
    simp

private theorem unaryBlock_ρ (N : FinitePointed.{v}) (i : Fin N.arity) :
    orderedBlockProjection (unaryBlocks N.arity) i =
      eqToHom (unaryConcat_eq N) ≫ FinitePointed.ρ N ⟨i⟩ := by
  cases N with
  | obj n =>
    change orderedBlockProjection (unaryBlocks n) i =
      eqToHom (unaryConcat_eq (FinitePointed.obj n)) ≫ FinitePointed.ρ (FinitePointed.obj n) ⟨i⟩
    let A := FinitePointed.obj.{v} n
    let p := orderedBlockProjection (unaryBlocks n) i
    let b : A ⟶ finConcatObj (unaryBlocks n) := eqToHom (HABook.unaryBlocksEq n)
    have he : b ≫ eqToHom (unaryConcat_eq A) = 𝟙 A := by rw [eqToHom_trans]; rfl
    have hb : (b ≫ p).toFun (some ⟨i⟩) = some ⟨0⟩ := HABook.unaryBlockValue i
    have hIn : FinitePointed.IsInert (b ≫ p) := by
      have hb' : FinitePointed.IsInert b := inert_iso (eqToIso (HABook.unaryBlocksEq n))
      exact FinitePointed.inert.comp_mem _ _ hb' ((orderedBlockDecomposition (unaryBlocks n)).1 ⟨i⟩)
    apply (cancel_epi b).1
    rw [← Category.assoc, he, Category.id_comp]
    apply Pointed.Hom.ext
    funext x
    apply Option.ext
    intro j
    have hj : j = (⟨0⟩ : ULift.{v} (Fin 1)) :=
      ULift.down_injective (Fin.eq_zero j.down)
    subst j
    have hρ : (FinitePointed.ρ A ⟨i⟩).toFun x = some ⟨0⟩ ↔ x = some ⟨i⟩ :=
      FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 A) _ _ _
    rw [hρ]
    exact ⟨fun h ↦ (hIn ⟨0⟩).unique h hb, fun h ↦ h.symm ▸ hb⟩

/-- Split a prescribed edge by one inert projection of its source and one inert projection
of its target. The source projection supplies the outer horn filler. -/
private theorem projectEdge {O : SSet.{v}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{v}}
    {x y x' y' : O _⦋0⦌} (e : Edge x y) (a : Edge x x') (b : Edge y y')
    {M N M' N' : FinitePointed.{v}} {f : M ⟶ N} {s : M ⟶ M'}
    {t : N ⟶ N'} (f' : M' ⟶ N')
    (he : EdgeOver r e f) (ha : IsCocartesianLift r a s) (hb : EdgeOver r b t)
    (h : f ≫ t = s ≫ f') :
    ∃ e' : Edge x' y', EdgeOver r e' f' ∧
      ∃ H : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ O, IsSquareWithSides H e a b e' := by
  let : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  obtain ⟨d, ⟨T⟩⟩ := exists_compStruct e b
  have hd : EdgeOver r d (s ≫ f') := h ▸ he.comp T hb
  obtain ⟨S⟩ := nerve.nonempty_compStruct_iff s f' (s ≫ f') |>.2 rfl
  obtain ⟨e', he', ⟨U⟩⟩ := exists_edge_of_compStruct ha.2 d S ha.1 hd
  refine ⟨e', he', exists_square_of_comp_eq e a b e' ?_⟩
  exact (HomotopyCategory.homMk_comp_homMk T).trans (HomotopyCategory.homMk_comp_homMk U).symm

/-- An inert lift in the total operad is also coCartesian for the operad map. -/
private theorem cocartesian_and_map_of_inertLift {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}} (hq : IsOperadFibration (q ≫ r) r q)
    {M N : FinitePointed.{v}} {s : M ⟶ N} (hs : FinitePointed.IsInert s)
    {x y : C _⦋0⦌} (e : Edge x y) (he : IsCocartesianLift (q ≫ r) e s) :
    IsCocartesianLift r (e.map q) s ∧ IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  have he' := hq.1.isCocartesianLift hs he
  refine ⟨he', (isCocartesianEdge_comp_iff_of_image q r _ ?_).1 he.2⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact he'.2

private theorem discreteArrows_hom_ext {J : Type v} {D X : SSet.{v}}
    {a b : nerve (Discrete J) ⊗ D ⟶ X}
    (h : ∀ j, (discreteVertex j ▷ D) ≫ a = (discreteVertex j ▷ D) ≫ b) : a = b := by
  apply transpose_bijective.injective
  apply Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex J).some
  intro j
  rw [comp_transpose, comp_transpose]
  exact congrArg transpose (h j)

/-- Assemble a finite family of arrows as a diagram on a discrete index. -/
private theorem exists_discreteArrows {J : Type v} {D X : SSet.{v}} (a : J → (D ⟶ X)) :
    ∃ g : nerve (Discrete J) ⊗ D ⟶ X,
      ∀ j, (discreteVertex j ▷ D) ≫ g = snd _ _ ≫ a j := by
  let χ := (nonempty_isColimit_discreteVertex J).some
  let G : nerve (Discrete J) ⟶ (ihom D).obj X := χ.desc (Cofan.mk _ (fun i : J ↦
    SSet.const (functionSpaceVertexEquiv D X (a i))))
  obtain ⟨g, hg⟩ : ∃ g : nerve (Discrete J) ⊗ D ⟶ X, transpose g = G :=
    transpose_bijective.surjective G
  refine ⟨g, fun i ↦ ?_⟩
  apply transpose_bijective.injective
  rw [← comp_transpose, hg]
  have h : discreteVertex i ≫ G = SSet.const (functionSpaceVertexEquiv D X (a i)) :=
    χ.fac _ (Discrete.mk i)
  rw [h, transpose, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
    ← uncurry_const_functionSpaceVertexEquiv, curry_uncurry]

/-- A cone of arrows is assembled over the exact base cone by giving its source cone
and lifting the target decomposition. -/
private theorem liftArrowsWithDecomposition {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (N : FinitePointed.{v})
    {cO : simplicialLeftCone (nerve (Discrete (ULift.{v} (Fin N.arity)))) ⊗ Δ[1] ⟶ O}
    {c₀ : simplicialLeftCone (nerve (Discrete (ULift.{v} (Fin N.arity)))) ⟶ C}
    {d : nerve (Discrete (ULift.{v} (Fin N.arity))) ⊗ Δ[1] ⟶ C}
    (h₀ : IsRelativeLimitDiagram q c₀) (hc₀ : c₀ ≫ q = ι₀ ≫ cO)
    (hd₀ : ι₀ ≫ d = simplicialLeftConeDiagram.app _ ≫ c₀)
    (hd : d ≫ q = simplicialLeftConeDiagram.app _ ▷ Δ[1] ≫ cO)
    (hb₁ : (ι₁ ≫ cO) ≫ r = inertCone N)
    (hInert : ∀ j, IsInertEdge r (discreteConeLeg j ≫ ι₁ ≫ cO)) :
    ∃ c : simplicialLeftCone (nerve (Discrete (ULift.{v} (Fin N.arity)))) ⊗ Δ[1] ⟶ C,
      simplicialLeftConeDiagram.app _ ▷ Δ[1] ≫ c = d ∧ c ≫ q = cO ∧ ι₀ ≫ c = c₀ ∧
        ∀ j, IsInertEdge (q ≫ r) (discreteConeLeg j ≫ ι₁ ≫ c) := by
  have hT : (ι₁ ≫ d) ≫ q = simplicialLeftConeDiagram.app _ ≫ ι₁ ≫ cO := by
    rw [Category.assoc, hd, ι₁_comp_assoc]
  obtain ⟨c₁, hd₁, hc₁, h₁, hl⟩ := hq.exists_inertLimitLift hp hr N (ι₁ ≫ d)
    (ι₁ ≫ cO) hb₁ hInert hT
  obtain ⟨c, hcd, hc, hcs, hct, _⟩ :=
    exists_isArrowLimitDiagram hq.2 h₀ h₁ d cO hd hd₀ hd₁.symm hc₀ hc₁
  exact ⟨c, hcd, hc, hcs, fun j ↦ by rw [hct]; exact hl j⟩

private abbrev interval := (Δ[1] : SSet.{v})

private abbrev atVertex (i : Fin 2) : interval.{v} _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the lifted summands over the original edge, retaining the prescribed
source and its inert projections. -/
private theorem liftProjectedArrows {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {M N : FinitePointed.{v}} {A : ULift.{v} (Fin N.arity) → FinitePointed.{v}}
    {s : ∀ j, M ⟶ A j} (hs : SmashPattern.Decomposition s)
    (x : C _⦋0⦌) (y : O _⦋0⦌) (e : Edge (q.app (op ⦋0⦌) x) y)
    (hx : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (x' z : ULift.{v} (Fin N.arity) → C _⦋0⦌) (y' : ULift.{v} (Fin N.arity) → O _⦋0⦌)
    (a : ∀ j, Edge x (x' j)) (b : ∀ j, Edge y (y' j))
    (d : ∀ j, Edge (x' j) (z j))
    (u : ∀ j, Edge (q.app (op ⦋0⦌) (x' j)) (y' j))
    (ha : ∀ j, IsCocartesianLift (q ≫ r) (a j) (s j))
    (hb : ∀ j, IsCocartesianLift r (b j) (FinitePointed.ρ N j))
    (hd : ∀ j, q.app (op ⦋1⦌) (d j).edge = (u j).edge)
    (S : ULift.{v} (Fin N.arity) → (interval.{v} ⊗ interval.{v} ⟶ O))
    (hS : ∀ j, HigherToposTheory.IsSquareWithSides (S j) e ((a j).map q) (b j) (u j)) :
    ∃ g : interval.{v} ⟶ C,
      stdSimplex.δ 1 ≫ g = SSet.const x ∧ g ≫ q = SSet.yonedaEquiv.symm e.edge ∧
      ∀ j, ∃ H : interval.{v} ⊗ interval.{v} ⟶ C,
        ι₀ ≫ H = g ∧ ι₁ ≫ H = SSet.yonedaEquiv.symm (d j).edge ∧
        (lift (SSet.const (atVertex 0)) (𝟙 _) ≫ H) ≫ (q ≫ r) = nerveEdge (s j) ∧
        (lift (SSet.const (atVertex 1)) (𝟙 _) ≫ H) ≫ (q ≫ r) = nerveEdge (FinitePointed.ρ N j) ∧
        ∀ i : Fin 2, IsCocartesianEdge (q ≫ r) (lift (SSet.const (atVertex i)) (𝟙 _) ≫ H) := by
  let J := ULift.{v} (Fin N.arity)
  let D := nerve (Discrete J)
  let L := simplicialLeftCone D
  let k := simplicialLeftConeDiagram.app D
  let pt := simplicialLeftConePoint.app D
  let t : interval.{v} ⟶ Δ[0] ⊗ interval.{v} := lift (stdSimplex.isTerminalObj₀.from interval.{v}) (𝟙 interval.{v})
  have ht : t ≫ snd Δ[0] interval.{v} = 𝟙 interval.{v} := CartesianMonoidalCategory.lift_snd _ _
  have face0 : (stdSimplex.δ (1 : Fin 2) ▷ interval.{v}) ≫
      (β_ interval.{v} interval.{v}).hom = snd _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have face1 : (stdSimplex.δ (0 : Fin 2) ▷ interval.{v}) ≫
      (β_ interval.{v} interval.{v}).hom = snd _ _ ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₁_snd,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
  obtain ⟨cO, hOtip, hOleg⟩ := StrictConcatenation.exists_coneOfCylinders
    (SSet.yonedaEquiv.symm e.edge) S fun j ↦ (hS j).left.symm
  obtain ⟨c₀, ⟨c₀tip, c₀leg⟩, -⟩ := existsUnique_discreteCone x
    (fun j : J ↦ SSet.yonedaEquiv.symm (a j).edge) fun j ↦
      ((a j).δ_one_yonedaEquiv_symm).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨dC, hdC⟩ := exists_discreteArrows (fun j : J ↦ SSet.yonedaEquiv.symm (d j).edge)
  have tipFace (i : Fin 2) :
      pt ≫ atEnd i ≫ cO = (SSet.const (atVertex i) : Δ[0] ⟶ interval.{v}) ≫ SSet.yonedaEquiv.symm e.edge := by
    have h : pt ≫ atEnd i = lift (𝟙 (Δ[0] : SSet.{v})) (SSet.const (atVertex i)) ≫
        (pt ▷ interval.{v}) := by
      rw [atEnd, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
        CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
    rw [← Category.assoc, h, Category.assoc, hOtip]
    change lift (𝟙 (Δ[0] : SSet.{v})) (SSet.const (atVertex i)) ≫ snd Δ[0] interval.{v} ≫
        SSet.yonedaEquiv.symm e.edge = _
    rw [CartesianMonoidalCategory.lift_snd_assoc]
  have srcLeg (c : L ⊗ interval.{v} ⟶ O) (j : J) :
      discreteConeLeg j ≫ ι₀ ≫ c =
        HigherToposTheory.StronglySaturatedClasses.squareLeftEdge
          ((β_ interval.{v} interval.{v}).hom ≫ (discreteConeLeg j ▷ interval.{v}) ≫ c) := by
    unfold HigherToposTheory.StronglySaturatedClasses.squareLeftEdge
    rw [← Category.assoc (lift (SSet.const (atVertex 0)) (𝟙 interval.{v})),
      CartesianMonoidalCategory.lift_braiding_hom]
    change _ = ι₀ ≫ (discreteConeLeg j ▷ interval.{v}) ≫ c
    rw [ι₀_comp_assoc]
  have tgtLeg (c : L ⊗ interval.{v} ⟶ O) (j : J) :
      discreteConeLeg j ≫ ι₁ ≫ c =
        HigherToposTheory.StronglySaturatedClasses.squareRightEdge
          ((β_ interval.{v} interval.{v}).hom ≫ (discreteConeLeg j ▷ interval.{v}) ≫ c) := by
    unfold HigherToposTheory.StronglySaturatedClasses.squareRightEdge
    rw [← Category.assoc (lift (SSet.const (atVertex 1)) (𝟙 interval.{v})),
      CartesianMonoidalCategory.lift_braiding_hom]
    change _ = ι₁ ≫ (discreteConeLeg j ▷ interval.{v}) ≫ c
    rw [ι₁_comp_assoc]
  have src : c₀ ≫ q = ι₀ ≫ cO := by
    apply cone_hom_ext
    · change pt ≫ c₀ ≫ q = pt ≫ atEnd 0 ≫ cO
      rw [← Category.assoc, c₀tip, SSet.const_comp, tipFace,
        ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · intro j
      rw [← Category.assoc, c₀leg, SSet.yonedaEquiv_symm_comp, srcLeg, hOleg]
      exact (hS j).top
  have tgt : (ι₁ ≫ cO) ≫ r = inertCone N := by
    apply cone_hom_ext
    · change pt ≫ (atEnd 1 ≫ cO) ≫ r = pt ≫ inertCone N
      rw [point_inertCone, ← Category.assoc pt, tipFace, ← stdSimplex.δ_zero_eq_const,
        e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp, hy]
    · intro j
      rw [← Category.assoc, tgtLeg, hOleg, leg_inertCone]
      change (lift (SSet.const (atVertex 1)) (𝟙 interval.{v}) ≫ S j) ≫ r = _
      rw [← (hS j).bottom]
      exact (symm_edge_comp_eq_nerveEdge_iff (b j) _).2 (hb j).1
  have tgtInert (j : J) : IsInertEdge r (discreteConeLeg j ≫ ι₁ ≫ cO) := by
    rw [tgtLeg, hOleg]
    change IsInertEdge r (lift (SSet.const (atVertex 1)) (𝟙 interval.{v}) ≫ S j)
    rw [← (hS j).bottom]
    exact isInertEdge_iff.2 ⟨N, FinitePointed.obj 1, FinitePointed.ρ N j,
      FinitePointed.isInert_ρ N j, hb j⟩
  have h₀ : IsRelativeLimitDiagram q c₀ :=
    hq.isRelativeLimitDiagram_of_isInertEdge hp.1 hp.2.1 hr.1 hr.2.1
      hs.2.choose hs.2.choose_spec hx c₀tip
      (fun j ↦ by rw [c₀leg]; exact isInertEdge_iff.2 ⟨M, A j, s j, hs.1 j, ha j⟩)
      (fun j ↦ by
        rw [c₀leg]
        exact (symm_edge_comp_eq_nerveEdge_iff (a j) _).2 (ha j).1)
  have hBase : dC ≫ q = (k ▷ interval.{v}) ≫ cO := by
    apply discreteArrows_hom_ext
    intro j
    rw [← Category.assoc, hdC, Category.assoc, SSet.yonedaEquiv_symm_comp, hd,
      ← comp_whiskerRight_assoc, ← δ_zero_discreteConeLeg, comp_whiskerRight_assoc]
    have hh : (discreteConeLeg j ▷ interval.{v}) ≫ cO = (β_ interval.{v} interval.{v}).hom ≫ S j := by
      rw [← hOleg, SymmetricCategory.symmetry_assoc]
    rw [hh, ← Category.assoc, face1, Category.assoc]
    exact congrArg (snd Δ[0] interval.{v} ≫ ·) (hS j).right
  have hEnd : ι₀ ≫ dC = k ≫ c₀ := by
    apply nerve_hom_ext
    intro j
    rw [← ι₀_comp_assoc, hdC]
    have hP : (ι₀ : (Δ[0] : SSet.{v}) ⟶ Δ[0] ⊗ interval.{v}) ≫ snd Δ[0] interval.{v} = stdSimplex.δ 1 := by
      rw [ι₀_snd, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc ι₀, hP, (d j).δ_one_yonedaEquiv_symm]
    calc
      _ = stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (a j).edge :=
        ((a j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).symm
          |> (SSet.yonedaEquiv_symm_zero _).trans
      _ = stdSimplex.δ 0 ≫ discreteConeLeg j ≫ c₀ := by rw [c₀leg]
      _ = _ := by
        rw [← Category.assoc, δ_zero_discreteConeLeg, Category.assoc]
  obtain ⟨c, hcD, hco, hc0, hc1⟩ :=
    liftArrowsWithDecomposition hr hp hq N h₀ src hEnd hBase tgt tgtInert
  let g := t ≫ (pt ▷ interval.{v}) ≫ c
  have hg : g ≫ q = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, Category.assoc, hco, hOtip]
    change t ≫ snd (Δ[0] : SSet.{v}) interval.{v} ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [← Category.assoc, ht, Category.id_comp]
  refine ⟨g, ?_, hg, fun j ↦ ?_⟩
  · have h : (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ interval.{v}) ≫ t = ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [t, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h, ι₀_comp_assoc, hc0, c₀tip]
  · let H := (β_ interval.{v} interval.{v}).hom ≫ (discreteConeLeg j ▷ interval.{v}) ≫ c
    have end₀ : (ι₀ : interval.{v} ⟶ interval.{v} ⊗ interval.{v}) ≫ (β_ interval.{v} interval.{v}).hom = t ≫ (stdSimplex.δ (1 : Fin 2) ▷ interval.{v}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [t, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have end₁ : (ι₁ : interval.{v} ⟶ interval.{v} ⊗ interval.{v}) ≫ (β_ interval.{v} interval.{v}).hom = t ≫ (stdSimplex.δ (0 : Fin 2) ▷ interval.{v}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [t, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hv₀ : lift (SSet.const (atVertex 0)) (𝟙 interval.{v}) ≫ H = discreteConeLeg j ≫ c₀ := by
      dsimp only [H]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
        ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
      change (lift (discreteConeLeg j) (SSet.const (atVertex 0))) ≫ c = _
      have hleg : discreteConeLeg j ≫ (ι₀ : L ⟶ L ⊗ interval.{v}) =
          lift (discreteConeLeg j) (SSet.const (atVertex 0)) := by
        change discreteConeLeg j ≫ atEnd 0 = _
        rw [atEnd, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [← hleg, Category.assoc, hc0]
    have hv₁ : lift (SSet.const (atVertex 1)) (𝟙 interval.{v}) ≫ H = discreteConeLeg j ≫ ι₁ ≫ c := by
      dsimp only [H]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
        ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
      change (lift (discreteConeLeg j) (SSet.const (atVertex 1))) ≫ c = _
      have hleg : discreteConeLeg j ≫ (ι₁ : L ⟶ L ⊗ interval.{v}) =
          lift (discreteConeLeg j) (SSet.const (atVertex 1)) := by
        change discreteConeLeg j ≫ atEnd 1 = _
        rw [atEnd, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [← hleg, Category.assoc]
    refine ⟨H, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [H]
      rw [← Category.assoc ι₀, end₀, Category.assoc, ← comp_whiskerRight_assoc,
        δ_one_discreteConeLeg]
    · dsimp only [H]
      rw [← Category.assoc ι₁, end₁, Category.assoc, ← comp_whiskerRight_assoc,
        δ_zero_discreteConeLeg, comp_whiskerRight_assoc, hcD, hdC, ← Category.assoc,
        ht, Category.id_comp]
    · rw [hv₀, c₀leg]
      exact (symm_edge_comp_eq_nerveEdge_iff (a j) _).2 (ha j).1
    · rw [hv₁]
      calc
        _ = (discreteConeLeg j ≫ ι₁ ≫ cO) ≫ r := by
          simp only [Category.assoc, reassoc_of% hco]
        _ = _ := by
          rw [tgtLeg, hOleg]
          change (lift (SSet.const (atVertex 1)) (𝟙 interval.{v}) ≫ S j) ≫ r = _
          rw [← (hS j).bottom]
          exact (symm_edge_comp_eq_nerveEdge_iff (b j) _).2 (hb j).1
    · fin_cases i
      · change IsCocartesianEdge _ (lift (SSet.const (atVertex 0)) (𝟙 interval.{v}) ≫ H)
        rw [hv₀, c₀leg]
        exact (ha j).2
      · change IsCocartesianEdge _ (lift (SSet.const (atVertex 1)) (𝟙 interval.{v}) ≫ H)
        rw [hv₁]
        exact (hc1 j).2


open HigherToposTheory (IsRelativeColimitDiagram IsWeaklyContractible simplicialRightConeFunctor)
open ConcatenationUniqueness (HasProjectionData exists_verticalEquivalence)
open StrictConcatenation
open ActiveFiberComparison (restrictedComparison trivialKanFibrations_targets_iff)

private theorem nerveEdge_eqToHom_comp {M N P : FinitePointed.{v}} (h : M = N) (f : N ⟶ P) :
    nerveEdge (eqToHom h ≫ f) = nerveEdge f := by
  subst N
  rw [eqToHom_refl, Category.id_comp]

/-- Projection cylinders with the same prescribed blocks determine equivalent arrows. -/
private theorem cocartesian_of_sameProjections {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {r : O ⟶ FinitePointed.nerve.{v}}
    (hp : IsInfinityOperad (q ≫ r))
    {e e' : (Δ[1] : SSet.{v}) ⟶ C} (h : IsCocartesianEdge q e)
    {J : Type} (d : J → ((Δ[1] : SSet.{v}) ⟶ (actSub (q ≫ r) : SSet.{v})))
    {M : (Δ[1] : SSet.{v}) _⦋0⦌ → FinitePointed.{v}}
    {N : (Δ[1] : SSet.{v}) _⦋0⦌ → ULift.{v} J → FinitePointed.{v}}
    {f : ∀ x j, M x ⟶ N x j}
    (hM : ∀ x, (e ≫ q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (M x))
    (hM' : ∀ x, (e' ≫ q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (M x))
    (hN : ∀ x j, (d j.down ≫ (actSub (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (N x j))
    (hf : ∀ x, Decomposition (f x))
    (H H' : J → ((Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C))
    (h0 : ∀ j, ι₀ ≫ H j = e) (h0' : ∀ j, ι₀ ≫ H' j = e')
    (h1 : ∀ j, ι₁ ≫ H j = d j ≫ (actSub (q ≫ r)).ι)
    (h1' : ∀ j, ι₁ ≫ H' j = d j ≫ (actSub (q ≫ r)).ι)
    (hV : ∀ x j, (lift (SSet.const x) (𝟙 Δ[1]) ≫ H j) ≫ q ≫ r = nerveEdge (f x ⟨j⟩))
    (hV' : ∀ x j, (lift (SSet.const x) (𝟙 Δ[1]) ≫ H' j) ≫ q ≫ r = nerveEdge (f x ⟨j⟩))
    (hC : ∀ x j, IsCocartesianEdge (q ≫ r) (lift (SSet.const x) (𝟙 Δ[1]) ≫ H j))
    (hC' : ∀ x j, IsCocartesianEdge (q ≫ r) (lift (SSet.const x) (𝟙 Δ[1]) ≫ H' j)) :
    IsCocartesianEdge q e' := by
  let p := q ≫ r
  let b := e ≫ p
  let β (j : J) := H j ≫ p
  let β' (j : J) := H' j ≫ p
  have ha (j : ULift.{v} J) : atEnd 0 ≫ β j.down = b := by
    rw [show atEnd 0 = ι₀ from rfl, ← Category.assoc, h0]
  have ha' (j : ULift.{v} J) : atEnd 0 ≫ β' j.down = e' ≫ p := by
    rw [show atEnd 0 = ι₀ from rfl, ← Category.assoc, h0']
  have hb (j : ULift.{v} J) : atEnd 1 ≫ β j.down = d j.down ≫ (actSub p).ι ≫ p := by
    rw [show atEnd 1 = ι₁ from rfl, ← Category.assoc, h1, Category.assoc]
  have hb' (j : ULift.{v} J) : atEnd 1 ≫ β' j.down = d j.down ≫ (actSub p).ι ≫ p := by
    rw [show atEnd 1 = ι₁ from rfl, ← Category.assoc, h1', Category.assoc]
  obtain ⟨he, hproj⟩ := projectionCylinders_eq ha ha' hb hb' hM hM' hN hf
    (fun x j ↦ (Category.assoc _ _ _).symm.trans (hV x j.down))
    (fun x j ↦ (Category.assoc _ _ _).symm.trans (hV' x j.down))
  have hEq (j : J) : β j = β' j := congrFun hproj ⟨j⟩
  have hB : ConcatenationUniqueness.IsBlockFamily b β :=
    fun x ↦ ⟨M x, fun j ↦ N x ⟨j⟩, fun j ↦ f x ⟨j⟩, hM x, hf x,
      fun j ↦ (Category.assoc _ _ _).symm.trans (hV x j)⟩
  have hD : HasProjectionData p e b d β := ⟨rfl, hB, fun j ↦ ⟨H j, h0 j, h1 j, rfl, fun x ↦ hC x j⟩⟩
  have hD' : HasProjectionData p e' b d β :=
    ⟨he.symm, hB, fun j ↦ ⟨H' j, h0' j, h1' j, (hEq j).symm, fun x ↦ hC' x j⟩⟩
  obtain ⟨k, hk₀, hk₁, _⟩ := exists_verticalEquivalence hp hD hD'
  have hh : AreHomotopic e e' := (HigherToposTheory.areHomotopic_iff_areLeftHomotopic _ _).2
    ⟨HigherToposTheory.coherentIsoCylinder _, k, hk₀, hk₁⟩
  have hhh := (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    (hh.comp_left (HigherToposTheory.simplicialJoinStdIso 0 0).hom)
  exact (HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge q e').1
    ((HigherToposTheory.isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq q hhh).1
      ((HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge q e).2 h))

private def unaryToActive {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    strictFiber p unaryArity ⟶ (actSub p : SSet.{v}) :=
  Subcomplex.lift (pullback.fst _ _)
    (range_le_activeSub_of_const (pullback.condition.trans (SSet.comp_const _ _)))

private theorem unaryToActive_ι {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) :
    unaryToActive p ≫ (actSub p).ι = pullback.fst _ _ := Subcomplex.lift_ι _ _

private abbrev OrderedWeak {C O K : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v})
    (q : C ⟶ O) (d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})) : Prop :=
  trivialKanFibrations (restrictedComparison (simplicialRightConeDiagram.app K) d
    (strictActiveMap q r) (unaryToActive (q ≫ r)))

private abbrev OrderedColimit {C O K : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v})
    (q : C ⟶ O) (d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})) : Prop :=
  ∃ F, StrictConcatenation.IsConcat 2 (q ≫ r) F ∧
    ∀ c, OrderedWeak r q
      (d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const c) ≫ F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The finite concatenation assertion of HA 3.1.1.10 in the native ordered
presentation. The comparison of its two base functors is as in I010. -/
private theorem relativeColimit_of_orderedConcat {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{v}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {n : ℕ} (K : Fin n → SSet.{v})
    (d : ∀ j, simplicialRightCone (K j) ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hd : ∀ j, OrderedColimit r q (d j))
    (ht : ∀ j, (d j ≫ (actSub (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌)
      (simplicialRightConeVertex (K j)) = unaryArity)
    (hK : ∀ j, IsWeaklyContractible (K j))
    (F : (∏ᶜ fun _ : Fin n ↦ (actSub (q ≫ r) : SSet.{v})) ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hF : StrictConcatenation.IsConcat n (q ≫ r) F) :
    IsRelativeColimitDiagram q
      (Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π K j) ≫ d j) ≫ F ≫ (actSub (q ≫ r)).ι) := by
  have H := HABook.operadicColimitContractibleRelative O C r q hr hp hq n K d
  refine (H (fun j ↦ ?_) ht hK).2 F ?_
  · obtain ⟨G, hG, hweak⟩ := hd j
    refine ⟨G, ?_, fun x ↦ ?_⟩
    swap
    · let m : strictFiber (q ≫ r) unaryArity ⟶ strictFiber r unaryArity :=
        pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      have hm : m ≫ unaryToActive r = unaryToActive (q ≫ r) ≫ strictActiveMap q r := by
        apply (cancel_mono (actSub r).ι).1
        rw [Category.assoc, unaryToActive_ι, Category.assoc, strictActiveMap_ι q r,
          ← Category.assoc, unaryToActive_ι]
        exact pullback.lift_fst _ _ _
      exact (trivialKanFibrations_targets_iff m hm _ _).2 (hweak x)
    have hF := hG
    refine ⟨?_, fun i ↦ ?_⟩
    · convert hF.1 using 3 <;> try rfl
      apply SSet.hom_ext
      intro m
      apply ConcreteCategory.hom_ext
      intro x
      let A := CategoryTheory.Functor.pi'
        (fun j : Fin 2 ↦ (Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{v}) j).app m x)
      refine congrArg (A ⋙ ·) ?_
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Pointed.Hom.ext
      funext y
      rcases y with _ | y
      · rfl
      · dsimp only [StrictConcatenation.finConcatFunctor, StrictConcatenation.finConcatMap]
        split <;> rename_i h <;> rw [h]
    · obtain ⟨J, h₀, h₁, hJ, hc⟩ := hF.2 i
      refine ⟨J, h₀, h₁, ?_, hc⟩
      convert hJ using 3 <;> try rfl
      apply SSet.hom_ext
      intro m
      apply ConcreteCategory.hom_ext
      intro x
      let A := CategoryTheory.Functor.pi'
        (fun j : Fin 2 ↦ (Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{v}) j).app m x.1)
      let c : Fin (m.unop.len + 1) ⥤ ULift.{v} (Fin 2) :=
        Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom x.2) k))
          (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
      refine congrArg ((A.prod' c) ⋙ ·) ?_
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
      rcases X with ⟨X, ⟨a⟩⟩
      rcases Y with ⟨Y, ⟨b⟩⟩
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      fin_cases a <;> fin_cases b
      · apply Pointed.Hom.ext
        funext y
        rcases y with _ | y
        · rfl
        · dsimp only [StrictConcatenation.finConcatHomotopy, StrictConcatenation.finConcatFunctor, StrictConcatenation.finConcatMap]
          split <;> rename_i h <;> rw [h]
      · apply congrArg (· ≫ f.1 i)
        apply Pointed.Hom.ext
        funext y
        cases y <;> rfl
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · rfl
  · refine ⟨?_, fun i ↦ ?_⟩
    · convert hF.1 using 3 <;> try rfl
      apply SSet.hom_ext
      intro m
      apply ConcreteCategory.hom_ext
      intro x
      let A := CategoryTheory.Functor.pi'
        (fun j : Fin n ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{v}) j).app m x)
      refine congrArg (A ⋙ ·) ?_
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Pointed.Hom.ext
      funext y
      rcases y with _ | y
      · rfl
      · dsimp only [StrictConcatenation.finConcatFunctor, StrictConcatenation.finConcatMap]
        split <;> rename_i h <;> rw [h]
    · obtain ⟨J, h₀, h₁, hJ, hc⟩ := hF.2 i
      refine ⟨J, h₀, h₁, ?_, hc⟩
      convert hJ using 3 <;> try rfl
      apply SSet.hom_ext
      intro m
      apply ConcreteCategory.hom_ext
      intro x
      let A := CategoryTheory.Functor.pi'
        (fun j : Fin n ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{v}) j).app m x.1)
      let c : Fin (m.unop.len + 1) ⥤ ULift.{v} (Fin 2) :=
        Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom x.2) k))
          (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
      refine congrArg ((A.prod' c) ⋙ ·) ?_
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
      rcases X with ⟨X, ⟨a⟩⟩
      rcases Y with ⟨Y, ⟨b⟩⟩
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      fin_cases a <;> fin_cases b
      · apply Pointed.Hom.ext
        funext y
        rcases y with _ | y
        · rfl
        · dsimp only [StrictConcatenation.finConcatHomotopy, StrictConcatenation.finConcatFunctor, StrictConcatenation.finConcatMap]
          split <;> rename_i h <;> rw [h]
      · apply congrArg (· ≫ f.1 i)
        apply Pointed.Hom.ext
        funext y
        cases y <;> rfl
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The product of the point-indexed diagrams is a point, even for an empty family.
Reindex the relative colimit of HA 3.1.1.10 and apply HTT 4.3.1.4. -/
private theorem cocartesian_of_pointConcat {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{v}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {n : ℕ} (d : Fin n → ((Δ[1] : SSet.{v}) ⟶ (actSub (q ≫ r) : SSet.{v})))
    (hd : ∀ j, OrderedColimit r q (pointConeIso.hom ≫ d j))
    (ht : ∀ j, (d j ≫ (actSub (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = unaryArity)
    (F : (∏ᶜ fun _ : Fin n ↦ (actSub (q ≫ r) : SSet.{v})) ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hF : StrictConcatenation.IsConcat n (q ≫ r) F) :
    HigherToposTheory.IsCocartesianEdge q (Pi.lift d ≫ F ≫ (actSub (q ≫ r)).ι) := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let K : Fin n → SSet.{v} := fun _ ↦ Δ[0]
  let a : (Δ[0] : SSet.{v}) ⟶ ∏ᶜ K := Pi.lift (fun _ ↦ 𝟙 _)
  let b : (∏ᶜ K) ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from _
  let e : (Δ[0] : SSet.{v}) ≅ ∏ᶜ K :=
    ⟨a, b, stdSimplex.isTerminalObj₀.hom_ext _ _, by
      apply Pi.hom_ext
      intro j
      exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : IsIso e.inv := e.isIso_inv
  let R := HigherToposTheory.simplicialRightConeFunctor
  let P := Pi.lift (fun j ↦ R.map (Pi.π K j) ≫ pointConeIso.hom ≫ d j)
  let c := P ≫ F ≫ (actSub (q ≫ r)).ι
  have hC : IsRelativeColimitDiagram q c := relativeColimit_of_orderedConcat hr hp hq K
    (fun j ↦ pointConeIso.hom ≫ d j) hd (fun j ↦ by
      change (d j ≫ (actSub (q ≫ r)).ι ≫ q ≫ r).app _
        (pointConeIso.hom.app _ (simplicialRightConeVertex Δ[0])) = _
      have h := congrArg SSet.yonedaEquiv pointConeIso_target
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
      change pointConeIso.hom.app _ (simplicialRightConeVertex Δ[0]) =
        stdSimplex.obj₀Equiv.symm 1 at h
      rw [h]
      exact ht j) (fun _ ↦ HigherToposTheory.isWeaklyContractible_stdSimplex ⦋0⦌) F hF
  have eq : R.map e.hom ≫ P = pointConeIso.hom ≫ Pi.lift d := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π,
      ← Functor.map_comp_assoc]
    have he : e.hom ≫ Pi.π K j = 𝟙 (Δ[0] : SSet.{v}) := Pi.lift_comp_π _ _
    rw [he, CategoryTheory.Functor.map_id, Category.id_comp]
  have hsmall : IsRelativeColimitDiagram q (R.map e.hom ≫ c) := by
    apply (HigherToposTheory.isRelativeColimitDiagram_iff_shared q _).2
    apply (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp q _).1
    apply HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_of_rightAnodyne_restrict
      e.inv (MorphismProperty.llp_of_isIso _ _) q
    change HigherToposTheory.PointwiseKanExtension.IsRelativeColimitDiagram q
      (R.map e.inv ≫ R.map e.hom ≫ c)
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp q c).2
      ((HigherToposTheory.isRelativeColimitDiagram_iff_shared q c).1 hC)
  rw [show R.map e.hom ≫ c = pointConeIso.hom ≫ Pi.lift d ≫ F ≫ (actSub (q ≫ r)).ι from by
    dsimp only [c]
    rw [← Category.assoc, eq, Category.assoc]] at hsmall
  apply (HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge q _).1
  rw [HigherToposTheory.simplicialJoinStdIso]
  exact hsmall

set_option backward.isDefEq.respectTransparency false in
/-- The ordered binary product restricted to a cone and a fixed object has the
projection cylinders required by HA 3.1.1.21. -/
private theorem orderedConcatenation_of_strict {D X : SSet.{v}}
    {p : X ⟶ FinitePointed.nerve.{v}}
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{v})) ⟶ (actSub p : SSet.{v})}
    (hF : StrictConcatenation.IsConcat 2 p F) (d : D ⟶ (actSub p : SSet.{v}))
    (z : (actSub p : SSet.{v}) _⦋0⦌) :
    IsOrderedConcatenation p (d ≫ (actSub p).ι) z.val
      (d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const z) ≫ F ≫ (actSub p).ι) := by
  let A := (actSub p : SSet.{v})
  let j := (actSub p).ι
  let t := lift d (SSet.const z)
  have ht : t ≫ OrderedBinary.pairToFinTwo A =
      d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const z) := by
    apply Pi.hom_ext
    intro i
    by_cases hi : i = 0
    · subst i
      rw [Category.assoc, OrderedBinary.pairToFinTwo_zero,
        CartesianMonoidalCategory.lift_fst, Category.assoc, Pi.lift_comp_π]
      exact (Category.comp_id d).symm
    · obtain rfl : i = 1 := by omega
      rw [Category.assoc, OrderedBinary.pairToFinTwo_one,
        CartesianMonoidalCategory.lift_snd, Category.assoc, Pi.lift_comp_π]
      exact (SSet.comp_const d z).symm
  obtain ⟨_, hproj⟩ := OrderedBinary.strictlyOrdered p F hF
  obtain ⟨H₁, h₁₀, h₁₁, h₁b, h₁c⟩ := hproj 0
  obtain ⟨H₂, h₂₀, h₂₁, h₂b, h₂c⟩ := hproj 1
  have end₀ (H : (A ⊗ A) ⊗ Δ[1] ⟶ X)
      (h : ι₀ ≫ H = (OrderedBinary.pairToFinTwo A ≫ F) ≫ j) :
      ι₀ ≫ (t ▷ Δ[1]) ≫ H = d ≫
        Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const z) ≫ F ≫ j := by
    rw [ι₀_comp_assoc, h]
    simp only [← Category.assoc, ht]
  refine ⟨(t ▷ Δ[1]) ≫ H₁, (t ▷ Δ[1]) ≫ H₂, end₀ H₁ h₁₀, ?_,
    end₀ H₂ h₂₀, ?_, ?_⟩
  · rw [ι₁_comp_assoc, h₁₁]
    change t ≫ fst A A ≫ j = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
  · rw [ι₁_comp_assoc, h₂₁]
    change t ≫ snd A A ≫ j = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
    rfl
  · intro x M N hx hz
    have hinp : ((j ≫ p) ⊗ₘ (j ≫ p)).app (op ⦋0⦌) (t.app (op ⦋0⦌) x) =
        (ComposableArrows.mk₀ M, ComposableArrows.mk₀ N) := by
      change ((d ≫ j ≫ p).app _ x, (j ≫ p).app _
        ((SSet.const z : D ⟶ A).app _ x)) = _
      rw [constant_at_vertex]
      exact Prod.ext hx hz
    have pull (H : (A ⊗ A) ⊗ Δ[1] ⟶ X) :
        lift (SSet.const x) (𝟙 Δ[1]) ≫ ((t ▷ Δ[1]) ≫ H) =
          lift (SSet.const (t.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ H := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    have vert (i : Fin 2) (H : (A ⊗ A) ⊗ Δ[1] ⟶ X)
        (h : H ≫ p = (((j ≫ p) ⊗ₘ (j ≫ p)) ⊗ₘ 𝟙 _) ≫ OrderedBinary.binProjNerve i) :
        (lift (SSet.const (t.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ H) ≫ p =
          HigherToposTheory.nerveEdge (binaryProjection M N i) := by
      rw [Category.assoc, h, ← Category.assoc]
      change ((lift (SSet.const (t.app (op ⦋0⦌) x)) (𝟙 Δ[1])) ≫
        (((j ≫ p) ⊗ₘ (j ≫ p)) ▷ Δ[1])) ≫ OrderedBinary.binProjNerve i = _
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      change lift (SSet.const (((j ≫ p) ⊗ₘ (j ≫ p)).app (op ⦋0⦌) (t.app (op ⦋0⦌) x)))
        (𝟙 Δ[1]) ≫ OrderedBinary.binProjNerve i = _
      rw [hinp]
      exact binProjNerve_vertical M N i
    rw [pull H₁, pull H₂]
    rw [(finProj_eq_binProj M N).1, (finProj_eq_binProj M N).2]
    exact ⟨vert 0 H₁ h₁b, h₁c _, vert 1 H₂ h₂b, h₂c _⟩

/-- The prescribed ordered tests give the weak tests on the two-factor
concatenation used in HA 3.1.1.10. -/
private theorem orderedColimit_of_tests {C O K : SSet.{v}} [C.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}} (hp : IsInfinityOperad (q ≫ r))
    (d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}))
    (h : ∀ z g, IsOrderedConcatenation (q ≫ r) (d ≫ (actSub (q ≫ r)).ι) z g →
      ∃ gA, gA ≫ (actSub (q ≫ r)).ι = g ∧ OrderedWeak r q gA) :
    OrderedColimit r q d := by
  obtain ⟨F, hF⟩ := StrictConcatenation.exists_isConcat hp 2
  refine ⟨F, hF, fun x ↦ ?_⟩
  obtain ⟨gA, hgA, hweak⟩ := h x.val _ (orderedConcatenation_of_strict hF d x)
  let a := d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const x) ≫ F
  have e : gA = a := (cancel_mono (actSub (q ≫ r)).ι).1
    (hgA.trans (by dsimp only [a]; simp only [Category.assoc]))
  change OrderedWeak r q a
  rw [← e]
  exact hweak

private abbrev HasUnaryPointLifts {C O : SSet.{v}} (q : C ⟶ O)
    (r : O ⟶ FinitePointed.nerve.{v}) : Prop :=
  ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    {M : FinitePointed.{v}} {f : M ⟶ FinitePointed.obj 1},
    EdgeOver r e f → f.toFun ⁻¹' {none} = {none} →
    ∃ (z : C _⦋0⦌) (c : Edge x z), q.app (op ⦋1⦌) c.edge = e.edge ∧
      ∃ d : (Δ[1] : SSet.{v}) ⟶ (actSub (q ≫ r) : SSet.{v}),
        d ≫ (actSub (q ≫ r)).ι = SSet.yonedaEquiv.symm c.edge ∧
        OrderedColimit r q (pointConeIso.hom ≫ d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- HA 3.1.1.13 for an active map whose source has been ordered into blocks. -/
private theorem liftActiveOrdered {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hLift : HasUnaryPointLifts q r)
    {N : FinitePointed.{v}} (A : Fin N.arity → FinitePointed.{v})
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    (he : EdgeOver r e ((finConcatMap (N := unaryBlocks N.arity) (fun j ↦ FinitePointed.allToOne (A j))) ≫
      eqToHom (unaryConcat_eq N))) : ExactCocartesianLift q x e := by
  let p := q ≫ r
  let n := N.arity
  let J := ULift.{v} (Fin n)
  let s (j : J) := orderedBlockProjection A j.down
  let f (j : J) := FinitePointed.allToOne (A j.down)
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hs : SmashPattern.Decomposition s := orderedBlockDecomposition A
  choose x' a ha using fun j : J ↦ hp.1 _ _ (s j) (hs.1 j) x he.source
  choose y' b hb using fun j : J ↦ hr.1 N _ (FinitePointed.ρ N j) (FinitePointed.isInert_ρ N j) y he.target
  have halign (j : J) :
      ((finConcatMap (N := unaryBlocks n) fun i ↦ FinitePointed.allToOne (A i)) ≫
        eqToHom (unaryConcat_eq N)) ≫ FinitePointed.ρ N j = s j ≫ f j := by
    rcases j with ⟨j⟩
    rw [Category.assoc, ← unaryBlock_ρ N j, blockMap_naturality]
  choose u hu S hS using fun j : J ↦ projectEdge e ((a j).map q) (b j) (f j) he
    (cocartesian_and_map_of_inertLift hq (hs.1 j) (a j) (ha j)).1 (hb j).1 (halign j)
  choose z d hd dA hdA hdCol using fun j : J ↦ hLift (x' j) (u j) (hu j)
    ((FinitePointed.preimage_none_eq_iff _).2 rfl)
  obtain ⟨g, hg₀, hgq, hgP⟩ := liftProjectedArrows hr hp hq hs x y e he.source he.target
    x' z y' a b d u ha hb hd S hS
  let Z (i : Fin n) := dA ⟨i⟩
  let I := (Δ[1] : SSet.{v})
  let X := (actSub p : SSet.{v})
  let D := ∏ᶜ fun _ : Fin n ↦ X
  let aZ : I ⟶ D := Pi.lift Z
  let bZ : D ⟶ ∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{v} :=
    Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p)
  obtain ⟨F, hF⟩ := StrictConcatenation.exists_isConcat hp n
  let w := aZ ≫ F ≫ (actSub p).ι
  have heZ (j : J) : (dA j ≫ (actSub p).ι) ≫ p = nerveEdge (f j) := by
    rw [hdA]
    change SSet.yonedaEquiv.symm (d j).edge ≫ q ≫ r = _
    rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, hd]
    exact (symm_edge_comp_eq_nerveEdge_iff (u j) _).2 (hu j)
  have hWT : IsCocartesianEdge q w := cocartesian_of_pointConcat hr hp hq Z
    (fun j ↦ hdCol ⟨j⟩) (fun j ↦ by
      change ((dA ⟨j⟩ ≫ (actSub p).ι) ≫ p).app _ (atVertex 1) = unaryArity
      rw [heZ]
      exact nerveEdge_end_right _) F hF
  let colors (v : I _⦋0⦌) (j : J) := if stdSimplex.obj₀Equiv v = 0 then A j.down else FinitePointed.obj 1
  have hColors₀ : (fun j : Fin n ↦ colors (atVertex 0) ⟨j⟩) = A := by
    funext j
    change (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 0 then A j else _) = _
    rw [Equiv.apply_symm_apply, ite_eq_left rfl]
  have hColors₁ : (fun j : Fin n ↦ colors (atVertex 1) ⟨j⟩) = unaryBlocks n := by
    funext j
    change (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 1) = 0 then A j else _) = _
    rw [Equiv.apply_symm_apply, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  let total (v : I _⦋0⦌) := finConcatObj (fun j ↦ colors v ⟨j⟩)
  have hColor (v : I _⦋0⦌) (j : J) :
      (dA j ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) v = ComposableArrows.mk₀ (colors v j) := by
    rw [← Category.assoc, heZ]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    by_cases hi : i = 0
    · subst i
      rw [nerveEdge_end_left]
      change _ = ComposableArrows.mk₀ (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 0
        then A j.down else FinitePointed.obj 1)
      rw [Equiv.apply_symm_apply, ite_eq_left rfl]
    · obtain ⟨j', hj'⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
      have h : i = 1 := hj'.trans (congrArg Fin.succ (Fin.eq_zero j'))
      rw [h] at hi ⊢
      rw [nerveEdge_end_right]
      change _ = ComposableArrows.mk₀ (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 1) = 0
        then A j.down else FinitePointed.obj 1)
      rw [Equiv.apply_symm_apply, ite_eq_right hi]
  have hB (v : I _⦋0⦌) (j : Fin n) :
      ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{v}) j).app (op ⦋0⦌)
        ((aZ ≫ bZ).app (op ⦋0⦌) v)).obj 0 = colors v ⟨j⟩ := by
    change ((aZ ≫ bZ ≫ Pi.π _ j).app _ v).obj 0 = _
    rw [Pi.map_π, ← Category.assoc, Pi.lift_comp_π, hColor]
    rfl
  obtain ⟨HW, hW0, hW1, hWb, hWco⟩ :
      ∃ HW : Fin n → (I ⊗ I ⟶ C),
        (∀ j, ι₀ ≫ HW j = w) ∧
        (∀ j, ι₁ ≫ HW j = Z j ≫ (actSub p).ι) ∧
        (∀ j, HW j ≫ p = ((aZ ≫ bZ) ▷ I) ≫ StrictConcatenation.finProjNerve n j) ∧
        (∀ v j, IsCocartesianEdge p (lift (SSet.const v) (𝟙 I) ≫ HW j)) := by
    have spec := precompProjectionData aZ (concatProjectionData hF)
    choose H h0 h1 hB hco using spec.2.2
    refine ⟨H, h0, fun j ↦ ?_, fun j ↦ ?_, fun v j ↦ hco j v⟩
    · rw [h1]
      change (Pi.lift Z ≫ Pi.π _ j) ≫ (actSub p).ι = _
      rw [Pi.lift_comp_π]
    · rw [hB]
      change (aZ ▷ I) ≫ (bZ ▷ I) ≫ finProjNerve n j = _
      rw [← comp_whiskerRight_assoc]
  have hWorld : ∀ v, (w ≫ p).app (op ⦋0⦌) v = ComposableArrows.mk₀ (total v) := by
    intro v
    rw [show w ≫ p = (aZ ≫ bZ) ≫ finConcatNerve n from by
      rw [Category.assoc, Category.assoc, hF.1, Category.assoc]]
    change (finConcatNerve n).app _ ((aZ ≫ bZ).app _ v) = _
    rw [finConcatNerve_vertex, show (fun j ↦ _) = (fun j ↦ colors v ⟨j⟩) from funext (hB v)]
  have hgArity : g ≫ p = nerveEdge
      ((finConcatMap (N := unaryBlocks n) (fun j ↦ FinitePointed.allToOne (A j))) ≫
        eqToHom (unaryConcat_eq N)) := by
    rw [← Category.assoc, hgq]
    exact (symm_edge_comp_eq_nerveEdge_iff e _).2 he
  have hGarl : ∀ v, (g ≫ p).app (op ⦋0⦌) v = ComposableArrows.mk₀ (total v) := by
    intro v
    rw [hgArity]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    by_cases hi : i = 0
    · subst i
      calc
        _ = ComposableArrows.mk₀ (finConcatObj A) := nerveEdge_end_left _
        _ = _ := congrArg (fun M ↦ ComposableArrows.mk₀ (finConcatObj M)) hColors₀.symm
    · obtain ⟨j', hj'⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
      have h : i = 1 := hj'.trans (congrArg Fin.succ (Fin.eq_zero j'))
      rw [h, nerveEdge_end_right]
      exact congrArg ComposableArrows.mk₀ ((unaryConcat_eq N).symm.trans (congrArg finConcatObj hColors₁).symm)
  choose HG hG0 hG1 hGv0 hGv1 hGco using hgP
  let proj (v : I _⦋0⦌) (j : J) :=
    orderedBlockProjection (fun j' ↦ colors v ⟨j'⟩) j.down
  have hWvert (v : I _⦋0⦌) (j : Fin n) :
      (lift (SSet.const v) (𝟙 I) ≫ HW j) ≫ p = nerveEdge (proj v ⟨j⟩) := by
    rw [Category.assoc, hWb, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp, finProjNerve_slice]
    exact congrArg (fun M ↦ nerveEdge (orderedBlockProjection M j)) (funext (hB v))
  have hGvert (v : I _⦋0⦌) (j : Fin n) :
      (lift (SSet.const v) (𝟙 I) ≫ HG ⟨j⟩) ≫ p = nerveEdge (proj v ⟨j⟩) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    by_cases hi : i = 0
    · subst i
      exact (hGv0 ⟨j⟩).trans (congrArg (fun M ↦ nerveEdge (orderedBlockProjection M j)) hColors₀.symm)
    · obtain ⟨j', hj'⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
      have h : i = 1 := hj'.trans (congrArg Fin.succ (Fin.eq_zero j'))
      rw [h]
      calc
        _ = nerveEdge (FinitePointed.ρ N ⟨j⟩) := hGv1 ⟨j⟩
        _ = nerveEdge (orderedBlockProjection (unaryBlocks n) j) := by
          rw [unaryBlock_ρ, nerveEdge_eqToHom_comp]
        _ = _ := congrArg (fun M ↦ nerveEdge (orderedBlockProjection M j)) hColors₁.symm
  have hGC : IsCocartesianEdge q g := cocartesian_of_sameProjections hp hWT Z hWorld hGarl
    (fun v j ↦ hColor v j) (fun v ↦ orderedBlockDecomposition _) HW (fun j ↦ HG ⟨j⟩)
    hW0 (fun j ↦ hG0 ⟨j⟩) hW1 (fun j ↦ (hG1 ⟨j⟩).trans (hdA ⟨j⟩).symm)
    hWvert hGvert hWco (fun v j ↦ by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      exact hGco ⟨j⟩ i)
  let c : Edge x (C.δ 0 (SSet.yonedaEquiv g)) := Edge.mk (SSet.yonedaEquiv g) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hg₀, SSet.yonedaEquiv_const]) rfl
  have hc : q.app (op ⦋1⦌) c.edge = e.edge := by
    change q.app _ (SSet.yonedaEquiv g) = _
    rw [← SSet.yonedaEquiv_comp, hgq, Equiv.apply_symm_apply]
  refine ⟨_, c, (c.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) hc).trans e.tgt_eq), hc, ?_⟩
  change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g))
  rwa [Equiv.symm_apply_apply]

/-- Ordering the fibers of the active arity map uses an inert isomorphism at the source. -/
private theorem liftActiveEdge {C O : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hLift : HasUnaryPointLifts q r)
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    {M N : FinitePointed.{v}} {f : M ⟶ N} (he : EdgeOver r e f)
    (hf : f.toFun ⁻¹' {none} = {none}) :
    ExactCocartesianLift q x e := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  obtain ⟨A, i, hi⟩ := active_blocks f hf
  let b := (finConcatMap (N := unaryBlocks N.arity) (fun j ↦ FinitePointed.allToOne (A j))) ≫
    eqToHom (unaryConcat_eq N)
  have hbi : b = i.hom ≫ f := by
    change _ ≫ eqToHom (unaryConcat_eq N) = _
    rw [← unaryBlocksIso_hom]
    exact hi
  have hcomp : i.inv ≫ b = f := by rw [hbi, Iso.inv_hom_id_assoc]
  have hi' := inert_iso i.symm
  obtain ⟨x', a, ha⟩ := hp.1 _ _ i.inv hi' x he.source
  obtain ⟨ha', hac⟩ := cocartesian_and_map_of_inertLift hq hi' a ha
  obtain ⟨T⟩ := (nerve.nonempty_compStruct_iff i.inv b f).2 hcomp
  obtain ⟨e', he', ⟨U⟩⟩ := exists_edge_of_compStruct ha'.2 e T ha'.1 he
  obtain ⟨z, c, hz, hc, hcc⟩ := liftActiveOrdered hr hp hq hLift A x' e' he'
  subst y
  have hd : c.map q = e' := Edge.ext hc
  rw [← hd] at U
  obtain ⟨d, hd, ⟨V⟩⟩ := liftComposite q a c U
  exact ⟨z, d, rfl, congrArg Edge.edge hd, (isCocartesianEdge_iff_of_compStruct V hac).1 hcc⟩

/-- The selected-target comparison of HA 3.1.1.16 tests active pushforward
from the actual strict fiber. -/
private theorem pushforward_of_orderedWeak {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}} (hq : IsCocartesianFibration q)
    {W : O _⦋0⦌} (a : simplicialRightCone K ⟶ strictFiber q W)
    (d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hd : d ≫ (actSub (q ≫ r)).ι = a ≫ pullback.fst _ _) (hw : OrderedWeak r q d)
    {Z : O _⦋0⦌} (hZ : r.app (op ⦋0⦌) Z = unaryArity)
    (m : Edge W Z) (hm : m.edge ∈ (actSub r).obj (op ⦋1⦌))
    {F H} (hF : IsEdgeTransport q m F H) : IsColimitDiagram (a ≫ F) := by
  let qA := strictActiveMap q r
  let i := simplicialRightConeDiagram.app K
  let v := unaryToActive (q ≫ r)
  let W' : (actSub r : SSet.{v}) _⦋0⦌ := ⟨W, vertex_mem_activeSub r W⟩
  let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub r
  let : (actSub r : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
  have sq := ActiveFiberComparison.isPullback_activeSub r q qA (strictActiveMap_ι q r)
  have hψ : _ := ActiveFiberComparison.isPullback_overPullbackMap _
    (HigherToposTheory.simplicialUndercategoryRelativeComparison_projection i d qA) v
  exact (unaryComparison_iff_originalPushforwards sq hq r unaryArity v (unaryToActive_ι _)
    (W := W') a d hd _ _ hψ (IsPullback.of_hasPullback _ _)).1 hw Z hZ m hm F H hF

set_option backward.isDefEq.respectTransparency false in
/-- Use the nullary summand clause of HA 3.1.1.2 to forget the added object. -/
private theorem orderedWeak_of_orderedColimit {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})}
    (h : OrderedColimit r q d) : OrderedWeak r q d := by
  let m : strictFiber (q ≫ r) unaryArity ⟶ strictFiber r unaryArity :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hm : m ≫ unaryToActive r = unaryToActive (q ≫ r) ≫ strictActiveMap q r := by
    apply (cancel_mono (actSub r).ι).1
    rw [Category.assoc, unaryToActive_ι, Category.assoc, strictActiveMap_ι q r,
      ← Category.assoc, unaryToActive_ι]
    exact pullback.lift_fst _ _ _
  obtain ⟨F, hF, hW⟩ := h
  obtain ⟨hb, hl⟩ := OrderedBinary.strictlyOrdered (q ≫ r) F hF
  apply (ActiveFiberComparison.trivialKanFibrations_targets_iff m hm _ _).1
  apply (HABook.operadicColimitDiagram.2 O C r q hr hp hq K d).2
  refine ⟨OrderedBinary.pairToFinTwo _ ≫ F, ⟨?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · exact hb.trans (congrArg (_ ≫ ·) HABook.OrderedComparison.orderedBaseLiteral.1.symm)
  · obtain ⟨H, h₀, h₁, hbase, hco⟩ := hl 0
    exact ⟨H, h₀, h₁, hbase.trans (congrArg (_ ≫ ·)
      (HABook.OrderedComparison.orderedBaseLiteral.2 0).symm), hco⟩
  · obtain ⟨H, h₀, h₁, hbase, hco⟩ := hl 1
    exact ⟨H, h₀, h₁, hbase.trans (congrArg (_ ≫ ·)
      (HABook.OrderedComparison.orderedBaseLiteral.2 1).symm), hco⟩
  · have htest := (ActiveFiberComparison.trivialKanFibrations_targets_iff m hm _ _).2 (hW x)
    rw [← Category.assoc (lift (𝟙 _) _), OrderedBinary.lift_const_pairToFinTwo]
    exact htest

/-- For a unary fiber, test the weak cone along the identity. -/
private theorem fiberColimit_of_orderedColimit {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hco : IsCocartesianFibration q)
    {X : O _⦋0⦌} (hX : r.app (op ⦋0⦌) X = unaryArity)
    (c : simplicialRightCone K ⟶ strictFiber q X)
    (d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}))
    (hd : d ≫ (actSub (q ≫ r)).ι = c ≫ pullback.fst _ _) (h : OrderedColimit r q d) :
    IsColimitDiagram c := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hid : (Edge.id X).edge ∈ (actSub r).obj (op ⦋1⦌) := by
    have hmem := range_const_le_pointwiseActive (L := (Δ[1] : SSet.{v})) r X
    rw [pointwiseActive_eq] at hmem
    apply hmem _
    refine ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})), ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, ← HigherToposTheory.yonedaEquiv_symm_id_edge,
      Equiv.apply_symm_apply]
  have hcol := pushforward_of_orderedWeak hco c d hd (orderedWeak_of_orderedColimit hr hp hq h)
    hX (Edge.id X) hid (isEdgeTransport_id q X)
  exact (congrArg IsColimitDiagram (Category.comp_id c)).mp hcol

/-- Replacing a fiber cone by a coherently equivalent cone preserves each ordered test. -/
private theorem orderedColimit_of_areHomotopic {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {r : O ⟶ FinitePointed.nerve.{v}}
    {c d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})}
    (hcd : AreHomotopic c d) (h : OrderedColimit r q c) : OrderedColimit r q d := by
  let : InnerFibration (actSub (q ≫ r)).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : (actSub (q ≫ r) : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub (q ≫ r)).ι
  let : (actSub r : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
  let : InnerFibration (strictActiveMap q r) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (ActiveFiberComparison.isPullback_activeSub r q _
      (strictActiveMap_ι q r)) (mem_innerFibrations q))
  obtain ⟨F, hF, hC⟩ := h
  refine ⟨F, hF, fun x ↦ ?_⟩
  have e := hcd.comp_right
    (Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 (actSub (q ≫ r) : SSet.{v}) else SSet.const x) ≫ F)
  exact (restrictedComparison_of_areHomotopic (strictActiveMap q r) (unaryToActive _) e).1 (hC x)

set_option backward.isDefEq.respectTransparency false in
/-- Apply the prescribed-cone property to the constant base cone at a unary object. -/
private theorem liftConstantFiberCone {C O K : SSet.{v}}
    (q : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{v}) (X : O _⦋0⦌)
    (hX : r.app (op ⦋0⦌) X = unaryArity)
    (P : (simplicialRightCone K ⟶ C) → Prop)
    (hLift : ∀ (p : K ⟶ (pointwiseActive (q ≫ r) : SSet.{v}))
        (p₀ : simplicialRightCone K ⟶ (pointwiseActive r : SSet.{v})),
        simplicialRightConeDiagram.app K ≫ p₀ ≫ (pointwiseActive r).ι =
          p ≫ (pointwiseActive (q ≫ r)).ι ≫ q →
        r.app (op ⦋0⦌) ((p₀ ≫ (pointwiseActive r).ι).app (op ⦋0⦌)
          (simplicialRightConeVertex K)) = unaryArity →
        ∃ pBar, simplicialRightConeDiagram.app K ≫ pBar = p ≫ (pointwiseActive (q ≫ r)).ι ∧
          pBar ≫ q = p₀ ≫ (pointwiseActive r).ι ∧ P pBar)
    (d : K ⟶ strictFiber q X) :
    ∃ c : simplicialRightCone K ⟶ strictFiber q X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ P (c ≫ pullback.fst _ _) := by
  let p := d ≫ strictFiberToActive q r X ≫ (activeIso (q ≫ r)).inv
  let p₀ := Subcomplex.lift (SSet.const X : simplicialRightCone K ⟶ O)
    (range_const_le_pointwiseActive r X)
  have h₀ : p₀ ≫ (pointwiseActive r).ι = SSet.const X := Subcomplex.lift_ι _ _
  have hp : p ≫ (pointwiseActive (q ≫ r)).ι = d ≫ pullback.fst _ _ := by
    rw [Category.assoc, Category.assoc, activeIso_inv_ι]
    exact congrArg (d ≫ ·) (Subcomplex.lift_ι _ _)
  obtain ⟨c, hc, hcq, hP⟩ := hLift p p₀ (by
    rw [h₀, SSet.comp_const, ← Category.assoc p, hp, Category.assoc,
      strictFiber_fst_comp_eq_const, SSet.comp_const]) (by
    rw [h₀, constant_at_vertex, hX])
  let z : simplicialRightCone K ⟶ strictFiber q X :=
    pullback.lift c (stdSimplex.isTerminalObj₀.from _)
      ((hcq.trans h₀).trans (SSet.comp_const _ _).symm)
  refine ⟨z, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hc, hp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [pullback.lift_fst]
    exact hP

set_option backward.isDefEq.respectTransparency false in
/-- Compare a transport of the concatenated cone with applying a tensor functor
to the same tuple of cones. The indexing of the projections may be permuted. -/
private theorem isColimitDiagram_of_aligned_tensor {C O K : SSet.{v}}
    [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O} (hq : IsCocartesianFibration q)
    {J : Type v} {W X Y : O _⦋0⦌} {Z : J → O _⦋0⦌}
    {e : Edge X Y} {E : ∀ j, Edge X (Z j)} {k : Edge W X}
    {R : ∀ j, Edge W (Z j)} {m : Edge W Y}
    (hE : ∀ j, Nonempty (Edge.CompStruct k (E j) (R j)))
    (hm : Edge.CompStruct k e m)
    {G : (∏ᶜ fun j ↦ strictFiber q (Z j)) ⟶ strictFiber q Y}
    (hG : IsTensorFunctor q E e G)
    {F : strictFiber q W ⟶ strictFiber q Y} {HF} (hF : IsEdgeTransport q m F HF)
    (b : simplicialRightCone K ⟶ strictFiber q W)
    (d : simplicialRightCone K ⟶ ∏ᶜ fun j ↦ strictFiber q (Z j))
    (hb : IsColimitDiagram (b ≫ F))
    (Q : ∀ j, strictFiber q W ⟶ strictFiber q (Z j))
    (hQ : ∀ j, ∃ H, IsEdgeTransport q (R j) (Q j) H)
    (hd : ∀ j, AreHomotopic (b ≫ Q j) (d ≫ Pi.π _ j)) :
    IsColimitDiagram (d ≫ G) := by
  let : InnerFibration q := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (strictFiber q Y).Quasicategory := quasicategory_strictFiber _
  let : ∀ j, (strictFiber q (Z j)).Quasicategory := fun j ↦ quasicategory_strictFiber _
  obtain ⟨P, L, hP, ⟨HL, hL⟩, hGL⟩ := hG
  obtain ⟨T, HT, hT⟩ := exists_isEdgeTransport hq k
  have hQ' (j : J) : AreHomotopic (b ≫ T ≫ P j) (d ≫ Pi.π _ j) := by
    obtain ⟨H, hH⟩ := hT.exists_comp (hE j).some (hP j).choose_spec
    exact ((hH.areHomotopic hq (hQ j).choose_spec).comp_left b).trans (hd j)
  have hTuple : AreHomotopic (b ≫ T ≫ Pi.lift P) d := by
    have h₁ : b ≫ T ≫ Pi.lift P = Pi.lift (fun j ↦ b ≫ T ≫ P j) := by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    have h₂ : d = Pi.lift (fun j ↦ d ≫ Pi.π _ j) := by
      apply Pi.hom_ext
      intro j
      rw [Pi.lift_comp_π]
    rw [h₁, h₂]
    exact areHomotopic_piLift hQ'
  obtain ⟨H, hH⟩ := hT.exists_comp hm hL
  have hComp : AreHomotopic (b ≫ T ≫ L) (b ≫ F) := (hH.areHomotopic hq hF).comp_left b
  have e₁ : AreHomotopic (b ≫ T ≫ Pi.lift P ≫ G) (d ≫ G) := by
    simpa only [Category.assoc] using hTuple.comp_right G
  have e₂ : AreHomotopic (b ≫ T ≫ Pi.lift P ≫ G) (b ≫ T ≫ L) :=
    (hGL.comp_left T).comp_left b
  exact (HigherToposTheory.isColimitDiagram_iff_of_areHomotopic
    (e₁.symm.trans (e₂.trans hComp))).2 hb

set_option backward.isDefEq.respectTransparency false in
private theorem orderedColimit_test {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {r : O ⟶ FinitePointed.nerve.{v}} (hp : IsInfinityOperad (q ≫ r))
    {d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})}
    (h : OrderedColimit r q d)
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{v})) ⟶ (actSub (q ≫ r) : SSet.{v})}
    (hF : StrictConcatenation.IsConcat 2 (q ≫ r) F)
    (z : (actSub (q ≫ r) : SSet.{v}) _⦋0⦌) :
    OrderedWeak r q (d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const z) ≫ F) := by
  let p := q ≫ r
  let A := (actSub p : SSet.{v})
  let t := Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 A else SSet.const z)
  obtain ⟨F₀, h₀, hW⟩ := h
  obtain ⟨H, H₀, H₁, _⟩ := exists_verticalEquivalence hp (concatProjectionData h₀) (concatProjectionData hF)
  have e : AreHomotopic (F₀ ≫ (actSub p).ι) (F ≫ (actSub p).ι) :=
    (HigherToposTheory.areHomotopic_iff_areLeftHomotopic _ _).2
      ⟨HigherToposTheory.coherentIsoCylinder _, H, H₀, H₁⟩
  have hh : AreHomotopic F₀ F := HABook.OperadicComparison.activeAreHomotopic p e
  have eq : AreHomotopic (d ≫ t ≫ F₀) (d ≫ t ≫ F) := (hh.comp_left t).comp_left d
  let : InnerFibration (actSub p).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub _
  let : A.Quasicategory := quasicategory_of_innerFibration (actSub p).ι
  let : (actSub r : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
  let : InnerFibration (strictActiveMap q r) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (ActiveFiberComparison.isPullback_activeSub r q _
      (strictActiveMap_ι q r)) (mem_innerFibrations q))
  exact (restrictedComparison_of_areHomotopic (strictActiveMap q r) (unaryToActive p) eq).1 (hW z)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Choose compatible ordered concatenations over the base. The weak cone
from adding a constant object lies in a strict fiber and has the indicated
two projections under the transport comparison of I020. -/
private theorem exists_fiberBinaryAddition {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsCocartesianFibration q)
    (X : O _⦋0⦌) (c : simplicialRightCone K ⟶ strictFiber q X) (z : C _⦋0⦌)
    (hC : OrderedColimit r q (c ≫ strictFiberToActive q r X)) :
    let R := q.app (op ⦋0⦌) z
    let zR : (strictFiber q R) _⦋0⦌ := HigherToposTheory.strictFiberVertex q z rfl
    let Xs : Fin 2 → O _⦋0⦌ := ![X, R]
    ∃ (W : O _⦋0⦌) (b : simplicialRightCone K ⟶ strictFiber q W)
      (w : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})),
      w ≫ (actSub (q ≫ r)).ι = b ≫ pullback.fst _ _ ∧ OrderedWeak r q w ∧
      ∃ (N : FinitePointed.{v}) (M : Fin 2 → FinitePointed.{v}) (f : ∀ i, N ⟶ M i),
        r.app (op ⦋0⦌) W = ComposableArrows.mk₀ N ∧
        Decomposition (fun i : ULift.{v} (Fin 2) ↦ f i.down) ∧
        ∃ (g : ∀ i, Edge W (Xs i)) (P : ∀ i, strictFiber q W ⟶ strictFiber q (Xs i)),
          (∀ i, IsCocartesianLift r (g i) (f i)) ∧
          (∀ i, ∃ H, IsEdgeTransport q (g i) (P i) H) ∧
          AreHomotopic (b ≫ P 0) c ∧ AreHomotopic (b ≫ P 1) (SSet.const zR) := by
  intro R zR Xs
  let p := q ≫ r
  let A := (actSub p : SSet.{v})
  let B := (actSub r : SSet.{v})
  let Aι := (actSub p).ι
  let Bι := (actSub r).ι
  let qA := strictActiveMap q r
  have hqA : qA ≫ Bι = Aι ≫ q := strictActiveMap_ι q r
  let : InnerFibration q := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  obtain ⟨G, hG⟩ := StrictConcatenation.exists_isConcat hr 2
  obtain ⟨F, hF, hFG⟩ := exists_compatibleConcat hr hp hq qA hqA G hG
  let a := c ≫ strictFiberToActive q r X
  let zA : A _⦋0⦌ := ⟨z, vertex_mem_activeSub p z⟩
  let xB : B _⦋0⦌ := ⟨X, vertex_mem_activeSub r X⟩
  let zB : B _⦋0⦌ := ⟨R, vertex_mem_activeSub r R⟩
  let v : (∏ᶜ fun _ : Fin 2 ↦ B) _⦋0⦌ :=
    (OrderedBinary.pairToFinTwo B).app (op ⦋0⦌) (xB, zB)
  let W := (G.app (op ⦋0⦌) v).val
  let t := a ≫ Pi.lift (fun j : Fin 2 ↦ if j = 0 then 𝟙 A else SSet.const zA)
  let w := t ≫ F
  have ha : a ≫ qA = SSet.const xB := by
    apply (cancel_mono Bι).1
    rw [Category.assoc, hqA, ← Category.assoc a, SSet.const_comp]
    change (c ≫ strictFiberToActive q r X ≫ Aι) ≫ q = SSet.const X
    unfold strictFiberToActive
    rw [Subcomplex.lift_ι, Category.assoc, strictFiber_fst_comp_eq_const, SSet.comp_const]
  have hzA : qA.app (op ⦋0⦌) zA = zB := by
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (congr_app hqA (op ⦋0⦌)) zA
    exact h
  have htPair : t = lift a (SSet.const zA) ≫ OrderedBinary.pairToFinTwo A := by
    calc
      t = a ≫ lift (𝟙 A) (SSet.const zA) ≫ OrderedBinary.pairToFinTwo A :=
        congrArg (a ≫ ·) (OrderedBinary.lift_const_pairToFinTwo A zA).symm
      _ = _ := by rw [← Category.assoc a, CartesianMonoidalCategory.comp_lift,
        Category.comp_id, SSet.comp_const]
  have ht : t ≫ Limits.Pi.map (fun _ : Fin 2 ↦ qA) = SSet.const v := by
    rw [htPair, Category.assoc, OrderedBinary.pairToFinTwo_naturality, ← Category.assoc]
    have eq : lift a (SSet.const zA) ≫ (qA ⊗ₘ qA) =
        lift (a ≫ qA) (SSet.const zA ≫ qA) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    rw [eq]
    rw [ha, SSet.const_comp, hzA]
    have hPair : (lift (SSet.const xB) (SSet.const zB) : simplicialRightCone K ⟶ B ⊗ B) =
        SSet.const ((xB, zB) : (B ⊗ B) _⦋0⦌) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, SSet.const_comp]
        rfl
      · rw [CartesianMonoidalCategory.lift_snd, SSet.const_comp]
        rfl
    rw [hPair, SSet.const_comp]
  have hw : w ≫ Aι ≫ q = SSet.const W := by
    calc
      w ≫ Aι ≫ q = t ≫ (F ≫ qA) ≫ Bι := by
        change (t ≫ F) ≫ Aι ≫ q = _
        simp only [Category.assoc, hqA]
      _ = (t ≫ Limits.Pi.map (fun _ : Fin 2 ↦ qA)) ≫ G ≫ Bι := by
        rw [hFG]
        simp only [Category.assoc]
      _ = _ := by
        rw [ht, SSet.const_comp]
        rfl
  let b : simplicialRightCone K ⟶ strictFiber q W :=
    pullback.lift (w ≫ Aι) (stdSimplex.isTerminalObj₀.from _) (hw.trans (SSet.comp_const _ _).symm)
  have hb : b ≫ pullback.fst _ _ = w ≫ Aι := pullback.lift_fst _ _ _
  have hweak : OrderedWeak r q w := orderedColimit_test hp hC hF zA
  refine ⟨W, b, w, hb.symm, hweak, ?_⟩
  let d (i : Fin 2) : simplicialRightCone K ⟶ strictFiber q (Xs i) :=
    Fin.cases c (fun j ↦ Fin.cases (SSet.const zR) (Fin.elim0 ·) j) i
  have hd (i : Fin 2) : d i ≫ pullback.fst _ _ = (t ≫ Pi.π _ i) ≫ Aι := by
    have hπ : t ≫ Pi.π (fun _ : Fin 2 ↦ A) i =
        a ≫ (if i = 0 then 𝟙 A else SSet.const zA) := by
      change (a ≫ Pi.lift _) ≫ Pi.π (fun _ : Fin 2 ↦ A) i = _
      rw [Category.assoc, Pi.lift_comp_π]
    rw [hπ, Category.assoc]
    fin_cases i
    · change c ≫ pullback.fst _ _ = a ≫ 𝟙 A ≫ Aι
      rw [Category.id_comp]
      change c ≫ pullback.fst _ _ = c ≫ strictFiberToActive q r X ≫ (actSub (q ≫ r)).ι
      unfold strictFiberToActive
      rw [Subcomplex.lift_ι]
    · change SSet.const zR ≫ pullback.fst _ _ = a ≫ SSet.const zA ≫ Aι
      rw [← Category.assoc a, SSet.comp_const, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (HigherToposTheory.strictFiberVertex_fst q z rfl)
  obtain ⟨N, M, f, hW, hblocks, g, P, hg, hP, he⟩ :=
    exists_coneBlockTransports hr.1 hq b d (precompProjectionData t (concatProjectionData hF)) hb hd
  exact ⟨N, M, f, hW, hblocks, g, P, hg, hP, he 0, he 1⟩

/-- The unary block and the remaining block reindex the original colors. -/
private def blockIndex {N R : FinitePointed.{v}} (i₀ : ordinary N)
    (eR : ordinary R ≃ { j : ordinary N // j ≠ i₀ }) :
    (Σ i : ULift.{v} (Fin 2), ordinary ((![(FinitePointed.obj 1 : FinitePointed.{v}), R] :
      Fin 2 → FinitePointed.{v}) i.down)) ≃ ordinary N := by
  classical
  let M : Fin 2 → FinitePointed.{v} := ![FinitePointed.obj 1, R]
  let e : ULift.{v} (Fin 2) ≃ Bool := Equiv.ulift.trans finTwoEquiv
  let h (i : ULift.{v} (Fin 2)) :
      ordinary (M i.down) ≃ (bif e i then ordinary R else ordinary (FinitePointed.obj 1 : FinitePointed.{v})) := by
    exact Fin.cases (motive := fun j ↦ ordinary (M j) ≃
      (bif e ⟨j⟩ then ordinary R else ordinary (FinitePointed.obj 1 : FinitePointed.{v})))
      (Equiv.refl _) (fun j ↦ Fin.cases (Equiv.refl _) (Fin.elim0 ·) j) i.down
  let e₀ : ordinary (FinitePointed.obj 1 : FinitePointed.{v}) ≃ {j : ordinary N // j = i₀} :=
    { toFun := fun _ ↦ ⟨i₀, rfl⟩
      invFun := fun _ ↦ ⟨0⟩
      left_inv := fun j ↦ ULift.down_injective (Fin.eq_zero j.down).symm
      right_inv := fun j ↦ Subtype.ext j.2.symm }
  exact (Equiv.sigmaCongr e h).trans ((Equiv.sumEquivSigmaBool _ _).symm.trans
    ((Equiv.sumCongr e₀ eR).trans (Equiv.sumCompl (· = i₀))))

set_option backward.isDefEq.respectTransparency false in
/-- CoCartesian inert legs of a fixed object give the constant transported objects. -/
private theorem const_transport_of_inertProjection {C O K : SSet.{v}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} (hq : IsCocartesianFibration q)
    {R X : O _⦋0⦌} (z : (strictFiber q R) _⦋0⦌) (x : (strictFiber q X) _⦋0⦌)
    {e : Edge R X}
    (a : Edge ((pullback.fst q (SSet.const R)).app (op ⦋0⦌) z)
      ((pullback.fst q (SSet.const X)).app (op ⦋0⦌) x))
    (ha : IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge))
    (haq : q.app (op ⦋1⦌) a.edge = e.edge)
    {T H} (hT : IsEdgeTransport q e T H) :
    AreHomotopic ((SSet.const z : simplicialRightCone K ⟶ _) ≫ T) (SSet.const x) := by
  let u := (SSet.const z : simplicialRightCone K ⟶ strictFiber q R)
  let v := (SSet.const x : simplicialRightCone K ⟶ strictFiber q X)
  have hLeft : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : simplicialRightCone K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hRight : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : simplicialRightCone K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let H₀ : SSet.Homotopy (u ≫ pullback.fst _ _) (v ≫ pullback.fst _ _) :=
    homotopyOfCylinder (snd _ _ ≫ SSet.yonedaEquiv.symm a.edge) (by
      rw [← Category.assoc, ι₀_snd, hLeft, Category.assoc, a.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp]) (by
      rw [← Category.assoc, ι₁_snd, hRight, Category.assoc, a.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp])
  have hH (v : (simplicialRightCone K) _⦋0⦌) :
      SSet.yonedaEquiv.symm (HigherToposTheory.SliceClassification.homEdge H₀ v).edge =
        SSet.yonedaEquiv.symm a.edge := by
    rw [HigherToposTheory.SliceClassification.homEdge_yoneda]
    change lift (SSet.const v) (𝟙 _) ≫ snd _ _ ≫ _ = _
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  refine areHomotopic_transportCone_atApex hq rfl rfl ?_ ?_ H₀
    (fun v ↦ by rw [hH]; exact ha) ?_ hT
  · rw [Category.assoc, strictFiber_fst_comp_eq_const, SSet.comp_const]
  · rw [Category.assoc, strictFiber_fst_comp_eq_const, SSet.comp_const]
  · change q.app (op ⦋1⦌) (HigherToposTheory.SliceClassification.homEdge H₀ _).edge = _
    exact (congrArg (q.app (op ⦋1⦌)) (SSet.yonedaEquiv.symm.injective (hH _))).trans haq

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refine the two-block test of I016 down to one moving coordinate of a tensor functor. -/
private theorem preservesColimit_single_coordinate {C O K : SSet.{v}}
    [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{v}}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsCocartesianFibration q)
    (hMap : IsOperadFibration (q ≫ r) r q)
    {N : FinitePointed.{v}} {X Y : O _⦋0⦌} {Xi : ordinary N → O _⦋0⦌}
    {g : ∀ j, Edge X (Xi j)} {f : Edge X Y} (hg : IsDirectSum r Xi X g)
    (hf : EdgeOver r f (FinitePointed.allToOne N))
    {G : (∏ᶜ fun j ↦ strictFiber q (Xi j)) ⟶ strictFiber q Y} (hG : IsTensorFunctor q g f G)
    (i₀ : ordinary N) (x : ∀ j, (strictFiber q (Xi j)) _⦋0⦌)
    (c : simplicialRightCone K ⟶ strictFiber q (Xi i₀))
    (hC : OrderedColimit r q (c ≫ strictFiberToActive q r (Xi i₀)))
    (d : simplicialRightCone K ⟶ ∏ᶜ fun j ↦ strictFiber q (Xi j))
    (hd₀ : d ≫ Pi.π _ i₀ = c) (hd₁ : ∀ j, j ≠ i₀ → d ≫ Pi.π _ j = SSet.const (x j)) :
    IsColimitDiagram (d ≫ G) := by
  classical
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hMap.2
  let : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  let L := { j : ordinary N // j ≠ i₀ }
  let R₀ : FinitePointed.{v} := FinitePointed.obj (Fintype.card L)
  let eR : ordinary R₀ ≃ L := Equiv.ulift.trans (Fintype.equivFin L).symm
  let z' (j : ordinary R₀) := (pullback.fst q (SSet.const (Xi (eR j).1))).app (op ⦋0⦌)
    (x (eR j).1)
  have hz' (j : ordinary R₀) : (q ≫ r).app (op ⦋0⦌) (z' j) = unaryArity :=
    (congrArg (r.app (op ⦋0⦌)) (strictFiber_over (x (eR j).1))).trans (hg.2 (eR j).1).1.target
  obtain ⟨z, a, hz, ha⟩ := hp.2.2 R₀ z' hz'
  let R := q.app (op ⦋0⦌) z
  let zR : (strictFiber q R) _⦋0⦌ := HigherToposTheory.strictFiberVertex q z rfl
  obtain ⟨W, b, w, hw, hWeak, M, A, s, hW, hS, u, P, hu, hP, hB₀, hB₁⟩ :=
    exists_fiberBinaryAddition hr hp hq (Xi i₀) c z hC
  have hA₀ : A 0 = FinitePointed.obj 1 :=
    nerveEquiv.symm.injective ((hu 0).1.target.symm.trans (hg.2 i₀).1.target)
  have hA₁ : A 1 = R₀ := nerveEquiv.symm.injective ((hu 1).1.target.symm.trans hz)
  obtain rfl : A = ![(FinitePointed.obj 1 : FinitePointed.{v}), R₀] := by
    funext i
    fin_cases i
    · exact hA₀
    · exact hA₁
  let A : Fin 2 → FinitePointed.{v} := ![FinitePointed.obj 1, R₀]
  let Xs : Fin 2 → O _⦋0⦌ := ![Xi i₀, R]
  let label := blockIndex i₀ eR
  let colors (i : ULift.{v} (Fin 2)) (j : ordinary (A i.down)) := Xi (label ⟨i, j⟩)
  let gR (j : ordinary R₀) : Edge R (Xi (eR j).1) :=
    Edge.mk ((a j).map q).edge ((a j).map q).src_eq
      (((a j).map q).tgt_eq.trans (strictFiber_over (x (eR j).1)))
  have hgR (j : ordinary R₀) : IsCocartesianLift r (gR j) (FinitePointed.ρ R₀ j) := by
    have h := (cocartesian_and_map_of_inertLift hMap
      (FinitePointed.isInert_ρ R₀ j) (a j) (ha j)).1
    exact ⟨h.1, h.2⟩
  let er (i : ULift.{v} (Fin 2)) (j : ordinary (A i.down)) : Edge (Xs i.down) (colors i j) :=
    Fin.cases (motive := fun k ↦ ∀ l : ordinary (A k), Edge (Xs k) (colors ⟨k⟩ l))
      (fun _ ↦ Edge.id (Xi i₀)) (fun k ↦ Fin.cases gR (Fin.elim0 ·) k) i.down j
  have her (i : ULift.{v} (Fin 2)) (j : ordinary (A i.down)) :
      IsCocartesianLift r (er i j) (FinitePointed.ρ (A i.down) j) := by
    rcases i with ⟨i⟩
    fin_cases i
    · change IsCocartesianLift r (Edge.id (Xi i₀)) (FinitePointed.ρ (FinitePointed.obj 1) j)
      refine ⟨unaryProjection_edgeOver_id rfl (hg.2 i₀).1.target j, ?_⟩
      rw [HigherToposTheory.yonedaEquiv_symm_id_edge]
      exact HigherToposTheory.isCocartesianEdge_const_of_fibration _
    · exact hgR j
  choose S H hSH using fun i j ↦ exists_isEdgeTransport hq (er i j)
  obtain ⟨β, hβ⟩ := hS.2
  obtain ⟨es, hes, hQ⟩ := exists_refinedProjectionTransports hW (fun i ↦ hu i.down) her β hβ hS.1 (fun i ↦ hP i.down)
    (fun i j ↦ ⟨H i j, hSH i j⟩)
  let index : ordinary M ≃ ordinary N := β.symm.trans label
  let Q (j : ordinary M) : strictFiber q W ⟶ strictFiber q (Xi (index j)) :=
    P (β.symm j).1.down ≫ S (β.symm j).1 (β.symm j).2
  let D (j : ordinary N) := strictFiber q (Xi j)
  let reindex := Pi.reindex index D
  let d' := d ≫ reindex.inv
  have hQd (j : ordinary M) : AreHomotopic (b ≫ Q j) (d' ≫ Pi.π _ j) := by
    have he : d' ≫ Pi.π _ j = d ≫ Pi.π D (index j) := by
      rw [Category.assoc]
      exact congrArg (d ≫ ·) (Pi.reindex_inv_π index D j)
    rw [he]
    change AreHomotopic (b ≫ P (β.symm j).1.down ≫ S (β.symm j).1 (β.symm j).2)
      (d ≫ Pi.π D (label (β.symm j)))
    generalize β.symm j = t
    obtain ⟨⟨i⟩, l⟩ := t
    fin_cases i
    · change AreHomotopic (b ≫ P 0 ≫ S ⟨0⟩ l) (d ≫ Pi.π D i₀)
      rw [hd₀, ← Category.assoc b]
      have hS₀ : AreHomotopic (S ⟨0⟩ l) (𝟙 (strictFiber q (Xi i₀))) :=
        (hSH ⟨0⟩ l).areHomotopic hq (isEdgeTransport_id q _)
      exact (hB₀.comp_right (S ⟨0⟩ l)).trans (by
        simpa only [Category.comp_id] using hS₀.comp_left c)
    · change AreHomotopic (b ≫ P 1 ≫ S ⟨1⟩ l) (d ≫ Pi.π D (eR l).1)
      rw [hd₁ _ (eR l).2, ← Category.assoc b]
      let a' : Edge ((pullback.fst q (SSet.const R)).app (op ⦋0⦌) zR) (z' l) :=
        Edge.mk (a l).edge
          ((a l).src_eq.trans (HigherToposTheory.strictFiberVertex_fst q z rfl).symm) (a l).tgt_eq
      have hcA : IsCocartesianEdge q (SSet.yonedaEquiv.symm a'.edge) :=
        (cocartesian_and_map_of_inertLift hMap (FinitePointed.isInert_ρ R₀ l) (a l) (ha l)).2
      have hS₁ := const_transport_of_inertProjection (K := K) hq
        zR (x (eR l).1) a' hcA rfl (hSH ⟨1⟩ l)
      exact (hB₁.comp_right (S ⟨1⟩ l)).trans hS₁
  let iso : M ≅ N := pointedIso ((Equiv.ulift.symm.trans index).trans Equiv.ulift)
  let σ : M ⟶ N := iso.hom
  have hσ : σ.toFun ⁻¹' {none} = {none} := FinitePointed.active_iso _ _ iso
  have hi (j : ordinary N) : σ ≫ FinitePointed.ρ N j = FinitePointed.ρ M (index.symm j) := by
    refine HigherAlgebra.Operad.comp_ρ_eq (inert_iso iso) ?_
    exact congrArg some (index.apply_symm_apply j)
  let E (j : ordinary N) : Edge W (Xi j) :=
    Edge.mk (es (index.symm j)).edge (es (index.symm j)).src_eq
      ((es (index.symm j)).tgt_eq.trans (congrArg Xi (index.apply_symm_apply j)))
  have hE (j : ordinary N) : EdgeOver r (E j) (σ ≫ FinitePointed.ρ N j) := by
    rw [hi]
    exact (hes.2 (index.symm j)).1
  obtain ⟨k, hk, hkE⟩ := (hr.2.1 M N σ W X hW hg.1 Xi g hg.2).exists_edge E hE
  have hks (j : ordinary M) : Nonempty (Edge.CompStruct k (g (index j)) (es j)) := by
    have he : E (index j) = es j := Edge.ext
      (congrArg (fun j' ↦ (es j').edge) (index.symm_apply_apply j))
    rw [← he]
    exact hkE _
  obtain ⟨m, ⟨hm⟩⟩ := exists_compStruct k f
  have hm' : EdgeOver r m (σ ≫ FinitePointed.allToOne N) := hk.comp hm hf
  have hAct : (σ ≫ FinitePointed.allToOne N).toFun ⁻¹' {none} = {none} :=
    FinitePointed.active_comp _ _ _ _ _ hσ ((FinitePointed.preimage_none_eq_iff _).2 rfl)
  have hmAct : m.edge ∈ (actSub r).obj (op ⦋1⦌) := by
    have hh := range_le_pointwiseActive_of_active r (SSet.yonedaEquiv.symm m.edge)
      ((symm_edge_comp_eq_nerveEdge_iff m _).2 hm') hAct
    rw [pointwiseActive_eq, Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      Equiv.apply_symm_apply] at hh
    exact hh
  obtain ⟨P', H', hP'⟩ := exists_isEdgeTransport hq m
  have hB := pushforward_of_orderedWeak hq b w hw hWeak hf.target m hmAct hP'
  have hG' : IsTensorFunctor q (fun j ↦ g (index j)) f (reindex.hom ≫ G) := by
    obtain ⟨T, U, hT, hU, h⟩ := hG
    refine ⟨fun j ↦ T (index j), U, fun j ↦ hT (index j), hU, ?_⟩
    have eq : Pi.lift (fun j ↦ T (index j)) ≫ reindex.hom = Pi.lift T := by
      apply Pi.hom_ext
      intro j
      obtain ⟨i, rfl⟩ := index.surjective j
      rw [Category.assoc, Pi.reindex_hom_π, Pi.lift_comp_π]
      exact Pi.lift_comp_π (fun j ↦ T (index j)) i
    rw [← Category.assoc, eq]
    exact h
  have hc := isColimitDiagram_of_aligned_tensor hq hks hm hG' hP' b d' hB Q hQ hQd
  change IsColimitDiagram ((d ≫ reindex.inv) ≫ reindex.hom ≫ G) at hc
  rwa [Category.assoc, Iso.inv_hom_id_assoc] at hc


open LeanFormalizations.Quasicategories (IsKappaSmall)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- HA Corollary 3.1.1.21. Compatibility with κ-small colimits is equivalent to
lifting prescribed active cones with unary apex to operadic colimit cones. -/
public theorem operadicKappaColimitCompatibility : HASpec.OperadicKappaColimitCompatibility.{u, v} := by
  unfold HASpec.OperadicKappaColimitCompatibility
  intro inert active ρ β addFin pr₁ pr₂ isInfinityOperad inertEdge activeEdge isOperadMap
    isOperadFibration isOperadCocartesianFibration fiber inc oneObj localActSub isWeakOperadicColimit
    isConcatDiagram isOperadicColimit isSum induced isTensor localSlice preservesSeparately
    compatibleWithColimits κ hκ O C hO hC r q hr hCOp hf
  constructor
  · intro hLeft K hSmall p p₀ hp hx
    have hAtShape := HABook.operadicColimitLiftPrescribedCone K O C r q hr hLeft.1
    have hCompatible := hLeft.2 K hSmall
    specialize hAtShape (And.intro hCompatible.1 (by
      intro N Xi X Y g f hXi hY hSum hβ G hTensor
      obtain ⟨G₀, hG₀, hpres⟩ := hCompatible.2 N Xi X Y g f hSum hβ
      have pack (B : (∏ᶜ fun j ↦ strictFiber q (Xi j)) ⟶ strictFiber q Y)
          (hB : isTensor q g f B) : IsTensorFunctor q g f B := by
        obtain ⟨P, L, hP, hL, hh⟩ := hB
        have transport {S T : O _⦋0⦌} {e : Edge S T} {J : strictFiber q S ⟶ strictFiber q T}
            (h : induced q e J) : ∃ H, IsEdgeTransport q e J H := by
          obtain ⟨H, h₀, h₁, hq, hc⟩ := h
          exact ⟨H, h₀, h₁, hq, hc⟩
        exact ⟨P, L, fun j ↦ transport (hP j), transport hL, hh⟩
      exact tensorPreservesSections hr hLeft.1.1 hCOp hSum (pack G₀ hG₀) (pack G hTensor) hpres))
    let p' := p ≫ (activeIso (q ≫ r)).hom
    let p₀' := p₀ ≫ (activeIso r).hom
    have hx' : r.app (op ⦋0⦌) (p₀'.app (op ⦋0⦌) (simplicialRightConeVertex K)).val =
        oneObj := by
      change r.app (op ⦋0⦌) ((p₀' ≫ (actSub r).ι).app _ (simplicialRightConeVertex K)) = _
      rw [Category.assoc, activeIso_hom_ι]
      exact hx
    obtain ⟨d, hd, hdq, hcol⟩ :=
      hAtShape p' p₀' (activeSquare (Subcomplex.lift_ι _ _) hp) hx'
    refine ⟨d ≫ (actSub (q ≫ r)).ι, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hd, Category.assoc, activeIso_hom_ι]
      rfl
    · rw [Category.assoc, ← strictActiveMap_ι q r, ← Category.assoc]
      have hdq' : d ≫ strictActiveMap q r = p₀' := hdq
      rw [hdq', Category.assoc, activeIso_hom_ι]
      rfl
    · obtain ⟨G, hTensor, hweak⟩ := hcol
      have hG : IsEnvelopeTensor (q ≫ r) G := by
        obtain ⟨e, he, P, L, hP, hL, h⟩ := hTensor
        refine ⟨e, he, P, L, ?_, ?_, h⟩
        · intro i
          obtain ⟨H, h₀, h₁, hqH, hc⟩ := hP i
          exact ⟨H, h₀, h₁, hqH, hc⟩
        · obtain ⟨H, h₀, h₁, hqH, hc⟩ := hL
          exact ⟨H, h₀, h₁, hqH, hc⟩
      have hW : ∀ z, envelopeWeak (strictActiveMap q r) (d ≫ lift (𝟙 _) (SSet.const z) ≫ G) := hweak
      refine ⟨⟨d ≫ (activeIso (q ≫ r)).inv, ?_⟩, ?_⟩
      · change (d ≫ (activeIso (q ≫ r)).inv) ≫ (pointwiseActive (q ≫ r)).ι = _
        rw [Category.assoc, activeIso_inv_ι]
      intro D g hg
      let : InnerFibration q :=
        ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hLeft.1.1).1
      let z : (actSub (q ≫ r) : SSet.{v}) _⦋0⦌ :=
        ⟨D, vertex_mem_activeSub (q ≫ r) D⟩
      obtain ⟨F, hF⟩ := StrictConcatenation.exists_isConcat hCOp 2
      have hg' : IsOrderedConcatenation (q ≫ r) (d ≫ (actSub (q ≫ r)).ι) z.val g := by
        obtain ⟨H₁, H₂, h₀, h₁, h₂, h₃, hVert⟩ := hg
        refine ⟨H₁, H₂, h₀, h₁, h₂, h₃, fun x M N hx hy ↦ ?_⟩
        have e₁ : pr₁ M N = HigherAlgebra.Monoidal.RelativeTensorFunctor.finProj₁ M N := by
          apply Pointed.Hom.ext
          funext x
          cases x <;> rfl
        have e₂ : pr₂ M N = HigherAlgebra.Monoidal.RelativeTensorFunctor.finProj₂ M N := by
          apply Pointed.Hom.ext
          funext x
          cases x <;> rfl
        have h := hVert x M N hx hy
        change (lift (SSet.const x) (𝟙 _) ≫ H₁) ≫ (q ≫ r) = nerveEdge (pr₁ M N) ∧ _ ∧
          (lift (SSet.const x) (𝟙 _) ≫ H₂) ≫ (q ≫ r) = nerveEdge (pr₂ M N) ∧ _ at h
        rwa [← e₁, ← e₂]
      obtain ⟨gA, hgA, hHom⟩ := orderedConcatenation_homotopic hCOp hF d z hg'
      let v := unaryToActive (q ≫ r)
      have hv : v ≫ (actSub (q ≫ r)).ι = pullback.fst _ _ := unaryToActive_ι _
      have hweakCanonical := weak_of_orderedTensor hCOp hG hW hF z v hv
      have ht : lift d (SSet.const z) = d ≫ lift (𝟙 _) (SSet.const z) := by
        rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [ht, Category.assoc] at hHom
      let : InnerFibration (actSub (q ≫ r)).ι := ActiveFiberComparison.innerFibration_activeSub _
      let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub _
      let : (actSub (q ≫ r) : SSet.{v}).Quasicategory :=
        quasicategory_of_innerFibration (actSub (q ≫ r)).ι
      let : (actSub r : SSet.{v}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
      let : InnerFibration (strictActiveMap q r) := (innerFibration_iff _).2
        (innerFibrations.of_isPullback (ActiveFiberComparison.isPullback_activeSub r q _
          (strictActiveMap_ι q r)) (mem_innerFibrations q))
      have hweakA := (restrictedComparison_of_areHomotopic (strictActiveMap q r) v hHom).1 hweakCanonical
      let gPoint := gA ≫ (activeIso (q ≫ r)).inv
      have hgPoint : gPoint ≫ (pointwiseActive (q ≫ r)).ι = gA ≫ (actSub (q ≫ r)).ι := by
        rw [Category.assoc, activeIso_inv_ι]
      refine ⟨gPoint, hgPoint.trans hgA, ?_⟩
      suffices test : ∀ (qP : (pointwiseActive (q ≫ r) : SSet.{v}) ⟶ (pointwiseActive r : SSet.{v}))
          (vP : strictFiber (q ≫ r) unaryArity ⟶ (pointwiseActive (q ≫ r) : SSet.{v}))
          (hqP : qP ≫ (pointwiseActive r).ι = (pointwiseActive (q ≫ r)).ι ≫ q)
          (hvP : vP ≫ (pointwiseActive (q ≫ r)).ι = pullback.fst _ _),
          let i := simplicialRightConeDiagram.app K
          let comp := simplicialUndercategoryRelativeComparison i gPoint qP
          let projRel := pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ gPoint)
          trivialKanFibrations (pullback.lift
            (pullback.fst (comp ≫ projRel) vP ≫ comp)
            (pullback.snd (comp ≫ projRel) vP)
            (by exact (Category.assoc _ _ _).trans pullback.condition) :
              pullback (comp ≫ projRel) vP ⟶ pullback projRel vP) by
        exact test _ _ (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
      intro qP vP hqP hvP i comp projRel
      have h := (restrictedComparison_subcomplexCongr (pointwiseActive_eq (q ≫ r))
        (pointwiseActive_eq r) q hgPoint hqP (strictActiveMap_ι q r) (hvP.trans hv.symm)).2 hweakA
      exact (weakPullbackLift_iff gPoint qP vP).2 h
  · intro hRight
    have ordered {K : SSet.{v}} (c : simplicialRightCone K ⟶ C) (h : isOperadicColimit q r c) :
        ∃ d : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}),
          d ≫ (actSub (q ≫ r)).ι = c ∧ OrderedColimit r q d := by
      obtain ⟨⟨pAct, hp⟩, hTest⟩ := h
      let d := pAct ≫ (activeIso (q ≫ r)).hom
      have hd : d ≫ (actSub (q ≫ r)).ι = c := by
        rw [Category.assoc, activeIso_hom_ι]
        exact hp
      refine ⟨d, hd, orderedColimit_of_tests hCOp d ?_⟩
      intro z g hg
      obtain ⟨H₁, H₂, h₀, h₁, h₂, h₃, hVert⟩ := hg
      have e₁ (M N : FinitePointed.{v}) :
          pr₁ M N = HigherAlgebra.Monoidal.RelativeTensorFunctor.finProj₁ M N := by
        apply Pointed.Hom.ext
        funext x
        cases x <;> rfl
      have e₂ (M N : FinitePointed.{v}) :
          pr₂ M N = HigherAlgebra.Monoidal.RelativeTensorFunctor.finProj₂ M N := by
        apply Pointed.Hom.ext
        funext x
        cases x <;> rfl
      have hg : isConcatDiagram (q ≫ r) c z g := by
        refine ⟨H₁, H₂, h₀, h₁.trans hd, h₂, h₃, fun x M N hx hy ↦ ?_⟩
        rw [← hd] at hx
        have hh := hVert x M N hx hy
        change (lift (SSet.const x) (𝟙 _) ≫ H₁) ≫ (q ≫ r) = nerveEdge (pr₁ M N) ∧ _ ∧
          (lift (SSet.const x) (𝟙 _) ≫ H₂) ≫ (q ≫ r) = nerveEdge (pr₂ M N) ∧ _
        rw [e₁, e₂]
        exact hh
      obtain ⟨gP, hgP, hWeak⟩ := hTest z g hg
      let gA := gP ≫ (activeIso (q ≫ r)).hom
      have hgA : gA ≫ (actSub (q ≫ r)).ι = gP ≫ (pointwiseActive (q ≫ r)).ι := by
        rw [Category.assoc, activeIso_hom_ι]
      refine ⟨gA, hgA.trans hgP, ?_⟩
      suffices test : ∀ (qP : (pointwiseActive (q ≫ r) : SSet.{v}) ⟶ (pointwiseActive r : SSet.{v}))
          (vP : strictFiber (q ≫ r) unaryArity ⟶ (pointwiseActive (q ≫ r) : SSet.{v}))
          (hqP : qP ≫ (pointwiseActive r).ι = (pointwiseActive (q ≫ r)).ι ≫ q)
          (hvP : vP ≫ (pointwiseActive (q ≫ r)).ι = pullback.fst _ _),
          let i := simplicialRightConeDiagram.app K
          let comp := simplicialUndercategoryRelativeComparison i gP qP
          let projRel := pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ gP)
          trivialKanFibrations (pullback.lift
            (pullback.fst (comp ≫ projRel) vP ≫ comp)
            (pullback.snd (comp ≫ projRel) vP)
            (by exact (Category.assoc _ _ _).trans pullback.condition) :
              pullback (comp ≫ projRel) vP ⟶ pullback projRel vP) →
          OrderedWeak r q gA by
        exact test _ _ (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _) hWeak
      intro qP vP hqP hvP i comp projRel ht
      have ht' := (weakPullbackLift_iff gP qP vP).1 ht
      exact (restrictedComparison_subcomplexCongr (pointwiseActive_eq (q ≫ r))
        (pointwiseActive_eq r) q hgA.symm hqP (strictActiveMap_ι q r)
        (hvP.trans (unaryToActive_ι _).symm)).1 ht'
    have hPoint : HasUnaryPointLifts q r := by
      intro x y e M f he hf
      have hSmall : IsKappaSmall (Δ[0] : SSet.{v}) κ :=
        ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (Δ[0] : SSet.{v})).2
          inferInstance).of_le hκ.aleph0_le
      obtain ⟨z, c, hz, hc, hOp⟩ :=
        liftUnaryPoint q r (isOperadicColimit q r) (hRight _ hSmall) x e he hf
      obtain ⟨d, hd, hCol⟩ := ordered _ hOp
      refine ⟨z, c, hc, pointConeIso.inv ≫ d, ?_, ?_⟩
      · rw [Category.assoc, hd, Iso.inv_hom_id_assoc]
      · rw [Iso.hom_inv_id_assoc]
        exact hCol
    have hco := isCocartesianFibration_of_active_lifts hr hCOp hf (liftActiveEdge hr hCOp hf hPoint)
    let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
      (show IsOperadFibration (q ≫ r) r q from hf).2
    refine ⟨⟨hco, hCOp⟩, fun K hK ↦ ?_⟩
    have fiberCone (X : O _⦋0⦌) (hX : r.app (op ⦋0⦌) X = unaryArity) (d : K ⟶ strictFiber q X) :
        ∃ c : simplicialRightCone K ⟶ strictFiber q X, simplicialRightConeDiagram.app K ≫ c = d ∧
          IsColimitDiagram c ∧ OrderedColimit r q (c ≫ strictFiberToActive q r X) := by
      obtain ⟨c, hc, hOp⟩ := liftConstantFiberCone q r X hX (isOperadicColimit q r) (hRight K hK) d
      obtain ⟨cA, hcA, hOrdered⟩ := ordered _ hOp
      have e : cA = c ≫ strictFiberToActive q r X := by
        apply (cancel_mono (actSub (q ≫ r)).ι).1
        rw [hcA, Category.assoc]
        unfold strictFiberToActive
        rw [Subcomplex.lift_ι]
      exact ⟨c, hc, fiberColimit_of_orderedColimit hr hCOp hf hco hX c cA hcA hOrdered,
        e ▸ hOrdered⟩
    refine ⟨fun X hX d ↦ ?_, fun N Xi X Y g f hg hf₀ ↦ ?_⟩
    · obtain ⟨c, hc, hcol, _⟩ := fiberCone X hX d
      exact ⟨c, hc, hcol⟩
    · have hg' : IsDirectSum r Xi X g := hg
      have hFold : EdgeOver r f (FinitePointed.allToOne N) := by
        have e : β N = FinitePointed.allToOne N := by
          apply Pointed.Hom.ext
          funext a
          cases a <;> rfl
        exact hf₀.trans (congrArg ComposableArrows.mk₁ e)
      obtain ⟨G, hG⟩ := IsInfinityOperad.exists_isTensorFunctor
        (show IsInfinityOperad r from hr) hco hCOp hg' f
      refine ⟨G, (HigherAlgebra.Operad.isTensorFunctor_iff).1 hG, ?_⟩
      intro i x c hc
      let : (strictFiber q (Xi i)).Quasicategory := quasicategory_strictFiber (Xi i)
      obtain ⟨b, hb, hcol, hOrdered⟩ := fiberCone (Xi i) (hg'.2 i).1.target (simplicialRightConeDiagram.app K ≫ c)
      have e : AreHomotopic b c := HigherToposTheory.IsColimitDiagram.areHomotopic hcol hc (by
        rw [hb]
        exact AreHomotopic.refl _)
      have hOrdered' := orderedColimit_of_areHomotopic (e.comp_right (strictFiberToActive q r (Xi i))) hOrdered
      rw [← Category.assoc c]
      apply preservesColimit_single_coordinate hr hCOp hco hf hg' hFold hG i x c hOrdered'
        (c ≫ localSlice i x)
      · change (c ≫ Pi.lift _) ≫ Pi.π _ i = _
        rw [Category.assoc, Pi.lift_comp_π, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
      · intro j hj
        change (c ≫ Pi.lift _) ≫ Pi.π _ j = _
        rw [Category.assoc, Pi.lift_comp_π, dite_eq_right hj, SSet.comp_const]

end

end HABook
