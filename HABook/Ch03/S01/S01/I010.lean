module

public import HASpec.Ch03.S01.S01.I010
import all HABook.Ch03.S01.S01.I008
import HABook.Ch03.S01.S01.I012
import all HABook.Ch03.S01.S01.I002
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryCartesian
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Quasicategory.CocartesianCone
import HigherAlgebra.Limits.SquareDiagonal
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherAlgebra.FinitePointed.DisjointMaps
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherAlgebra.Nerve.ReflectionHomotopy
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits
import all HigherAlgebra.FinitePointed.SmashLaws
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherAlgebra.Operad.OperadFibrationCriterion
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.RelativeUndercategories
import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
import all HigherToposTheory.Chapter2.RelativeCones
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalKanComplex
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.ContravariantModelStructure
import all HABook.Ch03.S01.S01.I015
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.PiProd
import Mathlib.Data.Fintype.Option

/-!
Higher Algebra, Proposition 3.1.1.10, pp. 322–324.

For each unary test arrow, retain the inputs that map to the non-basepoint.
The projection onto those factors is cofinal. Compare the prescribed cone
with the retained cone by an inert cylinder, keeping the target fixed.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct whiskerLeft_fst)
open HigherAlgebra (FinitePointed)
open HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse leftFibrations
  mono_rightConeInclusion)
open scoped Simplicial

universe u

namespace HABook

-- The target of the comparison projects to the tip of the underlying cocone in C.
private noncomputable abbrev unaryTargetInclusion {K C O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (c : simplicialRightCone K ⟶ C) :=
  let i := simplicialRightConeDiagram.app K
  let t : relativeSimplicialUndercategory i c q ⟶ FinitePointed.nerve.{u} :=
    relativeSimplicialUndercategoryProjection i c q ≫ q ≫ r
  let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  pullback.fst t one

private noncomputable abbrev unaryComparison {K C O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (c : simplicialRightCone K ⟶ C) :=
  pullback.snd (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) c q)
    (unaryTargetInclusion r q c)

private theorem unaryComparison_trivialKanFibration_of_contractibleFibers {K C O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (c : simplicialRightCone K ⟶ C)
    (hf : ∀ t : (Δ[0] : SSet.{u}) ⟶ _, HasSimplicialHomotopyInverse
      (terminal.from (pullback (unaryComparison r q c) t))) :
    trivialKanFibrations (unaryComparison r q c) := by
  have : Mono (simplicialRightConeDiagram.app K) := mono_rightConeInclusion K
  have hLeft := isLeftFibration_simplicialUndercategoryRelativeComparison
    (simplicialRightConeDiagram.app K) c q
  apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _ ?_ hf
  exact (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isLeftFibration_iff_leftFibrations _).1 hLeft))

private theorem isCofinal_productFst {X Y : SSet.{u}} (hY : IsWeaklyContractible Y) :
    IsCofinal (fst X Y) := by
  let t := stdSimplex.isTerminalObj₀.from Y
  have ht := (isCofinal_terminal_iff_isWeaklyContractible Y).2 hY
  have : IsIso (fst X (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct X (Δ[0] : SSet.{u})⟩
  have heq : (X ◁ t) ≫ fst X (Δ[0] : SSet.{u}) = fst X Y := whiskerLeft_fst _ _
  rw [← heq]
  exact (ht.whiskerLeft X).comp (isCofinal_of_isIso _)

private theorem isWeaklyContractible_finiteProduct {I : Type} [Finite I]
    (K : I → SSet.{u}) (h : ∀ i, IsWeaklyContractible (K i)) :
    IsWeaklyContractible (∏ᶜ K) := by
  refine Finite.induction_empty_option
    (P := fun J ↦ ∀ L : J → SSet.{u}, (∀ j, IsWeaklyContractible (L j)) →
      IsWeaklyContractible (∏ᶜ L)) ?_ ?_ ?_ I K h
  · intro J J' e ih L hL
    exact (isWeaklyContractible_iff_of_iso (Pi.reindex e L)).1
      (ih (L ∘ e) fun j ↦ hL (e j))
  · intro L _
    let t : IsTerminal (∏ᶜ L) := IsTerminal.ofUniqueHom
      (fun _ ↦ Pi.lift (fun i ↦ i.elim))
      (fun _ m ↦ Pi.hom_ext _ _ fun i ↦ i.elim)
    have : IsIso (stdSimplex.isTerminalObj₀.from (∏ᶜ L)) :=
      isIso_of_isTerminal t stdSimplex.isTerminalObj₀ _
    exact (isCofinal_terminal_iff_isWeaklyContractible _).1 (isCofinal_of_isIso _)
  · intro J _ ih L hL
    let X := ∏ᶜ fun j : J ↦ L (some j)
    let Y := L none
    let f : (∏ᶜ L) ⟶ X := Pi.lift (fun j : J ↦ Pi.π L (some j))
    let g : (∏ᶜ L) ⟶ Y := Pi.π L none
    let fan := BinaryFan.mk f g
    have hFan : IsLimit fan := BinaryFan.isLimitMk
      (fun s ↦ Pi.lift fun i ↦ match i with
        | none => s.snd
        | some j => s.fst ≫ Pi.π (fun j : J ↦ L (some j)) j)
      (fun s ↦ Pi.hom_ext _ _ fun j ↦ by simp [f])
      (fun s ↦ by simp [g])
      (fun s m hm₁ hm₂ ↦ Pi.hom_ext _ _ fun i ↦ by
        cases i with
        | none => simpa [fan, g] using hm₂
        | some j =>
            have hj := congrArg (fun k : s.pt ⟶ X ↦ k ≫ Pi.π _ j) hm₁
            simpa [fan, f, Category.assoc] using hj)
    let hTensor := tensorProductIsBinaryProduct X Y
    let e := hFan.conePointUniqueUpToIso hTensor
    have hef : e.hom ≫ fst X Y = f :=
      hFan.conePointUniqueUpToIso_hom_comp hTensor ⟨WalkingPair.left⟩
    have hfst : IsCofinal f := hef ▸
      (isCofinal_of_isIso e.hom).comp (isCofinal_productFst (hL none))
    have ht := (isCofinal_terminal_iff_isWeaklyContractible X).2
      (ih (fun j ↦ L (some j)) fun j ↦ hL (some j))
    exact (isCofinal_terminal_iff_isWeaklyContractible _).1
      ((stdSimplex.isTerminalObj₀.hom_ext _ _ : _ = stdSimplex.isTerminalObj₀.from (∏ᶜ L)) ▸
      hfst.comp ht)

-- The projection in the last paragraph of the proof discards precisely the factors
-- sent to the basepoint by the map to the unary target.
private theorem isCofinal_retainFactors {n : ℕ} (K : Fin n → SSet.{u}) (P : Fin n → Prop)
    (h : ∀ i, ¬ P i → IsWeaklyContractible (K i)) :
    IsCofinal (Pi.map' (f := K) (g := fun i : {i // P i} ↦ K i.val)
      Subtype.val (fun _ ↦ 𝟙 _)) := by
  classical
  let X := ∏ᶜ fun i : {i // P i} ↦ K i.val
  let Y := ∏ᶜ fun i : {i // ¬ P i} ↦ K i.val
  let hSplit := Pi.binaryFanOfPropIsLimit K P
  let hTensor := tensorProductIsBinaryProduct X Y
  let e := hSplit.conePointUniqueUpToIso hTensor
  have he : e.hom ≫ fst X Y =
      Pi.map' (f := K) (g := fun i : {i // P i} ↦ K i.val) Subtype.val (fun _ ↦ 𝟙 _) :=
    hSplit.conePointUniqueUpToIso_hom_comp hTensor ⟨WalkingPair.left⟩
  rw [← he]
  exact (isCofinal_of_isIso e.hom).comp
    (isCofinal_productFst (isWeaklyContractible_finiteProduct _ fun i ↦ h i.val i.property))

-- For a unary test arrow α the inert leg enumerates exactly the surviving
-- inputs. This also identifies the empty subfamily when α is constant.
private theorem unaryRetainedFactors {n : ℕ}
    (α : FinitePointed.obj n ⟶ FinitePointed.obj.{u} 1) :
    ∃ (M : FinitePointed.{u}) (p : FinitePointed.obj n ⟶ M) (a : M ⟶ FinitePointed.obj 1)
      (e : Fin M.arity ≃ {i : Fin n // α.toFun (some ⟨i⟩) ≠ none}),
      FinitePointed.IsInert p ∧ a.toFun ⁻¹' {none} = {none} ∧ p ≫ a = α ∧
        ∀ j, p.toFun (some ⟨(e j).val⟩) = some ⟨j⟩ := by
  obtain ⟨M, p, a, hp, ha, hpa⟩ :=
    FinitePointed.inert_active_factorization_system.1 _ _ α
  obtain ⟨g, hg⟩ := (FinitePointed.active_iff_exists M _ a).1 ha
  let S := {i : Fin n // α.toFun (some ⟨i⟩) ≠ none}
  have hs (j : Fin M.arity) : ∃ i : S, p.toFun (some ⟨i.val⟩) = some ⟨j⟩ := by
    obtain ⟨x, hx, _⟩ := hp ⟨j⟩
    cases x with
    | none => exact absurd (p.map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some x =>
      refine ⟨⟨x.down, ?_⟩, hx⟩
      rw [← hpa]
      change a.toFun (p.toFun (some x)) ≠ none
      rw [hx, hg]
      exact Option.some_ne_none _
  choose r hr using hs
  have bij : Function.Bijective r := by
    constructor
    · intro j k hjk
      have h := hr j
      rw [hjk, hr] at h
      exact congrArg ULift.down (Option.some.inj h.symm)
    · intro i
      cases hi : p.toFun (some ⟨i.val⟩) with
      | none =>
        apply False.elim
        apply i.property
        refine (congrArg (fun f : FinitePointed.obj n ⟶ FinitePointed.obj.{u} 1 ↦
          f.toFun (some ⟨i.val⟩)) hpa.symm).trans ?_
        change a.toFun (p.toFun (some ⟨i.val⟩)) = none
        rw [hi]
        exact a.map_point
      | some j =>
        refine ⟨j.down, Subtype.ext ?_⟩
        exact congrArg ULift.down (Option.some.inj ((hp j).unique (hr j.down) hi))
  exact ⟨M, p, a, Equiv.ofBijective r bij, hp, ha, hpa, hr⟩

-- The smaller concatenation is indexed by Fin m, whereas the unary arrow selects
-- a subtype of Fin n. The following restriction is independent of its enumeration.
set_option backward.isDefEq.respectTransparency false in
private theorem retainedConeRestriction {n m : ℕ} (K : Fin n → SSet.{u})
    (P : Fin n → Prop) (e : Fin m ≃ {i // P i})
    (h : ∀ i, ¬ P i → IsWeaklyContractible (K i))
    {A : SSet.{u}} (c : ∀ i, simplicialRightCone (K i) ⟶ A) :
    ∃ d : (∏ᶜ K) ⟶ ∏ᶜ (fun k ↦ K (e k).val), IsCofinal d ∧
      simplicialRightConeFunctor.map d ≫ Pi.lift (fun j : Fin m ↦
        simplicialRightConeFunctor.map (Pi.π (fun k ↦ K (e k).val) j) ≫ c (e j).val) =
      Pi.lift (fun j : Fin m ↦
        simplicialRightConeFunctor.map (Pi.π K (e j).val) ≫ c (e j).val) := by
  let L := fun i : {i // P i} ↦ K i.val
  let d := Pi.map' (f := K) (g := L) Subtype.val (fun _ ↦ 𝟙 _) ≫ (Pi.reindex e L).inv
  have hd : IsCofinal d := (isCofinal_retainFactors K P h).comp (isCofinal_of_isIso _)
  let b := Pi.lift (fun j : Fin m ↦
    simplicialRightConeFunctor.map (Pi.π (L ∘ e) j) ≫ c (e j).val)
  have hb : simplicialRightConeFunctor.map d ≫ b = Pi.lift (fun j : Fin m ↦
      simplicialRightConeFunctor.map (Pi.π K (e j).val) ≫ c (e j).val) := by
    apply Pi.hom_ext
    intro j
    simp only [b, Category.assoc, Pi.lift_comp_π]
    rw [← Category.assoc, ← Functor.map_comp]
    simp [d]
  exact ⟨d, hd, hb⟩

-- Read the test arrow from the O-component of a relative cocone, restricting
-- its diagram to the apex before projecting to the finite pointed nerve.
open HigherToposTheory.NerveSimplices in
set_option backward.isDefEq.respectTransparency false in
private theorem unaryTestArrow {K C O : SSet.{u}} {n : ℕ}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (c : simplicialRightCone K ⟶ C)
    (hc : simplicialRightConePoint.app K ≫ c ≫ q ≫ r = point (FinitePointed.obj n))
    (t : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory
      (simplicialRightConeDiagram.app K) c q)
    (ht : t ≫ relativeSimplicialUndercategoryProjection (simplicialRightConeDiagram.app K) c q ≫
      q ≫ r = point (FinitePointed.obj 1)) :
    let v := simplicialRightConePoint.app K
    let b := t ≫ pullback.snd _ _ ≫ simplicialUndercategoryChange (r := v ≫ (c ≫ q) ≫ r) (c ≫ q) v r rfl
    ∃ α : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1,
      (simplicialUndercategoryHomEquiv (v ≫ (c ≫ q) ≫ r) Δ[0] b).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge α := by
  intro v b
  let i : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let w := simplicialUndercategoryHomEquiv (v ≫ (c ≫ q) ≫ r) Δ[0] b
  have hproj : (pullback.snd _ _ : relativeSimplicialUndercategory i c q ⟶ _) ≫
      simplicialUndercategoryProjection (c ≫ q) =
      relativeSimplicialUndercategoryProjection i c q ≫ q := by
    have h := congrArg (fun k : relativeSimplicialUndercategory i c q ⟶
        simplicialUndercategory (i ≫ c ≫ q) ↦ k ≫ simplicialUndercategoryProjection _)
      (pullback.condition (f := simplicialUndercategoryChange (r := i ≫ c ≫ q)
        (i ≫ c) (𝟙 K) q (by simp)) (g := simplicialUndercategoryChange
        (r := i ≫ c ≫ q) (c ≫ q) i (𝟙 O) (by simp)))
    simp only [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id] at h
    unfold relativeSimplicialUndercategoryProjection
    rw [Category.assoc]
    exact h.symm
  have hl : simplicialJoinInl Δ[0] Δ[0] ≫ w.val = point (FinitePointed.obj n) := by
    exact w.property.trans ((congrArg (v ≫ ·) (Category.assoc c q r)).trans hc)
  have hr : simplicialJoinInr Δ[0] Δ[0] ≫ w.val = point (FinitePointed.obj 1) := by
    refine (simplicialUndercategoryProjection_homEquiv _ b).symm.trans ?_
    simp only [b, Category.assoc, simplicialUndercategoryChange_projection]
    rw [← Category.assoc (pullback.snd _ _)]
    exact (congrArg (fun z ↦ t ≫ z ≫ r) hproj).trans
      ((congrArg (t ≫ ·) (Category.assoc _ q r)).trans ht)
  obtain ⟨X, Y, α, he⟩ := edge_exists ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ w.val)
  have hw : (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge α = w.val := by rw [he, Iso.hom_inv_id_assoc]
  have hx : X = FinitePointed.obj n := by
    apply point_injective
    rw [← edge_source α, ← hl, ← hw, ← Category.assoc]
    exact congrArg (· ≫ edge α)
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
  have hy : Y = FinitePointed.obj 1 := by
    apply point_injective
    rw [← edge_target α, ← hr, ← hw, ← Category.assoc]
    exact congrArg (· ≫ edge α)
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
  subst X Y
  exact ⟨α, hw.symm⟩

-- The strict base equation for F evaluates at the apex to the sum of n
-- unary arities. No identification of concatenation functors is needed.
open HigherToposTheory.NerveSimplices Opposite in
set_option backward.isDefEq.respectTransparency false in
private theorem concatenationApex {n : ℕ} {A : SSet.{u}} (p : A ⟶ FinitePointed.nerve.{u})
    (K : Fin n → SSet.{u}) (c : ∀ i, simplicialRightCone (K i) ⟶ A)
    (hc : ∀ i, (c i ≫ p).app (op ⦋0⦌) (simplicialRightConeVertex (K i)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    (F : (∏ᶜ fun _ : Fin n ↦ A) ⟶ A)
    (β : (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⟶ FinitePointed.nerve.{u})
    (hF : F ≫ p = Limits.Pi.map (fun _ : Fin n ↦ p) ≫ β)
    (hβ : ∀ x, β.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj
      (∑ i : Fin n, (((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app
        (op ⦋0⦌) x).obj 0).arity))) :
    simplicialRightConePoint.app (∏ᶜ K) ≫ Pi.lift (fun i : Fin n ↦
      simplicialRightConeFunctor.map (Pi.π K i) ≫ c i) ≫ F ≫ p = point (FinitePointed.obj n) := by
  let a := Pi.lift (fun i : Fin n ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ c i)
  let b := Limits.Pi.map (fun _ : Fin n ↦ p)
  let x := (a ≫ b).app (op ⦋0⦌) (simplicialRightConeVertex (∏ᶜ K))
  have hx (i : Fin n) : (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    change ((a ≫ b) ≫ Pi.π _ i).app (op ⦋0⦌) (simplicialRightConeVertex (∏ᶜ K)) = _
    rw [Category.assoc, show b ≫ Pi.π _ i = Pi.π _ i ≫ p from Limits.Pi.map_π _ _,
      ← Category.assoc, show a ≫ Pi.π _ i = _ from Pi.lift_comp_π _ i, Category.assoc]
    change (c i ≫ p).app (op ⦋0⦌) ((simplicialRightConeFunctor.map (Pi.π K i)).app
      (op ⦋0⦌) (simplicialRightConeVertex (∏ᶜ K))) = _
    rw [simplicialRightConeVertex_map, hc]
  rw [hF]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change β.app (op ⦋0⦌) x = SSet.yonedaEquiv
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (FinitePointed.obj n)))
  rw [Equiv.apply_symm_apply, hβ]
  simp only [hx]
  change ComposableArrows.mk₀ (FinitePointed.obj.{u} (∑ _ : Fin n, 1)) = _
  simp

-- Every strict fiber is tested at the subset selected by its own base arrow.
-- The remaining comparison must therefore use this particular inert leg.
open HigherToposTheory.NerveSimplices in
set_option backward.isDefEq.respectTransparency false in
private theorem unaryComparison_of_retainedFibers {K C O : SSet.{u}} {n : ℕ}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (c : simplicialRightCone K ⟶ C)
    (hc : simplicialRightConePoint.app K ≫ c ≫ q ≫ r = point (FinitePointed.obj n))
    (hf : ∀ t : (Δ[0] : SSet.{u}) ⟶ _,
      let v := simplicialRightConePoint.app K
      let b := (t ≫ unaryTargetInclusion r q c) ≫ pullback.snd _ _ ≫
        simplicialUndercategoryChange (r := v ≫ (c ≫ q) ≫ r) (c ≫ q) v r rfl
      ∀ α : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1,
        (simplicialUndercategoryHomEquiv (v ≫ (c ≫ q) ≫ r) Δ[0] b).val =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge α →
        ∀ (M : FinitePointed.{u}) (p : FinitePointed.obj n ⟶ M) (a : M ⟶ FinitePointed.obj 1)
          (e : Fin M.arity ≃ {i : Fin n // α.toFun (some ⟨i⟩) ≠ none}),
          FinitePointed.IsInert p → a.toFun ⁻¹' {none} = {none} → p ≫ a = α →
          (∀ j, p.toFun (some ⟨(e j).val⟩) = some ⟨j⟩) →
          HasSimplicialHomotopyInverse (terminal.from (pullback (unaryComparison r q c) t))) :
    trivialKanFibrations (unaryComparison r q c) := by
  apply unaryComparison_trivialKanFibration_of_contractibleFibers
  intro t
  have ht : (t ≫ unaryTargetInclusion r q c) ≫ relativeSimplicialUndercategoryProjection
      (simplicialRightConeDiagram.app K) c q ≫ q ≫ r = point (FinitePointed.obj 1) := by
    unfold unaryTargetInclusion
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := FinitePointed.nerve.{u}) (n := ⦋0⦌))
      (ComposableArrows.mk₀ (FinitePointed.obj 1))).symm
  obtain ⟨α, hα⟩ := unaryTestArrow r q c hc _ ht
  obtain ⟨M, p, a, e, hp, ha, he, hj⟩ := unaryRetainedFactors α
  exact hf t α hα M p a e hp ha he hj

private noncomputable abbrev activeTargetMap {X Y V W K : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q)
    (c : simplicialRightCone K ⟶ X) :=
  let i := simplicialRightConeDiagram.app K
  pullback.lift (restrictTargets v i c) (postTargets m hm c) (targets_square m hm i c)

-- Use the active pullback of q, with the same unary vertices and the same
-- comparison map as in the definition of a weak operadic colimit.
private theorem activeConeTest_cofinal {C O CV OV K L : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (A : C.Subcomplex) (B : O.Subcomplex) (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : CV ⟶ (A : SSet.{u})) (w : OV ⟶ (B : SSet.{u})) (m : CV ⟶ OV)
    (hm : m ≫ w = v ≫ qA) {a : K ⟶ L} (ha : IsCofinal a)
    (d : simplicialRightCone L ⟶ (A : SSet.{u})) :
    trivialKanFibrations (activeTargetMap m hm d) →
      trivialKanFibrations (activeTargetMap m hm (simplicialRightConeFunctor.map a ≫ d)) := by
  subst A B
  let : InnerFibration (activeSub (q ≫ r)).ι := innerFibration_activeSub _
  let : InnerFibration (activeSub r).ι := innerFibration_activeSub _
  let : ((activeSub (q ≫ r) : C.Subcomplex) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSub (q ≫ r)).ι
  let : ((activeSub r : O.Subcomplex) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSub r).ι
  let : InnerFibration qA := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_activeSub r q qA hqA) (mem_innerFibrations q))
  have restrict {U V : SSet.{u}} {f : U ⟶ V} (hf : IsRightAnodyne f)
      (b : simplicialRightCone V ⟶ (activeSub (q ≫ r) : SSet.{u})) :
      trivialKanFibrations (activeTargetMap m hm b) ↔
        trivialKanFibrations (activeTargetMap m hm (simplicialRightConeFunctor.map f ≫ b)) := by
    let : Mono f := mono_of_isRightAnodyne hf
    exact cofinalConeRestrict qA v w m hm f (isCofinal_of_isRightAnodyne hf) b
  -- The projection need not be mono. Factor it and reflect along a
  -- right-anodyne section of the trivial Kan fibration.
  obtain ⟨M, i, g, hi, hg, rfl⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations a).1 ha
  obtain ⟨s, hs, hsa⟩ := exists_isRightAnodyne_section hg
  have reflect := restrict hsa (simplicialRightConeFunctor.map g ≫ d)
  have section_eq : simplicialRightConeFunctor.map s ≫ simplicialRightConeFunctor.map g ≫ d = d := by
    rw [← Category.assoc, ← Functor.map_comp, hs, simplicialRightConeFunctor.map_id, Category.id_comp]
  rw [section_eq] at reflect
  rw [Functor.map_comp, Category.assoc (simplicialRightConeFunctor.map i)]
  exact fun h ↦ (restrict hi _).mp (reflect.mpr h)

-- The small product indexes p′. The fiber needed in the inert comparison
-- lies over p′′ on the original product, with the same choice of F.
set_option backward.isDefEq.respectTransparency false in
private theorem retainedActiveComparison {C O CV OV : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (A : C.Subcomplex) (B : O.Subcomplex) (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : CV ⟶ (A : SSet.{u})) (w : OV ⟶ (B : SSet.{u})) (m : CV ⟶ OV)
    (hm : m ≫ w = v ≫ qA) {n k : ℕ} (K : Fin n → SSet.{u})
    (P : Fin n → Prop) (e : Fin k ≃ {i // P i})
    (h : ∀ i, ¬ P i → IsWeaklyContractible (K i))
    (c : ∀ i, simplicialRightCone (K i) ⟶ (A : SSet.{u}))
    (F : (∏ᶜ fun _ : Fin k ↦ (A : SSet.{u})) ⟶ (A : SSet.{u})) :
    let L := fun j ↦ K (e j).val
    let d := Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π L j) ≫ c (e j).val) ≫ F
    let b := Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π K (e j).val) ≫ c (e j).val) ≫ F
    trivialKanFibrations (activeTargetMap m hm d) →
      trivialKanFibrations (activeTargetMap m hm b) := by
  intro L d b hd
  obtain ⟨a, ha, he⟩ := retainedConeRestriction K P e h c
  have eq : simplicialRightConeFunctor.map a ≫ d = b :=
    (Category.assoc _ _ F).symm.trans (congrArg (· ≫ F) he)
  rw [← eq]
  exact activeConeTest_cofinal r q A B hA hB qA hqA v w m hm ha d hd

open CartesianMonoidalCategory (lift)
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Operad.StrictConcatenation MonoidalClosed Opposite
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)

open HigherAlgebra.Operad.SmashPattern (shape)

private def overBlockCone {D : SSet.{u}} {n m : ℕ}
    (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) (e : Fin m → Fin n)
    (s : shape (ULift.{u} (Fin m)) ⟶ (ihom D).obj FinitePointed.nerve.{u}) : Prop :=
  simplicialLeftConePoint.app _ ≫ s =
    SSet.const (functionSpaceVertexEquiv D _ (Pi.lift b ≫ finConcatNerve n)) ∧
  ∀ j : ULift.{u} (Fin m),
    discreteConeLeg j ≫ s = curry ((Pi.lift b ▷ Δ[1]) ≫ finProjNerve n (e j.down))

-- Select the original coCartesian legs without changing their common source.
set_option backward.isDefEq.respectTransparency false in
private theorem blockCone {D C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} {n : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) (b : Fin n → (D ⟶ (actSub p : SSet.{u})))
    {m : ℕ} (e : Fin m → Fin n) :
    ∃ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin m)))) ⟶ (ihom D).obj C,
      simplicialLeftConePoint.app _ ≫ c =
        SSet.const (functionSpaceVertexEquiv D C (Pi.lift b ≫ F ≫ (actSub p).ι)) ∧
      overBlockCone (fun i ↦ b i ≫ (actSub p).ι ≫ p) e (c ≫ (ihom D).map p) ∧
      ∀ j : ULift.{u} (Fin m),
        discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ c =
          SSet.const (functionSpaceVertexEquiv D C (b (e j.down) ≫ (actSub p).ι)) ∧
        ∀ d : D _⦋0⦌,
          let π := Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p)
          let x := (Pi.lift b ≫ π).app (op ⦋0⦌) d
          let M := fun i ↦ ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app _ x).obj 0
          let g := discreteConeLeg j ≫ c ≫ evalAtVertex d C
          g ≫ p = nerveEdge (orderedBlockProjection M (e j.down)) ∧ IsCocartesianEdge p g := by
  choose H h₀ h₁ hb hc using hF.2
  let f := Pi.lift b
  let E (j : ULift.{u} (Fin m)) := (f ▷ Δ[1]) ≫ H (e j.down)
  have endpoint (a : Fin 2) (j : ULift.{u} (Fin m)) :
      stdSimplex.δ a ≫ curry (E j) = SSet.const (functionSpaceVertexEquiv D C
        ((if a = 1 then ι₀ else ι₁) ≫ E j)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertexEquiv,
      ← Category.assoc (fst D Δ[0])]
    apply congrArg (· ≫ E j)
    fin_cases a <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have src (j : ULift.{u} (Fin m)) : stdSimplex.δ 1 ≫ curry (E j) =
      SSet.const (functionSpaceVertexEquiv D C (f ≫ F ≫ (actSub p).ι)) := by
    rw [endpoint, ite_eq_left rfl, show ι₀ ≫ E j = f ≫ F ≫ (actSub p).ι from
      (Category.assoc f ι₀ (H (e j.down))).trans (congrArg (f ≫ ·) (h₀ _))]
  obtain ⟨c, hpt, hleg⟩ := (existsUnique_discreteCone _ _ src).exists
  refine ⟨c, hpt, ?_, fun j ↦ ⟨?_, fun d ↦ ?_⟩⟩
  · have hπ : f ≫ Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) =
        Pi.lift (fun i ↦ b i ≫ (actSub p).ι ≫ p) := by
      apply Pi.hom_ext
      intro j
      simp only [f, Category.assoc, Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    constructor
    · apply uncurry_injective
      rw [← Category.assoc, hpt, uncurry_natural_right, uncurry_const_functionSpaceVertexEquiv,
        uncurry_const_functionSpaceVertexEquiv, Category.assoc, Category.assoc, Category.assoc,
        hF.1, ← Category.assoc f, hπ]
    · intro j
      rw [← Category.assoc, hleg, ← curry_natural_right]
      unfold E
      rw [Category.assoc, hb, tensorHom_id, ← comp_whiskerRight_assoc, hπ]
  · erw [← Category.assoc, ← δ_zero_discreteConeLeg j, Category.assoc, hleg, endpoint,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    have h : ι₁ ≫ E j = b (e j.down) ≫ (actSub p).ι := by
      change (f ≫ ι₁) ≫ H _ = _
      rw [Category.assoc, h₁, ← Category.assoc, show f ≫ Pi.π _ (e j.down) = b (e j.down) from Pi.lift_comp_π b _]
    rw [h]
  · dsimp only
    rw [← Category.assoc, hleg, comp_evalAtVertex, uncurry_curry]
    let x := f.app (op ⦋0⦌) d
    have h : lift (SSet.const d) (𝟙 _) ≫ E j =
        lift (SSet.const x) (𝟙 _) ≫ H (e j.down) := by
      unfold E
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rw [h]
    refine ⟨?_, hc _ x⟩
    rw [Category.assoc, hb, ← Category.assoc, tensorHom_id, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    exact finProjNerve_slice _ _

open HigherAlgebra.Operad.SmashPattern (SpecifiedCone shape)

private theorem blockLimit {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {J : Type u} (c : shape J ⟶ C) (hs : SpecifiedCone (c ≫ p))
    (hc : ∀ j, IsCocartesianEdge p (discreteConeLeg j ≫ c)) :
    IsRelativeLimitDiagram p c := by
  obtain ⟨M, N, f, ⟨hi, α, hα⟩, hpt, hleg⟩ := hs
  let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)
  have hx : p.app _ x = ComposableArrows.mk₀ M := by
    unfold x
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hpt]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  have h (j : J) : (discreteConeLeg j ≫ c) ≫ p = nerveEdge (f j) :=
    (Category.assoc _ _ _).trans (hleg j)
  exact Operad.isRelativeLimitDiagram_of_isInertEdge (g := f) hp.1 hp.2.1 α hα hx
    ((Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero x))
    (fun j ↦ ⟨⟨_, _, _, h j, hi j⟩, hc j⟩) h

-- The two triangles of each projection square detect the coCartesian apex
-- edge. This also works with no legs, by the empty relative product.
private theorem inertBlockTip {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {J : Type u} (P : shape J ⊗ Δ[1] ⟶ C)
    (hfixed : (simplicialLeftConeDiagram.app _ ▷ Δ[1]) ≫ P =
      fst _ _ ≫ simplicialLeftConeDiagram.app _ ≫ ι₀ ≫ P)
    (hs : SpecifiedCone ((ι₁ ≫ P) ≫ p))
    (h₀ : ∀ j : J, IsCocartesianEdge p (discreteConeLeg j ≫ ι₀ ≫ P))
    (h₁ : ∀ j : J, IsCocartesianEdge p (discreteConeLeg j ≫ ι₁ ≫ P))
    (hb : (lift (SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app
        (nerve (Discrete J))))) (𝟙 _) ≫ P) ≫ p ∈ inertEdges) :
    IsInertEdge p (lift (SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app
      (nerve (Discrete J))))) (𝟙 _) ≫ P) := by
  let v := SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)))
  let T := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ P
  let x := (ι₀ ≫ P).app _ v
  let y := (ι₁ ≫ P).app _ v
  let z (j : J) := SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ ι₀ ≫ P)
  have hpt : simplicialLeftConePoint.app (nerve (Discrete J)) = SSet.const v :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero v)
  let g : Edge x y := Edge.mk (SSet.yonedaEquiv T)
    (by
      have w : stdSimplex.δ 1 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
          SSet.const v ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, ι₀_fst, ι₀_snd, Category.comp_id, SSet.comp_const, stdSimplex.δ_one_eq_const]
      unfold T
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, w, Category.assoc,
        SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      have w : stdSimplex.δ 0 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
          SSet.const v ≫ ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, ι₁_fst, ι₁_snd, Category.comp_id, SSet.comp_const, stdSimplex.δ_zero_eq_const]
      unfold T
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, w, Category.assoc,
        SSet.const_comp, SSet.yonedaEquiv_const])
  have hg : SSet.yonedaEquiv.symm g.edge = T := Equiv.symm_apply_apply _ _
  let a (j : J) : Edge x (z j) := Edge.mk (SSet.yonedaEquiv (discreteConeLeg j ≫ ι₀ ≫ P))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg,
      hpt, SSet.const_comp, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_discreteConeLeg,
      Category.assoc]; rfl)
  have endEq : simplicialLeftConeDiagram.app _ ≫ ι₁ ≫ P =
      simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ ι₀ ≫ P := by
    have w := congrArg (ι₁ ≫ ·) hfixed
    simpa only [← Category.assoc, ι₁_fst, Category.id_comp] using! w
  let e (j : J) : Edge y (z j) := Edge.mk (SSet.yonedaEquiv (discreteConeLeg j ≫ ι₁ ≫ P))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg,
      hpt, SSet.const_comp, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_discreteConeLeg,
      Category.assoc, endEq]; rfl)
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  refine ⟨hb, ?_⟩
  obtain ⟨M, N, f, hf, hi⟩ := hb
  have ho := (symm_edge_comp_eq_nerveEdge_iff (p := p) g f).1 (by rw [hg]; exact hf)
  obtain ⟨_, k, hk, hkc⟩ := hp.1 _ _ f hi x ho.source
  change IsCocartesianEdge p T
  rw [← hg]
  refine isCocartesianEdge_of_discreteCone (𝟙 FinitePointed.nerve.{u})
    (c := ι₁ ≫ P) (e := e) (by rw [hpt, SSet.const_comp])
    (fun j ↦ (Equiv.symm_apply_apply _ _).symm) (blockLimit hp _ hs h₁)
    (fun c' h hc ↦ blockLimit hp c' (by rw [h]; exact hs) hc)
    g k hkc (hk.trans ho.symm) (fun j ↦ ?_)
  have sq : IsSquareWithSides ((discreteConeLeg j ▷ Δ[1]) ≫ P) (a j) g (Edge.id (z j)) (e j) := by
    constructor
    · exact (Equiv.symm_apply_apply _ _).trans (Category.assoc (discreteConeLeg j) ι₀ P).symm
    · rw [hg, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      have w := congrArg SSet.yonedaEquiv (δ_one_discreteConeLeg j)
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at w
      rw [w]
    · rw [yonedaEquiv_symm_id_edge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
      have w := δ_zero_discreteConeLeg j
      rw [stdSimplex.δ_zero_eq_const] at w
      have w' := congrArg (fun h ↦ (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ h) w
      simp only [← Category.assoc, SSet.comp_const] at w'
      rw [w', ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hfixed,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc]
      let q := discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ ι₀ ≫ P
      have eq : q = SSet.const (z j) :=
        (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
      change _ = _ ≫ q
      rw [eq, SSet.comp_const]
    · exact (Equiv.symm_apply_apply _ _).trans (Category.assoc (discreteConeLeg j) ι₁ P).symm
  obtain ⟨d, ⟨h⟩, hd, _⟩ := HigherAlgebra.Limits.exists_diagonal_of_isSquareWithSides sq
  refine ⟨d, hd, (isCocartesianEdge_iff_of_compStruct h ?_).1 ?_⟩
  · exact (congrArg (IsCocartesianEdge p) (Equiv.symm_apply_apply _ _)).mpr (h₀ j)
  · have : IsIso (HomotopyCategory.homMk (Edge.id (z j))) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact isCocartesianEdge_of_isIso_homMk p _

-- Both cones have the same diagram, even when the retained family is empty.
-- Only the second uses a full decomposition of its own apex.
private theorem retainedBlockCones {D C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p) {n m : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    {G : (∏ᶜ fun _ : Fin m ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) (hG : IsConcat m p G)
    (b : Fin n → (D ⟶ (actSub p : SSet.{u}))) (e : Fin m → Fin n) :
    let J := nerve (Discrete (ULift.{u} (Fin m)))
    ∃ s t : simplicialLeftCone J ⟶ (ihom D).obj C,
      simplicialLeftConePoint.app J ≫ s =
        SSet.const (functionSpaceVertexEquiv D C (Pi.lift b ≫ F ≫ (actSub p).ι)) ∧
      simplicialLeftConePoint.app J ≫ t =
        SSet.const (functionSpaceVertexEquiv D C (Pi.lift (b ∘ e) ≫ G ≫ (actSub p).ι)) ∧
      overBlockCone (fun i ↦ b i ≫ (actSub p).ι ≫ p) e (s ≫ (ihom D).map p) ∧
      overBlockCone (fun j ↦ b (e j) ≫ (actSub p).ι ≫ p) id (t ≫ (ihom D).map p) ∧
      simplicialLeftConeDiagram.app J ≫ s = simplicialLeftConeDiagram.app J ≫ t ∧
      (∀ j : ULift.{u} (Fin m), ∀ d : D _⦋0⦌,
        IsCocartesianEdge p (discreteConeLeg j ≫ s ≫ evalAtVertex d C)) ∧
      (∀ j : ULift.{u} (Fin m), ∀ d : D _⦋0⦌,
        IsCocartesianEdge p (discreteConeLeg j ≫ t ≫ evalAtVertex d C)) ∧
      (∀ d : D _⦋0⦌, SpecifiedCone ((t ≫ evalAtVertex d C) ≫ p)) ∧
      IsRelativeLimitDiagram ((ihom D).map p) t := by
  intro J
  obtain ⟨s, hs, hbs, hs'⟩ := blockCone hF b e
  obtain ⟨t, ht, hbt, ht'⟩ := blockCone hG (b ∘ e) id
  refine ⟨s, t, hs, ht, hbs, hbt, ?_, fun j d ↦ ((hs' j).2 d).2,
    fun j d ↦ ((ht' j).2 d).2, ?_⟩
  · apply Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex _).some
    exact fun j ↦ (hs' j).1.trans (ht' j).1.symm
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  suffices w : ∀ d : D _⦋0⦌, SpecifiedCone ((t ≫ evalAtVertex d C) ≫ p) from
    ⟨w, isRelativeLimitDiagram_ihom_of_pointwise p t fun d ↦
      blockLimit hp _ (w d) (fun j ↦ ((ht' j).2 d).2)⟩
  intro d
  let f := Pi.lift (b ∘ e)
  let π := Limits.Pi.map (fun _ : Fin m ↦ (actSub p).ι ≫ p)
  let x := (f ≫ π).app (op ⦋0⦌) d
  let M := fun i ↦ ((Pi.π (fun _ : Fin m ↦ FinitePointed.nerve.{u}) i).app _ x).obj 0
  have hpt : simplicialLeftConePoint.app J ≫ t ≫ evalAtVertex d C =
      SSet.const ((f ≫ G ≫ (actSub p).ι).app _ d) := by
    rw [← Category.assoc, ht, comp_evalAtVertex, uncurry_const_functionSpaceVertexEquiv,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  have hx : p.app _ ((f ≫ G ≫ (actSub p).ι).app _ d) = ComposableArrows.mk₀ (finConcatObj M) := by
    change ((f ≫ G ≫ (actSub p).ι) ≫ p).app _ d = _
    rw [Category.assoc, Category.assoc, hG.1]
    exact finConcatNerve_vertex x
  refine ⟨finConcatObj M, fun j ↦ M j.down, fun j ↦ orderedBlockProjection M j.down,
    orderedBlockDecomposition M, ?_, fun j ↦ ?_⟩
  · rw [← Category.assoc, hpt, SSet.const_comp, hx]
  · rw [← Category.assoc]
    exact ((ht' j).2 d).1

open HigherAlgebra.SimplicialSet.JoinPrism (fill_cone)
open HigherToposTheory.RelativeFatJoin (boundaryOneFamily_restrict boundaryOneFamily_comp
  eq_boundaryOneFamily boundaryTerminal_comp_family)
open LeanFormalizations.Quasicategories (boundaryOneFamily boundaryEndpointSimplex
  boundaryOneFamily_app_endpoint)

private theorem liftRetainedCones {J X Y : SSet.{u}} (p : X ⟶ Y) [InnerFibration p]
    (s t : simplicialLeftCone J ⟶ X)
    (h : simplicialLeftConeDiagram.app J ≫ s = simplicialLeftConeDiagram.app J ≫ t)
    (ht : IsRelativeLimitDiagram p t)
    (B : simplicialLeftCone J ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ B = s ≫ p) (h₁ : ι₁ ≫ B = t ≫ p)
    (hb : (simplicialLeftConeDiagram.app J ▷ Δ[1]) ≫ B =
      fst _ _ ≫ simplicialLeftConeDiagram.app J ≫ s ≫ p) :
    ∃ P : simplicialLeftCone J ⊗ Δ[1] ⟶ X,
      ι₀ ≫ P = s ∧ ι₁ ≫ P = t ∧ P ≫ p = B ∧
      (simplicialLeftConeDiagram.app J ▷ Δ[1]) ≫ P =
        fst _ _ ≫ simplicialLeftConeDiagram.app J ≫ s := by
  let A := simplicialLeftCone J
  let i := simplicialLeftConeDiagram.app J
  let side := fst J Δ[1] ≫ i ≫ s
  have ha : ι₀ ≫ side = i ≫ s := by simp [side]
  have hz : ι₁ ≫ side = i ≫ t := by simp [side, i, h]
  have w : side ≫ p = (i ▷ Δ[1]) ≫ B := by
    rw [hb]
    simp [side, i]
  obtain ⟨P, hp, he, hd⟩ := fill_cone J 1 (by decide) p B (boundaryOneFamily s t) side
    ((boundaryOneFamily_comp s t p).trans (eq_boundaryOneFamily B _ _ h₀ h₁).symm)
    w (boundaryOneFamily_restrict i side s t ha hz)
    (by convert ht using 1; exact boundaryTerminal_comp_family s t)
  refine ⟨P, ?_, ?_, hp, hd⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ X ↦
      e.app d (a, boundaryEndpointSimplex 0)) he).trans (boundaryOneFamily_app_endpoint s t 0 a)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ X ↦
      e.app d (a, boundaryEndpointSimplex 1)) he).trans (boundaryOneFamily_app_endpoint s t 1 a)


-- Evaluate the lifted transformation at the cone point. The resulting
-- cylinder has the two given diagrams as strict endpoints.
private theorem retainedApexCylinder {J D C Y : SSet.{u}} (p : C ⟶ Y) [InnerFibration p]
    (s t : simplicialLeftCone J ⟶ (ihom D).obj C)
    (h : simplicialLeftConeDiagram.app J ≫ s = simplicialLeftConeDiagram.app J ≫ t)
    (ht : IsRelativeLimitDiagram ((ihom D).map p) t)
    (a b : D ⟶ C)
    (hs : simplicialLeftConePoint.app J ≫ s = SSet.const (functionSpaceVertexEquiv D C a))
    (htip : simplicialLeftConePoint.app J ≫ t = SSet.const (functionSpaceVertexEquiv D C b))
    (B : simplicialLeftCone J ⊗ Δ[1] ⟶ (ihom D).obj Y)
    (h₀ : ι₀ ≫ B = s ≫ (ihom D).map p) (h₁ : ι₁ ≫ B = t ≫ (ihom D).map p)
    (hb : (simplicialLeftConeDiagram.app J ▷ Δ[1]) ≫ B =
      fst _ _ ≫ simplicialLeftConeDiagram.app J ≫ s ≫ (ihom D).map p) :
    let v := SSet.yonedaEquiv (simplicialLeftConePoint.app J)
    let tip := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))
    ∃ (P : simplicialLeftCone J ⊗ Δ[1] ⟶ (ihom D).obj C) (H : D ⊗ Δ[1] ⟶ C),
      ι₀ ≫ P = s ∧ ι₁ ≫ P = t ∧ P ≫ (ihom D).map p = B ∧
      (simplicialLeftConeDiagram.app J ▷ Δ[1]) ≫ P =
        fst _ _ ≫ simplicialLeftConeDiagram.app J ≫ s ∧
      ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧ H ≫ p = uncurry (tip ≫ B) ∧
      ∀ d : D _⦋0⦌, lift (SSet.const d) (𝟙 _) ≫ H = tip ≫ P ≫ evalAtVertex d C := by
  intro v tip
  obtain ⟨P, hP₀, hP₁, hPB, hPd⟩ := liftRetainedCones _ s t h ht B h₀ h₁ hb
  let H := uncurry (tip ≫ P)
  refine ⟨P, H, hP₀, hP₁, hPB, hPd, ?_, ?_, ?_, ?_⟩
  · have hv : stdSimplex.δ 1 ≫ tip = simplicialLeftConePoint.app J ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [tip, SSet.comp_const, v, ← SSet.yonedaEquiv_symm_zero]
      · simp [tip, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have w := congrArg (uncurry (A := D)) (show stdSimplex.δ 1 ≫ tip ≫ P =
        SSet.const (functionSpaceVertexEquiv D C a) by
      rw [← Category.assoc, hv, Category.assoc, hP₀, hs])
    rw [uncurry_natural_left, uncurry_const_functionSpaceVertexEquiv] at w
    have u := congrArg (lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ ·) w
    simpa only [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      stdSimplex.δ_one_eq_const, SSet.comp_const, CartesianMonoidalCategory.lift_fst,
      Category.id_comp] using! u
  · have hv : stdSimplex.δ 0 ≫ tip = simplicialLeftConePoint.app J ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [tip, SSet.comp_const, v, ← SSet.yonedaEquiv_symm_zero]
      · simp [tip, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have w := congrArg (uncurry (A := D)) (show stdSimplex.δ 0 ≫ tip ≫ P =
        SSet.const (functionSpaceVertexEquiv D C b) by
      rw [← Category.assoc, hv, Category.assoc, hP₁, htip])
    rw [uncurry_natural_left, uncurry_const_functionSpaceVertexEquiv] at w
    have u := congrArg (lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ ·) w
    simpa only [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      stdSimplex.δ_zero_eq_const, SSet.comp_const, CartesianMonoidalCategory.lift_fst,
      Category.id_comp] using! u
  · unfold H
    rw [← uncurry_natural_right, Category.assoc, hPB]
  · intro d
    rw [← Category.assoc, comp_evalAtVertex]


open HigherAlgebra.Operad.SmashPattern (ordinary Decomposition)
open HigherAlgebra.FinitePointed (IsInert ρ)

-- An inert map is specified by the embedding of the ordinary outputs.
private theorem projectionFromEmbedding {A B : FinitePointed.{u}}
    (r : ordinary B → ordinary A) (hr : Function.Injective r) :
    ∃ f : A ⟶ B, IsInert f ∧ ∀ y, f.toFun (some (r y)) = some y := by
  obtain ⟨f, hf⟩ := FinitePointed.exists_forall_comp_ρ_eq (n := B.arity)
    (fun i ↦ ρ A (r i)) (fun _ _ h ↦ FinitePointed.areDisjoint_ρ (hr.ne h))
  have w (x : Option (ordinary A)) (y : ordinary B) :
      f.toFun x = some y ↔ x = some (r y) := by
    rw [← FinitePointed.comp_ρ_toFun_eq_some_iff f y ⟨0⟩, hf,
      FinitePointed.ρ_toFun]
    simp
  exact ⟨f, fun y ↦ ⟨_, (w _ y).2 rfl, fun x h ↦ (w x y).1 h⟩, fun y ↦ (w _ y).2 rfl⟩

private theorem retainedProjection {n m : ℕ} (M : Fin n → FinitePointed.{u})
    (e : Fin m → Fin n) (he : Function.Injective e) :
    ∃ f : finConcatObj M ⟶ finConcatObj (M ∘ e), IsInert f ∧
      ∀ j, f ≫ orderedBlockProjection (M ∘ e) j = orderedBlockProjection M (e j) := by
  obtain ⟨hi, α, hα⟩ := orderedBlockDecomposition M
  obtain ⟨hk, β, hβ⟩ := orderedBlockDecomposition (M ∘ e)
  let E : ULift.{u} (Fin m) → ULift.{u} (Fin n) := fun j ↦ ⟨e j.down⟩
  have hE : Function.Injective E := fun _ _ h ↦ ULift.down_injective (he (congrArg ULift.down h))
  let u : (Σ j : ULift.{u} (Fin m), ordinary (M (e j.down))) →
      Σ i : ULift.{u} (Fin n), ordinary (M i.down) := Sigma.map E (fun _ ↦ id)
  have hu : Function.Injective u := hE.sigma_map (fun _ ↦ Function.injective_id)
  let r : ordinary (finConcatObj (M ∘ e)) → ordinary (finConcatObj M) := α ∘ u ∘ β.symm
  obtain ⟨f, hf, hr⟩ := projectionFromEmbedding r
    (α.injective.comp (hu.comp β.symm.injective))
  refine ⟨f, hf, fun j ↦ FinitePointed.hom_ext fun x ↦ Option.ext fun y ↦ ?_⟩
  let s : Σ j : ULift.{u} (Fin m), ordinary (M (e j.down)) := ⟨⟨j⟩, y⟩
  have h : f.toFun (some (α (u s))) = some (β s) := by
    simpa only [r, Function.comp_apply, Equiv.symm_apply_apply] using hr (β s)
  change (orderedBlockProjection (M ∘ e) j).toFun (f.toFun x) = some y ↔ _
  constructor
  · intro w
    have hw := (hk ⟨j⟩ y).unique w (hβ s)
    rw [(hf (β s)).unique hw h]
    exact hα (u s)
  · intro w
    rw [(hi ⟨e j⟩ y).unique w (hα (u s)), h]
    exact hβ s

private theorem blockProjection_ext {m : ℕ} (M : Fin m → FinitePointed.{u})
    {A : FinitePointed.{u}} {f g : A ⟶ finConcatObj M}
    (h : ∀ j, f ≫ orderedBlockProjection M j = g ≫ orderedBlockProjection M j) : f = g := by
  obtain ⟨hi, α, hα⟩ := orderedBlockDecomposition M
  apply FinitePointed.hom_ext
  intro x
  apply Option.ext
  intro y
  obtain ⟨s, rfl⟩ := α.surjective y
  have w (a : A ⟶ finConcatObj M) :
      (a ≫ orderedBlockProjection M s.1.down).toFun x = some s.2 ↔ a.toFun x = some (α s) := by
    change (orderedBlockProjection M s.1.down).toFun (a.toFun x) = some s.2 ↔ _
    exact ⟨fun z ↦ (hi s.1 s.2).unique z (hα s), fun z ↦ by rw [z]; exact hα s⟩
  rw [← w f, ← w g, h]

open scoped CategoryTheory.Prod in
private theorem blockMap_naturality {n : ℕ} {M N : Fin n → FinitePointed.{u}}
    (f : ∀ j, M j ⟶ N j) (i : Fin n) :
    finConcatMap f ≫ orderedBlockProjection N i = orderedBlockProjection M i ≫ f i := by
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  let b : ULift.{u} (Fin 2) := ⟨1⟩
  let k : a ⟶ b := homOfLE (ULift.up_le.mpr (by decide : (0 : Fin 2) ≤ 1))
  let u : (M, a) ⟶ (N, a) := (show M ⟶ N from f) ×ₘ 𝟙 a
  let v : (N, a) ⟶ (N, b) := 𝟙 N ×ₘ k
  have h := (finConcatHomotopy n i).map_comp u v
  change orderedBlockProjection M i ≫ (f i ≫ 𝟙 (N i)) =
    finConcatMap f ≫ orderedBlockProjection N i ≫ 𝟙 (N i) at h
  simpa only [Category.comp_id] using h.symm

private theorem retainedProjection_natural {n m : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) :
    ∃ f : ∀ M : Fin n → FinitePointed.{u}, finConcatObj M ⟶ finConcatObj (M ∘ e),
      (∀ M, IsInert (f M)) ∧
      (∀ M j, f M ≫ orderedBlockProjection (M ∘ e) j = orderedBlockProjection M (e j)) ∧
      ∀ (M N : Fin n → FinitePointed.{u}) (g : ∀ i, M i ⟶ N i),
        finConcatMap g ≫ f N = f M ≫ finConcatMap (fun j ↦ g (e j)) := by
  choose f hi hf using fun M ↦ retainedProjection M e he
  refine ⟨f, hi, hf, fun M N g ↦ blockProjection_ext (N ∘ e) fun j ↦ ?_⟩
  rw [Category.assoc, hf, blockMap_naturality, Category.assoc,
    blockMap_naturality (M := M ∘ e) (N := N ∘ e) (fun j ↦ g (e j)) j, ← Category.assoc, hf]

open HigherAlgebra.Nerve (nerveMap_whiskerRight_nerveNatTransCylinder nerveNatTransCylinder_eqToHom)

-- The time coordinate of the following square selects the retained blocks.
-- Its other coordinate is the prescribed projection to an individual block.
open scoped CategoryTheory.Prod
private abbrev tuples (n : ℕ) := Fin n → FinitePointed.{u}

private def selectBlocks {n m : ℕ} (e : Fin m → Fin n) : tuples.{u} n ⥤ tuples.{u} m where
  obj M := M ∘ e
  map g j := g (e j)

private abbrev atLevel (n : ℕ) (i : Fin 2) :=
  (𝟭 (tuples.{u} n)).prod' ((Functor.const _).obj (ULift.up.{u} i))

private theorem projectionSquares {n m : ℕ} (e : Fin m → Fin n) (he : Function.Injective e) :
    ∃ α : finConcatFunctor.{u} n ⟶ selectBlocks e ⋙ finConcatFunctor m,
      (∀ M, FinitePointed.IsInert (α.app M)) ∧
      (∀ M j, α.app M ≫ orderedBlockProjection (M ∘ e) j = orderedBlockProjection M (e j)) ∧
      ∀ j, ∃ β : finConcatHomotopy n (e j) ⟶
          (selectBlocks e).prod (𝟭 _) ⋙ finConcatHomotopy m j,
        (nerveMap (atLevel n 0) ▷ Δ[1]) ≫ nerveNatTransCylinder β = nerveNatTransCylinder α ∧
        (nerveMap (atLevel n 1) ▷ Δ[1]) ≫ nerveNatTransCylinder β =
          fst _ _ ≫ nerveMap (atLevel n 1 ⋙ finConcatHomotopy n (e j)) := by
  obtain ⟨f, hi, hleg, hnat⟩ := retainedProjection_natural.{u} e he
  let α : finConcatFunctor.{u} n ⟶ selectBlocks e ⋙ finConcatFunctor m :=
    { app := f
      naturality := fun M N g ↦ hnat M N g }
  refine ⟨α, hi, hleg, fun j ↦ ?_⟩
  let β : finConcatHomotopy n (e j) ⟶
      (selectBlocks e).prod (𝟭 _) ⋙ finConcatHomotopy m j :=
    { app := fun x ↦ match x with
        | ⟨M, ⟨0⟩⟩ => f M
        | ⟨M, ⟨1⟩⟩ => 𝟙 (M (e j))
      naturality := by
        rintro ⟨M, ⟨a⟩⟩ ⟨N, ⟨b⟩⟩ g
        fin_cases a <;> fin_cases b
        · exact hnat M N g.1
        · change (orderedBlockProjection M (e j) ≫ g.1 (e j)) ≫ 𝟙 _ =
            f M ≫ orderedBlockProjection (M ∘ e) j ≫ g.1 (e j)
          rw [Category.comp_id, ← Category.assoc, hleg]
        · exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        · change g.1 (e j) ≫ 𝟙 _ = 𝟙 _ ≫ g.1 (e j)
          simp }
  refine ⟨β, ?_, ?_⟩
  · rw [nerveMap_whiskerRight_nerveNatTransCylinder]
    rfl
  · rw [nerveMap_whiskerRight_nerveNatTransCylinder]
    exact nerveNatTransCylinder_eqToHom (F := atLevel n 1 ⋙ finConcatHomotopy n (e j)) rfl
open Opposite
private noncomputable def tupleDiagram {D : SSet.{u}} {n : ℕ}
    (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) : D ⟶ nerve (tuples.{u} n) where
  app k := TypeCat.ofHom fun x ↦ Functor.pi' fun j ↦ (b j).app k x
  naturality {k l} g := by
    ext x
    have h : (fun j ↦ (b j).app l (D.map g x)) =
        fun j ↦ FinitePointed.nerve.map g ((b j).app k x) :=
      funext fun j ↦ ConcreteCategory.congr_hom ((b j).naturality g) x
    change Functor.pi' (fun j ↦ (b j).app l (D.map g x)) = _
    rw [h]
    rfl

private noncomputable abbrev intervalTuple {D : SSet.{u}} {n : ℕ}
    (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) :=
  (tupleDiagram b ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫ nerveProdComparison _ _

private theorem tupleEnds {D : SSet.{u}} {n : ℕ} (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) :
    ι₀ ≫ intervalTuple b = tupleDiagram b ≫ nerveMap (atLevel n 0) ∧
    ι₁ ≫ intervalTuple b = tupleDiagram b ≫ nerveMap (atLevel n 1) := by
  constructor <;> apply SSet.hom_ext <;> rintro ⟨⟨k⟩⟩ <;> apply ConcreteCategory.hom_ext <;>
    intro x <;> rfl

private theorem tupleLeg {D : SSet.{u}} {n : ℕ} (b : Fin n → (D ⟶ FinitePointed.nerve.{u}))
    (i : Fin n) :
    intervalTuple b ≫ nerveMap (finConcatHomotopy n i) =
      (Pi.lift b ▷ Δ[1]) ≫ finProjNerve n i := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  have h : (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app k
      ((Pi.lift b).app k x.1)) = (fun j ↦ (b j).app k x.1) := by
    funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π b j) k) x.1
  change _ = (Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app k
      ((Pi.lift b).app k x.1))).prod' _ ⋙ finConcatHomotopy n i
  rw [h]
  obtain ⟨⟨k⟩⟩ := k
  rfl

private theorem tupleApex {D : SSet.{u}} {n : ℕ} (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) :
    tupleDiagram b ≫ nerveMap (finConcatFunctor n) = Pi.lift b ≫ finConcatNerve n := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  have h : (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app k
      ((Pi.lift b).app k x)) = (fun j ↦ (b j).app k x) := by
    funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π b j) k) x
  change _ = Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app k
      ((Pi.lift b).app k x)) ⋙ finConcatFunctor n
  rw [h]
  rfl


private theorem retainedBaseSquares {D : SSet.{u}} {n m : ℕ}
    (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) (e : Fin m → Fin n) (he : Function.Injective e) :
    ∃ H : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
      ι₀ ≫ H = Pi.lift b ≫ finConcatNerve n ∧
      ι₁ ≫ H = Pi.lift (b ∘ e) ≫ finConcatNerve m ∧
      (∀ d : D _⦋0⦌, ∃ f : finConcatObj (fun i ↦ ((b i).app _ d).obj 0) ⟶
          finConcatObj (fun j ↦ ((b (e j)).app _ d).obj 0),
        lift (SSet.const d) (𝟙 _) ≫ H = nerveEdge f ∧ FinitePointed.IsInert f ∧
          ∀ j, f ≫ orderedBlockProjection (fun i ↦ ((b (e i)).app _ d).obj 0) j =
            orderedBlockProjection (fun i ↦ ((b i).app _ d).obj 0) (e j)) ∧
      ∀ j : Fin m, ∃ W : (D ⊗ Δ[1]) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
        ι₀ ≫ W = (Pi.lift b ▷ Δ[1]) ≫ finProjNerve n (e j) ∧
        ι₁ ≫ W = (Pi.lift (b ∘ e) ▷ Δ[1]) ≫ finProjNerve m j ∧
        (ι₀ ▷ Δ[1]) ≫ W = H ∧
        (ι₁ ▷ Δ[1]) ≫ W = fst _ _ ≫ b (e j) := by
  obtain ⟨α, hi, hα, hβ⟩ := projectionSquares.{u} e he
  let H := (tupleDiagram b ▷ Δ[1]) ≫ nerveNatTransCylinder α
  refine ⟨H, ?_, ?_, fun d ↦ ?_, fun j ↦ ?_⟩
  · change (tupleDiagram b ≫ ι₀) ≫ nerveNatTransCylinder α = _
    rw [Category.assoc, ι₀_nerveNatTransCylinder, tupleApex]
  · change (tupleDiagram b ≫ ι₁) ≫ nerveNatTransCylinder α = _
    rw [Category.assoc, ι₁_nerveNatTransCylinder]
    exact tupleApex (b ∘ e)
  · let M := fun i ↦ ((b i).app _ d).obj 0
    refine ⟨α.app M, ?_, hi M, hα M⟩
    unfold H
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    exact (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder α
      ((tupleDiagram b).app _ d)).trans (Equiv.apply_symm_apply _ _).symm
  · obtain ⟨β, h₀, h₁⟩ := hβ j
    let W := (intervalTuple b ▷ Δ[1]) ≫ nerveNatTransCylinder β
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · change (intervalTuple b ≫ ι₀) ≫ nerveNatTransCylinder β = _
      rw [Category.assoc, ι₀_nerveNatTransCylinder, tupleLeg]
    · change (intervalTuple b ≫ ι₁) ≫ nerveNatTransCylinder β = _
      rw [Category.assoc, ι₁_nerveNatTransCylinder]
      exact tupleLeg (b ∘ e) j
    · unfold W
      rw [← comp_whiskerRight_assoc, (tupleEnds b).1, comp_whiskerRight_assoc, h₀]
    · unfold W
      rw [← comp_whiskerRight_assoc, (tupleEnds b).2, comp_whiskerRight_assoc, h₁,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      rfl

-- Glue the squares along the time edge at the apex.
private theorem glueRetainedSquares {J : Type u} {X : SSet.{u}}
    (s t : shape J ⟶ X) (a : (Δ[1] : SSet.{u}) ⟶ X)
    (ha : stdSimplex.δ 1 ≫ a = simplicialLeftConePoint.app _ ≫ s)
    (hb : stdSimplex.δ 0 ≫ a = simplicialLeftConePoint.app _ ≫ t)
    (h : ∀ j : J, ∃ W : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ W = discreteConeLeg j ≫ s ∧ ι₁ ≫ W = discreteConeLeg j ≫ t ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ W = a ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ W =
        SSet.const (SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ s))) :
    ∃ B : shape J ⊗ Δ[1] ⟶ X,
      ι₀ ≫ B = s ∧ ι₁ ≫ B = t ∧
      (simplicialLeftConeDiagram.app _ ▷ Δ[1]) ≫ B =
        fst _ _ ≫ simplicialLeftConeDiagram.app _ ≫ s ∧
      lift (SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app _))) (𝟙 _) ≫ B = a := by
  choose W h₀ h₁ hs ht using h
  let I := (Δ[1] : SSet.{u})
  let D := nerve (Discrete J)
  let v := SSet.yonedaEquiv (simplicialLeftConePoint.app D)
  let pt := simplicialLeftConePoint.app D
  have hv : pt = SSet.const v := (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero v)
  obtain ⟨B, hpt, hleg⟩ := exists_coneOfCylinders a
    (fun j ↦ (β_ I I).hom ≫ W j) (fun j ↦ by
      rw [← Category.assoc, show (ι₀ : I ⟶ I ⊗ I) ≫ (β_ I I).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) by
          apply CartesianMonoidalCategory.hom_ext <;> simp [I]]
      exact hs j)
  change (pt ▷ I) ≫ B = snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ a at hpt
  have legs (j : J) : (discreteConeLeg j ▷ I) ≫ B = W j :=
    (cancel_epi (β_ I I).hom).1 (hleg j)
  have ends (j : J) : (discreteVertex j ▷ I) ≫ (simplicialLeftConeDiagram.app D ▷ I) ≫ B =
      (discreteVertex j ▷ I) ≫ fst _ _ ≫ simplicialLeftConeDiagram.app D ≫ s := by
    rw [← comp_whiskerRight_assoc, ← δ_zero_discreteConeLeg, comp_whiskerRight_assoc,
      legs, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    let q := discreteVertex j ≫ simplicialLeftConeDiagram.app D ≫ s
    have eq : q = SSet.const (SSet.yonedaEquiv q) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have w : stdSimplex.δ (0 : Fin 2) ▷ I =
        snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [w, Category.assoc, ht, SSet.comp_const]
    change SSet.const (SSet.yonedaEquiv q) = _ ≫ q
    exact (congrArg (fst _ I ≫ ·) eq).trans (SSet.comp_const _ _) |>.symm
  refine ⟨B, discreteCone_hom_ext ?_ (fun j ↦ ?_), discreteCone_hom_ext ?_ (fun j ↦ ?_), ?_, ?_⟩
  · change (pt ≫ ι₀) ≫ B = _
    change ((ι₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ (pt ▷ I)) ≫ B = _
    rw [Category.assoc, hpt, ← Category.assoc, ι₀_snd, ← stdSimplex.δ_one_eq_const, ha]
  · change ((ι₀ : I ⟶ _) ≫ (discreteConeLeg j ▷ I)) ≫ B = _
    rw [Category.assoc, legs, h₀]
  · change ((ι₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ (pt ▷ I)) ≫ B = _
    rw [Category.assoc, hpt, ← Category.assoc, ι₁_snd, ← stdSimplex.δ_zero_eq_const, hb]
  · change ((ι₁ : I ⟶ _) ≫ (discreteConeLeg j ▷ I)) ≫ B = _
    rw [Category.assoc, legs, h₁]
  · apply HigherAlgebra.Limits.transpose_bijective.injective
    apply Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex J).some
    intro j
    rw [HigherAlgebra.Limits.comp_transpose, HigherAlgebra.Limits.comp_transpose]
    exact congrArg HigherAlgebra.Limits.transpose (ends j)
  · let d := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
    have hd : d ≫ (pt ▷ I) = lift (SSet.const v) (𝟙 I) := by
      unfold d
      rw [CartesianMonoidalCategory.lift_whiskerRight, hv, SSet.comp_const]
    have r : d ≫ snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) = 𝟙 I := CartesianMonoidalCategory.lift_snd _ _
    rw [← hd, Category.assoc, hpt, ← Category.assoc, r,
      Category.id_comp]

private theorem curryRetainedSquare {D X : SSet.{u}}
    (W : (D ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (b : D ⟶ X)
    (hb : (ι₁ ▷ Δ[1]) ≫ W = fst _ _ ≫ b) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom D).obj X,
      ι₀ ≫ w = curry (ι₀ ≫ W) ∧ ι₁ ≫ w = curry (ι₁ ≫ W) ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w = curry ((ι₀ ▷ Δ[1]) ≫ W) ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ w =
        SSet.const (functionSpaceVertexEquiv D X b) := by
  refine ⟨curry ((α_ D Δ[1] Δ[1]).inv ≫ W), ?_, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    apply congrArg (· ≫ W)
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    apply congrArg (· ≫ W)
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    apply congrArg (· ≫ W)
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertexEquiv,
      ← Category.assoc, ← hb]
    apply congrArg (· ≫ W)
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp

private theorem retainedBaseComparison {D : SSet.{u}} {n m : ℕ}
    (b : Fin n → (D ⟶ FinitePointed.nerve.{u})) (e : Fin m → Fin n) (he : Function.Injective e)
    {s t : shape (ULift.{u} (Fin m)) ⟶ (ihom D).obj FinitePointed.nerve.{u}}
    (hs : overBlockCone b e s) (ht : overBlockCone (b ∘ e) id t) :
    let v := SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete (ULift.{u} (Fin m)))))
    ∃ B : shape (ULift.{u} (Fin m)) ⊗ Δ[1] ⟶ (ihom D).obj FinitePointed.nerve.{u},
      ι₀ ≫ B = s ∧ ι₁ ≫ B = t ∧
      (simplicialLeftConeDiagram.app _ ▷ Δ[1]) ≫ B =
        fst _ _ ≫ simplicialLeftConeDiagram.app _ ≫ s ∧
      ∀ d : D _⦋0⦌, ∃ f : finConcatObj (fun i ↦ ((b i).app _ d).obj 0) ⟶
          finConcatObj (fun j ↦ ((b (e j)).app _ d).obj 0),
        lift (SSet.const d) (𝟙 _) ≫ uncurry (lift (SSet.const v) (𝟙 _) ≫ B) = nerveEdge f ∧
          FinitePointed.IsInert f ∧
          ∀ j, f ≫ orderedBlockProjection (fun i ↦ ((b (e i)).app _ d).obj 0) j =
            orderedBlockProjection (fun i ↦ ((b i).app _ d).obj 0) (e j) := by
  intro v
  obtain ⟨H, h₀, h₁, hi, hW⟩ := retainedBaseSquares b e he
  have endpoint (i : Fin 2) (g : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) :
      stdSimplex.δ i ≫ curry g = SSet.const (functionSpaceVertexEquiv D _
        ((if i = 1 then ι₀ else ι₁) ≫ g)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertexEquiv,
      ← Category.assoc (fst D Δ[0])]
    apply congrArg (· ≫ g)
    fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have ha : stdSimplex.δ 1 ≫ curry H = simplicialLeftConePoint.app _ ≫ s := by
    rw [endpoint, ite_eq_left rfl, h₀, hs.1]
  have hb : stdSimplex.δ 0 ≫ curry H = simplicialLeftConePoint.app _ ≫ t := by
    rw [endpoint, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), h₁, ht.1]
  suffices w : ∃ B : shape (ULift.{u} (Fin m)) ⊗ Δ[1] ⟶ (ihom D).obj FinitePointed.nerve.{u},
      ι₀ ≫ B = s ∧ ι₁ ≫ B = t ∧
      (simplicialLeftConeDiagram.app _ ▷ Δ[1]) ≫ B =
        fst _ _ ≫ simplicialLeftConeDiagram.app _ ≫ s ∧
      lift (SSet.const v) (𝟙 _) ≫ B = curry H by
    obtain ⟨B, hB₀, hB₁, hBd, hB⟩ := w
    refine ⟨B, hB₀, hB₁, hBd, ?_⟩
    rw [hB, uncurry_curry]
    exact hi
  apply glueRetainedSquares s t _ ha hb
  intro j
  obtain ⟨W, hW₀, hW₁, hWa, hWb⟩ := hW j.down
  obtain ⟨w, hw₀, hw₁, hwa, hwb⟩ := curryRetainedSquare W _ hWb
  refine ⟨w, hw₀.trans ?_, hw₁.trans ?_, hwa.trans ?_, hwb.trans ?_⟩
  · rw [hW₀, hs.2]
  · rw [hW₁, ht.2, id_eq]
  · rw [hWa]
  · erw [← Category.assoc, ← δ_zero_discreteConeLeg j, Category.assoc, hs.2, endpoint,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    have h : ι₁ ≫ (Pi.lift b ▷ Δ[1]) ≫ finProjNerve n (e j.down) = b (e j.down) := by
      change (Pi.lift b ≫ ι₁) ≫ finProjNerve n (e j.down) = _
      rw [Category.assoc, ι₁_finProjNerve, Pi.lift_comp_π]
    rw [h, SSet.yonedaEquiv_const]


-- The inert transformation of p. 324, on the original parameter and with
-- both concatenation witnesses fixed before the lift.
private theorem retainedInertCylinder {D C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p) {n m : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    {G : (∏ᶜ fun _ : Fin m ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) (hG : IsConcat m p G)
    (b : Fin n → (D ⟶ (actSub p : SSet.{u}))) (e : Fin m → Fin n) (he : Function.Injective e) :
    ∃ H : D ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = Pi.lift b ≫ F ≫ (actSub p).ι ∧
      ι₁ ≫ H = Pi.lift (b ∘ e) ≫ G ≫ (actSub p).ι ∧
      (∀ d : D _⦋0⦌, IsInertEdge p (lift (SSet.const d) (𝟙 _) ≫ H)) ∧
      ∀ d : D _⦋0⦌,
        let M := fun i ↦ (((b i ≫ (actSub p).ι ≫ p).app _ d)).obj 0
        ∃ f : finConcatObj M ⟶ finConcatObj (M ∘ e),
          lift (SSet.const d) (𝟙 _) ≫ H ≫ p = nerveEdge f ∧
          FinitePointed.IsInert f ∧
          ∀ j, f ≫ orderedBlockProjection (M ∘ e) j = orderedBlockProjection M (e j) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨s, t, hs, ht, hbs, hbt, hd, hsc, htc, hsp, hl⟩ := retainedBlockCones hp hF hG b e
  obtain ⟨B, h₀, h₁, hb, hi⟩ :=
    retainedBaseComparison (fun i ↦ b i ≫ (actSub p).ι ≫ p) e he hbs hbt
  obtain ⟨P, H, hPs, hPt, hPB, hPd, hx, hy, hz, hEval⟩ :=
    retainedApexCylinder p s t hd hl _ _ hs ht B h₀ h₁ hb
  refine ⟨H, hx, hy, fun d ↦ ?_, ?_⟩
  · rw [hEval]
    apply inertBlockTip hp (P ≫ evalAtVertex d C)
    · rw [← Category.assoc, hPd, Category.assoc, Category.assoc, ← Category.assoc ι₀, hPs]
    · rw [← Category.assoc ι₁, hPt]
      exact hsp d
    · intro j
      rw [← Category.assoc ι₀, hPs]
      exact hsc j d
    · intro j
      rw [← Category.assoc ι₁, hPt]
      exact htc j d
    · rw [Category.assoc, Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc P, hPB,
        ← Category.assoc, comp_evalAtVertex]
      obtain ⟨f, hf, hif, _⟩ := hi d
      exact ⟨_, _, f, hf, hif⟩
  · rw [hz]
    exact hi

private abbrev unaryBlocks (n : ℕ) : Fin n → FinitePointed.{u} := fun _ ↦ FinitePointed.obj 1
private theorem unaryBlocksEq (n : ℕ) :
    FinitePointed.obj.{u} n = finConcatObj (unaryBlocks n) := by
  change FinitePointed.obj.{u} n = FinitePointed.obj (∑ _ : Fin n, 1)
  simp

private theorem unaryBlockValue {n : ℕ} (i : Fin n) :
    (orderedBlockProjection (unaryBlocks.{u} n) i).toFun
      ((eqToHom (unaryBlocksEq n)).toFun (some ⟨i⟩)) = some ⟨0⟩ := by
  let k : Σ _ : Fin n, Fin 1 := ⟨i, 0⟩
  have h : (eqToHom (unaryBlocksEq.{u} n)).toFun (some ⟨i⟩) =
      some ⟨finSigmaFinEquiv k⟩ :=
    FinitePointed.transport_index _ _ _ (by
      change i.val = (finSigmaFinEquiv k).val
      rw [finSigmaFinEquiv_apply]
      simp [k])
  rw [h]
  simp [k, unaryBlocks, Equiv.symm_apply_apply]

private theorem unaryProjectionEdge {n : ℕ} {N : FinitePointed.{u}}
    (p : FinitePointed.obj n ⟶ N) (hp : FinitePointed.IsInert p)
    (e : Fin N.arity → Fin n) (he : ∀ j, p.toFun (some ⟨e j⟩) = some ⟨j⟩)
    (M : Fin n → FinitePointed.{u}) (hM : ∀ i, M i = FinitePointed.obj 1)
    (f : finConcatObj M ⟶ finConcatObj (M ∘ e))
    (hf : ∀ j, f ≫ orderedBlockProjection (M ∘ e) j = orderedBlockProjection M (e j)) :
    nerveEdge f = nerveEdge p := by
  obtain rfl : M = unaryBlocks n := funext hM
  let a := eqToHom (unaryBlocksEq.{u} n)
  let b := eqToHom (unaryBlocksEq.{u} N.arity)
  have w (j : Fin N.arity) :
      f.toFun (a.toFun (some ⟨e j⟩)) = b.toFun (some ⟨j⟩) := by
    apply ((orderedBlockDecomposition (unaryBlocks N.arity)).1 ⟨j⟩ ⟨0⟩).unique
    · change (f ≫ orderedBlockProjection (unaryBlocks n ∘ e) j).toFun _ = _
      rw [hf]
      exact unaryBlockValue (e j)
    · exact unaryBlockValue j
  have h : a ≫ f = p ≫ b := by
    apply FinitePointed.hom_ext
    intro x
    apply Option.ext
    intro y
    obtain ⟨j, hj⟩ : ∃ j : Fin N.arity, b.toFun (some ⟨j⟩) = some y := by
      refine ⟨y.down.cast (congrArg FinitePointed.arity (unaryBlocksEq.{u} N.arity)).symm, ?_⟩
      exact FinitePointed.transport_index _ _ _ rfl
    change f.toFun (a.toFun x) = some y ↔ b.toFun (p.toFun x) = some y
    rw [← hj]
    have inj {A B : FinitePointed.{u}} (h : A = B) : Function.Injective (eqToHom h).toFun := by
      subst B
      exact Function.injective_id
    rw [(inj (unaryBlocksEq.{u} N.arity)).eq_iff]
    constructor
    · intro hx
      have hh := congrArg (orderedBlockProjection (unaryBlocks n ∘ e) j).toFun hx
      change (f ≫ orderedBlockProjection (unaryBlocks n ∘ e) j).toFun (a.toFun x) = _ at hh
      rw [hf] at hh
      have hw := (orderedBlockDecomposition (unaryBlocks n)).1 ⟨e j⟩ ⟨0⟩
      rw [(inj (unaryBlocksEq n)) (hw.unique (hh.trans (unaryBlockValue j)) (unaryBlockValue (e j)))]
      exact he j
    · intro hx
      rw [(hp ⟨j⟩).unique hx (he j)]
      exact w j
  have aux {A B A' B' : FinitePointed.{u}} (g : A ⟶ B) (k : A' ⟶ B')
      (ha : A = A') (hb : B = B') (hk : eqToHom ha ≫ k = g ≫ eqToHom hb) :
      nerveEdge k = nerveEdge g := by
    subst A' B'
    simpa using congrArg nerveEdge hk
  exact aux p f (unaryBlocksEq n) (unaryBlocksEq.{u} N.arity) h

-- In the unary test the block map must be the chosen inert factor itself.
private theorem unaryInertCylinder {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {n : ℕ} (K : Fin n → SSet.{u})
    (b : ∀ i, simplicialRightCone (K i) ⟶ (actSub p : SSet.{u}))
    (h₁ : ∀ i, (b i ≫ (actSub p).ι ≫ p).app _ (simplicialRightConeVertex (K i)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    {M : FinitePointed.{u}} (r : FinitePointed.obj n ⟶ M) (hr : FinitePointed.IsInert r)
    {P : Fin n → Prop} (e : Fin M.arity ≃ {i // P i})
    (he : ∀ j, r.toFun (some ⟨(e j).val⟩) = some ⟨j⟩)
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    {G : (∏ᶜ fun _ : Fin M.arity ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) (hG : IsConcat M.arity p G) :
    let D := simplicialRightCone (∏ᶜ K)
    let a := fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ b i
    ∃ H : D ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = Pi.lift a ≫ F ≫ (actSub p).ι ∧
      ι₁ ≫ H = Pi.lift (fun j ↦ a (e j).val) ≫ G ≫ (actSub p).ι ∧
      (∀ d : D _⦋0⦌, IsInertEdge p (lift (SSet.const d) (𝟙 _) ≫ H)) ∧
      lift (SSet.const (simplicialRightConeVertex (∏ᶜ K))) (𝟙 _) ≫ H ≫ p = nerveEdge r := by
  intro D a
  obtain ⟨H, hx, hy, hi, h⟩ :=
    retainedInertCylinder hp hF hG a (fun j ↦ (e j).val)
      (fun _ _ w ↦ e.injective (Subtype.ext w))
  obtain ⟨f, hf, _, hleg⟩ := h (simplicialRightConeVertex (∏ᶜ K))
  refine ⟨H, hx, hy, hi, hf.trans (unaryProjectionEdge r hr (fun j ↦ (e j).val) he _ ?_ f hleg)⟩
  intro i
  change ((b i ≫ (actSub p).ι ≫ p).app _
    ((simplicialRightConeFunctor.map (Pi.π K i)).app _ (simplicialRightConeVertex (∏ᶜ K)))).obj 0 = _
  rw [simplicialRightConeVertex_map, h₁]
  rfl

private noncomputable abbrev fixedRestrict {A B X Y V : SSet.{u}}
    {d : B ⟶ X} {c : A ⟶ X} (q : X ⟶ Y) (i : A ⟶ B) (w : i ≫ d = c)
    (β : V ⟶ simplicialUndercategory (d ≫ q))
    (γ : V ⟶ simplicialUndercategory (c ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q) i (𝟙 Y)
      (by simp [← w]) = γ) :
    pullback (underPost d q) β ⟶ pullback (underPost c q) γ :=
  pullback.map _ _ _ _ (simplicialUndercategoryChange d i (𝟙 X) (by simp [w])) (𝟙 V)
    (simplicialUndercategoryChange (d ≫ q) i (𝟙 Y) (by simp [← w]))
    (by
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.id_comp] using h)

private theorem fixedRestrict_pullback {A B X Y V : SSet.{u}}
    (d : B ⟶ X) (q : X ⟶ Y) (i : A ⟶ B)
    (β : V ⟶ simplicialUndercategory (d ≫ q))
    (γ : V ⟶ simplicialUndercategory ((i ≫ d) ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q) i (𝟙 Y)
      (by simp) = γ) :
    ∃ k : pullback (underPost (i ≫ d) q) γ ⟶ relativeSimplicialUndercategory i d q,
      IsPullback (pullback.fst _ _) (fixedRestrict q i rfl β γ h)
        (simplicialUndercategoryRelativeComparison i d q) k ∧
      IsPullback k (pullback.snd _ _) (pullback.snd _ _) β ∧
      k ≫ pullback.fst _ _ = pullback.fst _ _ ∧ k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ β := by
  let f := pullback.fst (underPost (i ≫ d) q) γ
  let g := pullback.snd (underPost (i ≫ d) q) γ
  have aux {z : A ⟶ Y} (hz : (i ≫ d) ≫ q = z) :
      IsPullback f g (simplicialUndercategoryChange (r := z) (i ≫ d) (𝟙 A) q (by simp [← hz]))
        (β ≫ simplicialUndercategoryChange (r := z) (d ≫ q) i (𝟙 Y) (by simp [← hz])) := by
    subst z
    rw [h]
    exact IsPullback.of_hasPullback _ _
  have outer := aux (Category.assoc i d q)
  have w := outer.w.trans (Category.assoc g β (underRestrict i (d ≫ q))).symm
  let k : pullback (underPost (i ≫ d) q) γ ⟶ relativeSimplicialUndercategory i d q :=
    pullback.lift f (g ≫ β) w
  have hfst : k ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  have hsnd : k ≫ pullback.snd _ _ = g ≫ β := pullback.lift_snd _ _ _
  let r := fixedRestrict q i rfl β γ h
  have bot : IsPullback k g (pullback.snd _ _) β := by
    refine IsPullback.of_right ?_ hsnd (IsPullback.of_hasPullback _ _)
    rw [hfst]
    exact outer
  refine ⟨k, ?_, bot, hfst, hsnd⟩
  have comm : pullback.fst _ _ ≫ simplicialUndercategoryRelativeComparison i d q = r ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hfst, simplicialUndercategoryRelativeComparison_fst]
      simp [r, fixedRestrict, f]
    · rw [Category.assoc, Category.assoc, hsnd, simplicialUndercategoryRelativeComparison_snd]
      simp [r, fixedRestrict, g, pullback.condition, underPost]
  apply IsPullback.of_bot _ comm bot
  simp only [r, g, fixedRestrict, pullback.map, pullback.lift_snd, Category.comp_id,
    simplicialUndercategoryRelativeComparison_snd]
  exact IsPullback.of_hasPullback _ _

private theorem fixedRestrict_trivial {A B X Y V : SSet.{u}}
    {d : B ⟶ X} {c : A ⟶ X} (q : X ⟶ Y) (i : A ⟶ B) (w : i ≫ d = c)
    (β : V ⟶ simplicialUndercategory (d ≫ q))
    (γ : V ⟶ simplicialUndercategory (c ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q) i (𝟙 Y)
      (by simp [← w]) = γ)
    (ht : trivialKanFibrations (simplicialUndercategoryRelativeComparison i d q)) :
    trivialKanFibrations (fixedRestrict q i w β γ h) := by
  subst c
  obtain ⟨_, sq, _⟩ := fixedRestrict_pullback d q i β γ h
  exact trivialKanFibrations.of_isPullback sq ht

private theorem fixedRestrict_left {A B X Y V : SSet.{u}}
    {d : B ⟶ X} (q : X ⟶ Y) [InnerFibration q] (i : A ⟶ B) [Mono i]
    (β : V ⟶ simplicialUndercategory (d ≫ q))
    (γ : V ⟶ simplicialUndercategory ((i ≫ d) ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q) i (𝟙 Y) (by simp) = γ) :
    IsLeftFibration (fixedRestrict q i rfl β γ h) := by
  obtain ⟨_, sq, _⟩ := fixedRestrict_pullback d q i β γ h
  exact (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.of_isPullback sq
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison i d q)))

private noncomputable abbrev fixedTest {A B X Y V : SSet.{u}}
    (i : A ⟶ B) (d : B ⟶ X) (q : X ⟶ Y)
    (β : V ⟶ simplicialUndercategory (d ≫ q)) :=
  fixedRestrict q i (c := i ≫ d) rfl β _ rfl

private theorem fixedTest_square {A B A' B' X Y V : SSet.{u}}
    (i : A ⟶ B) (j : A' ⟶ B') [Mono i] [Mono j]
    (a : A ⟶ A') (b : B ⟶ B') (w : i ≫ b = a ≫ j)
    (d : B' ⟶ X) (q : X ⟶ Y) [InnerFibration q]
    (β : V ⟶ simplicialUndercategory (d ≫ q))
    (γ : V ⟶ simplicialUndercategory ((b ≫ d) ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q) b (𝟙 Y) (by simp) = γ)
    (hA : trivialKanFibrations (simplicialUndercategoryRelativeComparison a (j ≫ d) q))
    (hB : trivialKanFibrations (simplicialUndercategoryRelativeComparison b d q)) :
    trivialKanFibrations (fixedTest j d q β) ↔ trivialKanFibrations (fixedTest i (b ≫ d) q γ) := by
  have wa : a ≫ j ≫ d = i ≫ b ≫ d := by rw [← Category.assoc, ← w, Category.assoc]
  let t := fixedRestrict q b rfl β γ h
  let u := fixedRestrict q a wa
    (β ≫ simplicialUndercategoryChange (d ≫ q) j (𝟙 Y) (by simp))
    (γ ≫ simplicialUndercategoryChange ((b ≫ d) ≫ q) i (𝟙 Y) (by simp)) (by
      simp only [← h, Category.assoc, simplicialUndercategoryChange_comp]
      exact congrArg (β ≫ ·) (underChange_congr _ _ w.symm _ _))
  have sq : t ≫ fixedTest i (b ≫ d) q γ = fixedTest j d q β ≫ u := by
    apply pullback.hom_ext
    · simp only [t, u, fixedTest, fixedRestrict, pullback.map, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      exact congrArg (_ ≫ ·) (underChange_congr _ _ w _ _)
    · simp [t, u, fixedTest, fixedRestrict]
  exact trivialKanFibrations_iff_of_square sq (fixedRestrict_trivial _ _ _ _ _ _ hB)
    (fixedRestrict_trivial _ _ _ _ _ _ hA) (fixedRestrict_left _ _ _ _ _)
    (fixedRestrict_left _ _ _ _ _)


open CartesianMonoidalCategory (lift_snd lift_fst lift_whiskerLeft whiskerLeft_snd)

-- Restrict over a single prescribed cocone in the base, including its apex arrow.
private theorem fixedTest_inertCylinder {K C O V : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}}
    (hq : IsOperadFibration (q ≫ r) r q)
    (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ C)
    (hi : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsInertEdge (q ≫ r) (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H))
    (β : V ⟶ simplicialUndercategory (H ≫ q))
    (γ : ∀ i : Fin 2, V ⟶ simplicialUndercategory ((leftEndpoint i _ ≫ H) ≫ q))
    (h : ∀ i, β ≫ simplicialUndercategoryChange (H ≫ q) (leftEndpoint i _) (𝟙 O)
      (by simp) = γ i) :
    trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K)
      (leftEndpoint 1 _ ≫ H) q (γ 1)) ↔
    trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K)
      (leftEndpoint 0 _ ≫ H) q (γ 0)) := by
  have : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hc := fun x ↦ ((hq.isInertEdge_iff _).1 (hi x)).1
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let j : (Δ[1] : SSet.{u}) ⊗ K ⟶ (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K :=
    (Δ[1] : SSet.{u}) ◁ k
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let : Mono j := mono_whiskerLeft' _ k
  have w (i : Fin 2) : k ≫ leftEndpoint i (simplicialRightCone K) = leftEndpoint i K ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, leftEndpoint, lift_fst, j, whiskerLeft_fst]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (k ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from K)]
    · simp only [Category.assoc, leftEndpoint, lift_snd, j, whiskerLeft_snd,
        Category.comp_id]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have hBase : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (leftEndpoint 1 K) (j ≫ H) q) := by
    apply trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
    intro x
    have eq : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ j =
        lift (𝟙 _) (SSet.const (k.app (op ⦋0⦌) x)) := by
      dsimp only [j]
      rw [lift_whiskerLeft, SSet.const_comp]
    rw [← Category.assoc, eq]
    exact hc _
  have h₀ := fixedTest_square k j (leftEndpoint 1 K) (leftEndpoint 1 _) (w 1)
    H q β (γ 1) (h 1) hBase
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
      _ _ hc)
  have h₁ := fixedTest_square k j (leftEndpoint 0 K) (leftEndpoint 0 _) (w 0)
    H q β (γ 0) (h 0)
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
      (isRightAnodyne_incl₁ _) _ _)
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
      (isRightAnodyne_incl₁ _) _ _)
  exact h₀.symm.trans h₁


-- Pull back once more to the prescribed unary comparison vertex.
private theorem fiber_of_fixedTest {K C O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (c : simplicialRightCone K ⟶ C)
    (t : (Δ[0] : SSet.{u}) ⟶ _)
    (ht : trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K) c q
      ((t ≫ unaryTargetInclusion r q c) ≫ pullback.snd _ _))) :
    HasSimplicialHomotopyInverse (terminal.from (pullback (unaryComparison r q c) t)) := by
  let i := simplicialRightConeDiagram.app K
  let v := unaryTargetInclusion r q c
  let β := (t ≫ v) ≫ pullback.snd _ _
  let f := simplicialUndercategoryRelativeComparison i c q
  obtain ⟨k, sq, bot, _⟩ := fixedRestrict_pullback c q i β _ rfl
  let a := bot.lift (t ≫ v) (𝟙 _) (by rw [Category.id_comp])
  have ha : a ≫ k = t ≫ v := bot.lift_fst _ _ _
  let p := pullback.snd f v
  let b := pullback.fst p t ≫ pullback.fst f v
  have outer : IsPullback b (pullback.snd p t) f (a ≫ k) := by
    rw [ha]
    exact (IsPullback.of_hasPullback p t).paste_horiz (IsPullback.of_hasPullback f v)
  let l := sq.lift b (pullback.snd p t ≫ a) (outer.w.trans (Category.assoc _ _ _).symm)
  have small : IsPullback l (pullback.snd p t) (fixedTest i c q β) a := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    dsimp only [l]
    rw [IsPullback.lift_fst]
    exact outer
  have hf := trivialKanFibrations.of_isPullback small ht
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms, show terminal.from (pullback p t) =
    pullback.snd p t ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ hf (MorphismProperty.of_isIso _ _)


-- Over a prescribed base cocone, changing the ambient category by
-- pullback does not change the space of its lifts.
private theorem fixedBaseIso {A X X' Y Y' V : SSet.{u}}
    {v : X' ⟶ X} {q' : X' ⟶ Y'} {q : X ⟶ Y} {w : Y' ⟶ Y}
    (sq : IsPullback v q' q w) (d : A ⟶ X') (c : A ⟶ X) (e : d ≫ v = c)
    (β : V ⟶ simplicialUndercategory (d ≫ q'))
    (γ : V ⟶ simplicialUndercategory (c ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q') (𝟙 A) w
      (by simp [← e, sq.w]) = γ) :
    ∃ f : pullback (underPost d q') β ⟶ pullback (underPost c q) γ,
      IsIso f ∧ f ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        simplicialUndercategoryChange d (𝟙 A) v (by simp [e]) ∧
      f ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst c
  let b := simplicialUndercategoryChange (r := (d ≫ v) ≫ q) (d ≫ q') (𝟙 A) w (by simp [sq.w])
  have pb : IsPullback (underPost d v) (underPost d q') (underPost (d ≫ v) q) b := by
    have aux {z : A ⟶ Y} (hz : d ≫ v ≫ q = z) : IsPullback (underPost d v) (underPost d q')
        (simplicialUndercategoryChange (r := z) (d ≫ v) (𝟙 A) q (by simp [← hz]))
        (simplicialUndercategoryChange (r := z) (d ≫ q') (𝟙 A) w (by simp [← hz, sq.w])) := by
      subst z
      refine IsPullback.of_iso_pullback ⟨?_⟩ (simplicialUndercategoryPullbackIso sq d)
        (simplicialUndercategoryPullbackIso_hom_fst _ _)
        (simplicialUndercategoryPullbackIso_hom_snd _ _)
      have h₁ := simplicialUndercategoryPullbackIso_hom_fst sq d
      have h₂ := simplicialUndercategoryPullbackIso_hom_snd sq d
      dsimp only [underPost]
      rw [← h₁, ← h₂]
      simp only [Category.assoc, pullback.condition]
    exact aux (Category.assoc d v q).symm
  have outer := (IsPullback.of_hasPullback _ β).paste_horiz pb
  change β ≫ b = γ at h
  rw [h] at outer
  let f := pullback.lift _ _ outer.w
  have hf : IsPullback f (pullback.snd _ _) (pullback.snd _ _) (𝟙 V) := by
    refine IsPullback.of_right ?_ (by simp [f]) (IsPullback.of_hasPullback _ _)
    simp only [f, pullback.lift_fst, Category.id_comp]
    exact outer
  exact ⟨f, hf.isIso_fst_of_isIso, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

private theorem fixedTest_baseChange {A B X X' Y Y' V : SSet.{u}}
    {v : X' ⟶ X} {q' : X' ⟶ Y'} {q : X ⟶ Y} {w : Y' ⟶ Y}
    (sq : IsPullback v q' q w) (i : A ⟶ B) (d : B ⟶ X') (c : B ⟶ X) (e : d ≫ v = c)
    (β : V ⟶ simplicialUndercategory (d ≫ q'))
    (γ : V ⟶ simplicialUndercategory (c ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ q') (𝟙 B) w
      (by simp [← e, sq.w]) = γ) :
    trivialKanFibrations (fixedTest i d q' β) ↔ trivialKanFibrations (fixedTest i c q γ) := by
  obtain ⟨f, hf, hf₁, hf₂⟩ := fixedBaseIso sq d c e β γ h
  obtain ⟨g, hg, hg₁, hg₂⟩ := fixedBaseIso sq (i ≫ d) (i ≫ c) (by rw [Category.assoc, e])
    (β ≫ simplicialUndercategoryChange (d ≫ q') i (𝟙 Y') (by simp))
    (γ ≫ simplicialUndercategoryChange (c ≫ q) i (𝟙 Y) (by simp)) (by
      simp only [← h, Category.assoc, simplicialUndercategoryChange_comp, Category.id_comp,
        Category.comp_id])
  have hsq : f ≫ fixedTest i c q γ = fixedTest i d q' β ≫ g := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hg₁, fixedTest, fixedRestrict, pullback.map, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rw [← Category.assoc f, hf₁, Category.assoc]
      simp only [simplicialUndercategoryChange_comp, Category.id_comp, Category.comp_id]
    · simp [hg₂, hf₂, fixedTest, fixedRestrict]
  exact trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk (asIso f) (asIso g) hsq)


-- A test with a prescribed projected cocone needs only the restriction
-- to targets over its tip.
private theorem fixedTest_of_targets {A B X Y V W T : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {m : V ⟶ W} {q : X ⟶ Y}
    (pb : IsPullback v m q w) (i : A ⟶ B) (d : B ⟶ X)
    (β : T ⟶ simplicialUndercategory (d ≫ q)) (u : T ⟶ W)
    (h : β ≫ simplicialUndercategoryProjection _ = u ≫ w)
    (ht : trivialKanFibrations (restrictedComparison i d q v)) :
    trivialKanFibrations (fixedTest i d q β) := by
  obtain ⟨k, hk, _, _, hs⟩ := fixedRestrict_pullback d q i β _ rfl
  let π := relativeSimplicialUndercategoryProjection i d q
  have eq : π ≫ q = pullback.snd _ _ ≫ simplicialUndercategoryProjection (d ≫ q) := by
    have e := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ d ≫ q))
      (pullback.condition (f := simplicialUndercategoryChange (r := i ≫ d ≫ q)
        (i ≫ d) (𝟙 A) q (by simp)) (g := underRestrict i (d ≫ q)))
    simpa only [π, relativeSimplicialUndercategoryProjection, Category.assoc, underRestrict,
      simplicialUndercategoryChange_projection, Category.comp_id] using e
  have he : (k ≫ π) ≫ q = (pullback.snd _ _ ≫ u) ≫ w := by
    simp only [Category.assoc, eq]
    rw [← Category.assoc k, hs, Category.assoc _ β, h]
  let a := pullback.lift k (pb.lift _ _ he) (pb.lift_fst _ _ _).symm
  have ha : a ≫ pullback.fst π v = k := pullback.lift_fst _ _ _
  have sq := isPullback_overPullbackMap _
    (simplicialUndercategoryRelativeComparison_projection i d q) v
  let l := sq.lift (pullback.fst _ _) (fixedTest i d q β ≫ a) (by
    rw [Category.assoc, ha]
    exact hk.w)
  have s : IsPullback l (fixedTest i d q β) (restrictedComparison i d q v) a := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    dsimp only [l]
    rw [IsPullback.lift_fst, ha]
    exact hk
  exact trivialKanFibrations.of_isPullback s ht

private noncomputable abbrev unaryPoint : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))

-- Use the weak comparison on the retained cone for a base cocone that
-- lies in the active subcategory and has unary tip.
private theorem fixedTest_of_retainedActive {K C O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (A : C.Subcomplex) (B : O.Subcomplex)
    (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : pullback (q ≫ r) unaryPoint ⟶ (A : SSet.{u})) (hv : v ≫ A.ι = pullback.fst _ _)
    (w : pullback r unaryPoint ⟶ (B : SSet.{u})) (hw : w ≫ B.ι = pullback.fst _ _)
    (m : pullback (q ≫ r) unaryPoint ⟶ pullback r unaryPoint)
    (hm : m ≫ w = v ≫ qA) (d : simplicialRightCone K ⟶ (A : SSet.{u}))
    (ht : trivialKanFibrations (activeTargetMap m hm d))
    (β : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (d ≫ qA))
    (γ : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory ((d ≫ A.ι) ≫ q))
    (h : β ≫ simplicialUndercategoryChange (d ≫ qA) (𝟙 _) B.ι
      (by simp [hqA]) = γ)
    (hu : γ ≫ simplicialUndercategoryProjection _ ≫ r = unaryPoint) :
    trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K) (d ≫ A.ι) q γ) := by
  have pb : IsPullback A.ι qA q B.ι := by
    subst A B
    exact isPullback_activeSub r q qA hqA
  have pv : IsPullback v m qA w := by
    refine IsPullback.of_right ?_ hm.symm pb
    rw [hv, hw]
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback r unaryPoint)
    · rw [show m ≫ pullback.snd r unaryPoint = pullback.snd (q ≫ r) unaryPoint from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact IsPullback.of_hasPullback _ _
    · rw [← hv, ← hw, Category.assoc, ← hqA, ← Category.assoc v, ← hm, Category.assoc]
  have hβ : (β ≫ simplicialUndercategoryProjection _) ≫ B.ι =
      γ ≫ simplicialUndercategoryProjection _ := by
    rw [← h, Category.assoc, Category.assoc, simplicialUndercategoryChange_projection]
  let u := pullback.lift (γ ≫ simplicialUndercategoryProjection _) (𝟙 _)
    (show (γ ≫ simplicialUndercategoryProjection _) ≫ r = 𝟙 _ ≫ unaryPoint by
      rw [Category.assoc, hu, Category.id_comp])
  have he : β ≫ simplicialUndercategoryProjection _ = u ≫ w := by
    apply (cancel_mono B.ι).1
    rw [hβ, Category.assoc u, hw, pullback.lift_fst]
  exact (fixedTest_baseChange pb _ _ _ rfl β γ h).mp
    (fixedTest_of_targets pv _ _ β u he ((trivialKanFibrations_targets_iff m hm _ d).mp ht))


open CartesianMonoidalCategory (whiskerRight_fst whiskerRight_snd)

-- Glue the initial projected cocone to its prescribed apex triangle
-- before extending over the whole cylinder.
private theorem extendProjectedUnion {A B D P Z O : SSet.{u}} [O.Quasicategory]
    {i : A ⟶ B} {j : A ⟶ D} {a : B ⟶ P} {b : D ⟶ P} (po : IsPushout i j a b)
    {k : P ⟶ Z} (hk : IsRightAnodyne k) (H : Z ⟶ O)
    {l : B ⟶ Z} {r : D ⟶ Z} (hl : a ≫ k = l) (hr : b ≫ k = r)
    (x : (Δ[0] : SSet.{u}) ⟶ O)
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (l ≫ H))
    (t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (r ≫ H))
    (hs : s ≫ simplicialUndercategoryProjection _ = x)
    (ht : t ≫ simplicialUndercategoryProjection _ = x)
    (w : i ≫ l = j ≫ r)
    (h : s ≫ underRestrict i (l ≫ H) =
      t ≫ simplicialUndercategoryChange (r ≫ H) j (𝟙 O)
        (by simp only [Category.comp_id, ← Category.assoc, w])) :
    ∃ u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory H,
      u ≫ underRestrict l H = s ∧ u ≫ underRestrict r H = t := by
  have ha : a ≫ k ≫ H = l ≫ H := by rw [← Category.assoc, hl]
  have hb : b ≫ k ≫ H = r ≫ H := by rw [← Category.assoc, hr]
  have hj : j ≫ r ≫ H = i ≫ l ≫ H := by rw [← Category.assoc, ← w, Category.assoc]
  have pb := isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout po ha hb rfl hj x
  let s' := pullback.lift s (𝟙 _) (hs.trans (Category.id_comp x).symm)
  let t' := pullback.lift t (𝟙 _) (ht.trans (Category.id_comp x).symm)
  have e : s' ≫ simplicialUndercategoryFiberRestrictTo (l ≫ H) i rfl x =
      t' ≫ simplicialUndercategoryFiberRestrictTo (r ≫ H) j hj x := by
    apply pullback.hom_ext
    · delta simplicialUndercategoryFiberRestrictTo
      simpa only [s', t', Category.assoc,
        simplicialUndercategoryFiberChange_fst, pullback.lift_fst_assoc, underRestrict] using h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let u := pb.lift s' t' e
  let f := u ≫ pullback.fst _ _
  obtain ⟨g, hg, _⟩ := exists_isRightAnodyne_section
    (trivialKanFibrations_simplicialUndercategoryRestrict k hk H)
  have eq {L : SSet.{u}} (m : L ⟶ P) (n : L ⟶ Z) (hm : m ≫ k = n)
      (y : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber (n ≫ H) x)
      (hy : u ≫ simplicialUndercategoryFiberRestrictTo (k ≫ H) m
        (by rw [← Category.assoc, hm]) x = y) :
      (f ≫ g) ≫ underRestrict n H = y ≫ pullback.fst _ _ := by
    have hn : underRestrict n H = underRestrict k H ≫
        simplicialUndercategoryChange (k ≫ H) m (𝟙 O) (r := n ≫ H)
          (by simp [← hm]) := by
      simp only [simplicialUndercategoryChange_comp, Category.comp_id]
      exact underChange_congr _ _ hm.symm _ _
    rw [hn, ← Category.assoc, Category.assoc f, show g ≫ underRestrict k H = 𝟙 _ from hg,
      Category.comp_id, ← hy, Category.assoc u (simplicialUndercategoryFiberRestrictTo _ _ _ _)]
    delta simplicialUndercategoryFiberRestrictTo
    rw [simplicialUndercategoryFiberChange_fst]
    exact Category.assoc _ _ _
  exact ⟨f ≫ g, (eq a l hl s' (pb.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _),
    (eq b r hr t' (pb.lift_snd _ _ _)).trans (pullback.lift_fst _ _ _)⟩

private theorem projectedUnionShape (K : SSet.{u}) :
    ∃ (P : SSet.{u}) (a : simplicialRightCone K ⟶ P) (b : (Δ[1] : SSet.{u}) ⟶ P)
      (k : P ⟶ Δ[1] ⊗ simplicialRightCone K),
      IsPushout (simplicialRightConePoint.app K) (stdSimplex.δ 1) a b ∧
      IsRightAnodyne k ∧ a ≫ k = leftEndpoint 1 _ ∧ b ≫ k = coneApexEdge K := by
  let v := simplicialRightConePoint.app K
  let d := (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let p := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) d v
  have hv : LeanFormalizations.Quasicategories.rightAnodyneExtensions v :=
    LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K
  have hk := (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_cartesianPushoutProduct hv p)
  let R := simplicialRightCone K
  have iso (X : SSet.{u}) : IsIso (snd (Δ[0] : SSet.{u}) X) :=
    (BinaryFan.isLimit_iff_isIso_snd stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct _ _⟩
  have : IsIso (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct _ _⟩
  have : IsIso (snd (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) := iso _
  let a := inv (snd (Δ[0] : SSet.{u}) R) ≫ p.inr
  let b := inv (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})) ≫ p.inl
  refine ⟨_, a, b, p.ι, ?_, hk, ?_, ?_⟩
  · refine p.isPushout.flip.of_iso (asIso (snd (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})))
      (asIso (snd (Δ[0] : SSet.{u}) R)) (asIso (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})))
      (Iso.refl _) ?_ ?_ (by simp [a]) (by simp [b])
    · exact whiskerLeft_snd _ _
    · change (d ▷ (Δ[0] : SSet.{u})) ≫ fst _ _ = snd _ _ ≫ d
      rw [whiskerRight_fst, stdSimplex.isTerminalObj₀.hom_ext (fst _ _) (snd _ _)]
  · apply (cancel_epi (snd (Δ[0] : SSet.{u}) R)).1
    dsimp only [a]
    rw [← Category.assoc, IsIso.hom_inv_id_assoc, p.inr_ι]
    change d ▷ R = snd _ _ ≫ leftEndpoint 1 R
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ d) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  · apply (cancel_epi (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))).1
    dsimp only [b]
    rw [← Category.assoc, IsIso.hom_inv_id_assoc, p.inl_ι]
    change (Δ[1] : SSet.{u}) ◁ v = fst _ _ ≫ coneApexEdge K
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, ← Category.assoc]
      exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)


private theorem triangleJoinFace (i : Fin 2) :
    simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌, h] at hnat
  exact hnat

open HigherToposTheory.NerveSimplices in
set_option backward.isDefEq.respectTransparency false in
private theorem projectedApexTriangle {O B : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (d : B ⟶ O)
    (v : (Δ[0] : SSet.{u}) ⟶ B) (g : (Δ[1] : SSet.{u}) ⟶ O)
    (hg : IsCocartesianEdge r g) (hw : stdSimplex.δ 1 ≫ g = v ≫ d)
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory d)
    {L M N : FinitePointed.{u}} (p : L ⟶ M) (a : M ⟶ N)
    (hp : g ≫ r = edge p)
    (hs : (simplicialUndercategoryHomEquiv (v ≫ d ≫ r) Δ[0]
      (s ≫ simplicialUndercategoryChange d v r rfl)).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge (p ≫ a)) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory g,
      s ≫ underRestrict v d = t ≫ simplicialUndercategoryChange g (stdSimplex.δ 1)
        (𝟙 O) (by rw [Category.comp_id, hw]) ∧
      (simplicialUndercategoryHomEquiv (stdSimplex.δ 0 ≫ g ≫ r) Δ[0]
        (t ≫ simplicialUndercategoryChange g (stdSimplex.δ 0) r rfl)).val =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge a := by
  let z := simplicialUndercategoryHomEquiv (v ≫ d) Δ[0] (s ≫ underRestrict v d)
  let f := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ z.val
  have hf : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f := by
    dsimp only [f]
    refine hw.trans (z.property.symm.trans ?_)
    erw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have hfr : f ≫ r = edge (p ≫ a) := by
    have hz : z.val ≫ r = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge (p ≫ a) := by
      rw [← hs]
      simp only [z, underRestrict, simplicialUndercategoryHomEquiv_change, Category.comp_id,
        Category.assoc]
    dsimp only [f]
    erw [Category.assoc, hz, Iso.inv_hom_id_assoc]
  obtain ⟨σ, h₂, h₁, hσ⟩ := exists_triangle_of_isCocartesianEdge hg f hf (triangle p a)
    ((triangle_face01 p a).trans hp.symm) ((triangle_face02 p a).trans hfr.symm)
  have hl : simplicialJoinInl _ _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ σ = g := by
    erw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) from by decide]
    exact h₂
  let t := (simplicialUndercategoryHomEquiv g Δ[0]).symm ⟨_, hl⟩
  refine ⟨t, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change z.val = _
    dsimp only [t]
    erw [simplicialUndercategoryHomEquiv_change g, Equiv.apply_symm_apply, Category.comp_id,
      ← Category.assoc, triangleJoinFace, Category.assoc]
    change _ = _ ≫ stdSimplex.δ (1 : Fin 3) ≫ σ
    rw [h₁]
    exact (Iso.hom_inv_id_assoc _ _).symm
  · dsimp only [t]
    erw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
    simp only [Category.assoc, hσ]
    erw [← Category.assoc, triangleJoinFace, Category.assoc]


private theorem apexEndpoint (K : SSet.{u}) (i : Fin 2) :
    simplicialRightConePoint.app K ≫ leftEndpoint i _ = stdSimplex.δ i ≫ coneApexEdge K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [leftEndpoint, coneApexEdge, Category.assoc, lift_fst, Category.comp_id]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (simplicialRightConePoint.app K ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  · simp only [leftEndpoint, coneApexEdge, Category.assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
    exact (Category.id_comp _).symm

open HigherToposTheory.NerveSimplices in
private theorem projectedExtension {O K : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ O)
    (hg : IsCocartesianEdge r (coneApexEdge K ≫ H))
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (leftEndpoint 1 _ ≫ H))
    {L M N : FinitePointed.{u}} (p : L ⟶ M) (a : M ⟶ N)
    (hp : (coneApexEdge K ≫ H) ≫ r = edge p)
    (hs : (simplicialUndercategoryHomEquiv
        (simplicialRightConePoint.app K ≫ (leftEndpoint 1 _ ≫ H) ≫ r) Δ[0]
        (s ≫ simplicialUndercategoryChange _ (simplicialRightConePoint.app K) r rfl)).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge (p ≫ a)) :
    ∃ u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory H,
      u ≫ underRestrict (leftEndpoint 1 _) H = s ∧
      (simplicialUndercategoryHomEquiv
        (simplicialRightConePoint.app K ≫ (leftEndpoint 0 _ ≫ H) ≫ r) Δ[0]
        ((u ≫ underRestrict (leftEndpoint 0 _) H) ≫
          simplicialUndercategoryChange _ (simplicialRightConePoint.app K) r rfl)).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge a := by
  let v := simplicialRightConePoint.app K
  let g := coneApexEdge K ≫ H
  have hw : stdSimplex.δ 1 ≫ g = v ≫ leftEndpoint 1 _ ≫ H := by
    rw [← Category.assoc v, apexEndpoint, Category.assoc]
  obtain ⟨t, he, ht⟩ := projectedApexTriangle r _ v g hg hw s p a hp hs
  have htip : s ≫ simplicialUndercategoryProjection _ = t ≫ simplicialUndercategoryProjection _ := by
    have h := congrArg (· ≫ simplicialUndercategoryProjection _) he
    simpa only [Category.assoc, underRestrict, simplicialUndercategoryChange_projection,
      Category.comp_id] using h
  obtain ⟨P, b, c, k, po, hk, hb, hc⟩ := projectedUnionShape K
  obtain ⟨u, hu, hu'⟩ := extendProjectedUnion po hk H hb hc _ s t htip rfl (apexEndpoint K 1) he
  refine ⟨u, hu, ?_⟩
  have hcomp : stdSimplex.δ 0 ≫ g ≫ r = v ≫ (leftEndpoint 0 _ ≫ H) ≫ r := by
    simp only [v, g, Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)) (coneApexEdge K),
      ← apexEndpoint]
  have aux {d : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
      (e : stdSimplex.δ 0 ≫ g ≫ r = d) :
      (simplicialUndercategoryHomEquiv d Δ[0]
        (t ≫ simplicialUndercategoryChange g (stdSimplex.δ 0) r e)).val =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge a := by
    subst d
    exact ht
  refine Eq.trans ?_ (aux hcomp)
  congr 2
  simp only [← hu', Category.assoc, underRestrict, g, simplicialUndercategoryChange_comp]
  exact congrArg (u ≫ ·) (underChange_congr _ _ (apexEndpoint K 0) _ _)


private noncomputable abbrev joinedLeg {D : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ D) :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone D :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (x ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem legToApex {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K,
      stdSimplex.δ 1 ≫ l = x ∧ stdSimplex.δ 0 ≫ l = simplicialRightConePoint.app K := by
  rcases simplicialJoin_vertex_cases x with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨joinedLeg z, ?_, ?_⟩
    · dsimp only [joinedLeg]
      erw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_naturality]
      exact hz.symm
    · dsimp only [joinedLeg]
      erw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality, Category.id_comp]
      rfl
  · rw [stdSimplex.isTerminalObj₀.hom_ext z (𝟙 _), Category.id_comp] at hz
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ x, ?_, ?_⟩
    · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
    · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
      exact hz

private abbrev isActiveMap (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ activeArity f

open HigherToposTheory.NerveSimplices in
set_option maxHeartbeats 600000 in
private theorem activeLegs {K : SSet.{u}}
    (D : simplicialRightCone (simplicialRightCone K) ⟶ FinitePointed.nerve.{u})
    (hd : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K,
      isActiveMap (e ≫ simplicialRightConeDiagram.app _ ≫ D))
    (ha : isActiveMap (joinedLeg (simplicialRightConePoint.app K) ≫ D))
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :
    isActiveMap (joinedLeg x ≫ D) := by
  obtain ⟨l, h₁, h₀⟩ := legToApex x
  let σ := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
    simplicialJoinBifunctor.map (l ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ D
  have face (i : Fin 2) : stdSimplex.δ i.castSucc ≫ σ = joinedLeg (stdSimplex.δ i ≫ l) ≫ D := by
    apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    dsimp only [σ, joinedLeg]
    erw [← Category.assoc, ← triangleJoinFace, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have line : stdSimplex.δ 2 ≫ σ = l ≫ simplicialRightConeDiagram.app _ ≫ D := by
    have hf : stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl Δ[1] Δ[0] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom).1
      erw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      exact congrArg SSet.stdSimplex.map (by decide)
    dsimp only [σ]
    erw [← Category.assoc, hf, ← Category.assoc, simplicialJoinInl_naturality l (𝟙 (Δ[0] : SSet.{u})), Category.assoc]
  have f₀ := face 0
  have f₁ := face 1
  rw [h₀] at f₀
  rw [h₁] at f₁
  obtain ⟨M, N, P, f, g, hfg⟩ := triangle_exists (C := FinitePointed.{u}) σ
  rw [← hfg, triangle_face01] at line
  change stdSimplex.δ (0 : Fin 3) ≫ σ = _ at f₀
  change stdSimplex.δ (1 : Fin 3) ≫ σ = _ at f₁
  rw [← hfg, triangle_face12] at f₀
  rw [← hfg, triangle_face02] at f₁
  have hf : activeArity f := (FactorizationSystems.exists_nerveEdge_iff (W := activeArity.{u})).1
    ((congrArg isActiveMap line).mpr (hd l))
  have hg : activeArity g := (FactorizationSystems.exists_nerveEdge_iff (W := activeArity.{u})).1
    ((congrArg isActiveMap f₀).mpr ha)
  exact ⟨M, P, f ≫ g, f₁.symm, FinitePointed.active_comp _ _ _ f g hf hg⟩

-- Every edge of the extended cocone is active. The mixed edges factor
-- through the apex, including when the original index is empty.
private theorem activeExtension_range {K O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    (B : O.Subcomplex) (hB : B = activeSub r)
    (d : simplicialRightCone K ⟶ (B : SSet.{u}))
    (F : simplicialRightCone (simplicialRightCone K) ⟶ O)
    (hF : simplicialRightConeDiagram.app _ ≫ F = d ≫ B.ι)
    (ha : isActiveMap (joinedLeg (simplicialRightConePoint.app K) ≫ F ≫ r)) :
    SSet.Subcomplex.range F ≤ B := by
  subst B
  have hd (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) :
      isActiveMap (e ≫ simplicialRightConeDiagram.app _ ≫ F ≫ r) := by
    let x := SSet.yonedaEquiv (e ≫ d)
    have h := (mem_activeSub_iff r x.val).1 x.property (𝟙 _)
    simp only [op_id, Functor.map_id_apply] at h
    have hx : SSet.yonedaEquiv.symm x.val = (e ≫ d) ≫ (activeSub r).ι := by
      have h' := SSet.yonedaEquiv_symm_comp x (activeSub r).ι
      rw [show SSet.yonedaEquiv.symm x = e ≫ d from Equiv.symm_apply_apply _ _] at h'
      exact h'.symm
    rw [hx, Category.assoc, Category.assoc] at h
    erw [← Category.assoc (simplicialRightConeDiagram.app _) F, hF, Category.assoc]
    exact h
  rintro n _ ⟨z, rfl⟩
  apply (mem_activeSub_iff r _).2
  intro α
  rw [← NatTrans.naturality_apply, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  generalize (simplicialRightCone (simplicialRightCone K)).map α.op z = σ
  rcases simplicialJoin_edge_cases σ with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨x, y, rfl⟩
  · erw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    exact hd _
  · erw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    obtain ⟨M, hM⟩ := NerveSimplices.point_surjective (simplicialJoinInr (simplicialRightCone K) Δ[0] ≫ F ≫ r)
    refine ⟨M, M, 𝟙 M, ?_, rfl⟩
    erw [← hM, show NerveSimplices.point M = SSet.const (ComposableArrows.mk₀ M) from
      SSet.yonedaEquiv_symm_zero _, SSet.comp_const]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm).symm
  · erw [Equiv.symm_apply_apply, stdSimplex.isTerminalObj₀.hom_ext (SSet.const y) (𝟙 _)]
    exact activeLegs (F ≫ r) hd ha (SSet.const x)


-- Lift the terminal projected cocone itself, keeping its prescribed tip.
open HigherToposTheory.NerveSimplices in
set_option backward.isDefEq.respectTransparency false in
private theorem terminalActiveLift {K O : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (B : O.Subcomplex) (hB : B = activeSub r)
    (d : simplicialRightCone K ⟶ (B : SSet.{u})) (c : simplicialRightCone K ⟶ O)
    (e : d ≫ B.ι = c) (γ : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory c)
    {M : FinitePointed.{u}} (a : M ⟶ FinitePointed.obj 1) (ha : activeArity a)
    (h : (simplicialUndercategoryHomEquiv (simplicialRightConePoint.app K ≫ c ≫ r) Δ[0]
      (γ ≫ simplicialUndercategoryChange c (simplicialRightConePoint.app K) r rfl)).val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge a) :
    (∃ β : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory d,
      β ≫ simplicialUndercategoryChange d (𝟙 _) B.ι (by simp [e]) = γ) ∧
      γ ≫ simplicialUndercategoryProjection c ≫ r = unaryPoint := by
  let v := simplicialRightConePoint.app K
  let z := simplicialUndercategoryHomEquiv c Δ[0] γ
  let F : simplicialRightCone (simplicialRightCone K) ⟶ O := z.val
  have hF : simplicialRightConeDiagram.app _ ≫ F = d ≫ B.ι := z.property.trans e.symm
  have hx : joinedLeg v ≫ F ≫ r = edge a := by
    rw [simplicialUndercategoryHomEquiv_change] at h
    dsimp only [joinedLeg, F, z, v]
    erw [Category.assoc, h, Iso.inv_hom_id_assoc]
  have hf := activeExtension_range r B hB d F hF ⟨_, _, a, hx, ha⟩
  let G := SSet.Subcomplex.lift F hf
  have hG : G ≫ B.ι = F := SSet.Subcomplex.lift_ι _ _
  have hl : simplicialJoinInl _ _ ≫ G = d := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, hG]
    exact hF
  constructor
  · refine ⟨(simplicialUndercategoryHomEquiv d Δ[0]).symm ⟨G, hl⟩, ?_⟩
    apply (simplicialUndercategoryHomEquiv c Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact hG
  · have ht := congrArg (simplicialJoinInr Δ[0] Δ[0] ≫ ·) h
    have hr : simplicialJoinInr Δ[0] Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge a = unaryPoint := by
      erw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        edge_target]
      exact SSet.yonedaEquiv_symm_zero _
    refine Eq.trans ?_ (ht.trans hr)
    refine Eq.trans ?_ (simplicialUndercategoryProjection_homEquiv _
      (γ ≫ simplicialUndercategoryChange c (simplicialRightConePoint.app K) r rfl))
    simp only [Category.assoc, simplicialUndercategoryChange_projection]


open HigherToposTheory.NerveSimplices in
private abbrev projectsAtApex {O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    {d : simplicialRightCone K ⟶ O}
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory d)
    {M N : FinitePointed.{u}} (f : M ⟶ N) :=
  (simplicialUndercategoryHomEquiv (simplicialRightConePoint.app K ≫ d ≫ r) Δ[0]
    (s ≫ simplicialUndercategoryChange d (simplicialRightConePoint.app K) r rfl)).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edge f

private theorem projectedExtensionAlong {O K : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ O)
    (hg : IsCocartesianEdge r (coneApexEdge K ≫ H))
    {d c : simplicialRightCone K ⟶ O}
    (hd : leftEndpoint 1 _ ≫ H = d) (hc : leftEndpoint 0 _ ≫ H = c)
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory d)
    {L M N : FinitePointed.{u}} (p : L ⟶ M) (a : M ⟶ N)
    (hp : (coneApexEdge K ≫ H) ≫ r = nerveEdge p) (hs : projectsAtApex r s (p ≫ a)) :
    ∃ u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory H,
      u ≫ simplicialUndercategoryChange H (leftEndpoint 1 _) (𝟙 O)
        (by rw [Category.comp_id, hd]) = s ∧
      projectsAtApex r (u ≫ simplicialUndercategoryChange (r := c) H (leftEndpoint 0 _)
        (𝟙 O) (by rw [Category.comp_id, hc])) a := by
  subst d c
  exact projectedExtension r H hg s p a hp hs

-- Transfer a single prescribed unary test, without requiring the apex
-- inert projection to be an equivalence.
private theorem inertFixedTest {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}} (hq : IsOperadFibration (q ≫ r) r q)
    (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ C)
    (hi : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsInertEdge (q ≫ r) (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H))
    {d c : simplicialRightCone K ⟶ C}
    (hd : leftEndpoint 1 _ ≫ H = d) (hc : leftEndpoint 0 _ ≫ H = c)
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (d ≫ q))
    {L M : FinitePointed.{u}} (p : L ⟶ M) (a : M ⟶ FinitePointed.obj 1)
    (hp : (coneApexEdge K ≫ H ≫ q) ≫ r = nerveEdge p) (hs : projectsAtApex r s (p ≫ a))
    (ht : ∀ t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (c ≫ q),
      projectsAtApex r t a →
      trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K) c q t)) :
    trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K) d q s) := by
  subst d c
  have hg : IsCocartesianEdge r (coneApexEdge K ≫ H ≫ q) := by
    rw [← Category.assoc, coneApexEdge_eq]
    exact ((hq.isInertEdge_iff _).1 (hi _)).2.2
  obtain ⟨u, hu, he⟩ := projectedExtensionAlong r (H ≫ q) hg (Category.assoc _ _ _).symm
    (Category.assoc (leftEndpoint 0 _) H q).symm s p a hp hs
  let γ := fun i : Fin 2 ↦ u ≫ simplicialUndercategoryChange
    (r := (leftEndpoint i _ ≫ H) ≫ q) (H ≫ q) (leftEndpoint i _) (𝟙 O) (by simp)
  rw [← hu]
  exact (fixedTest_inertCylinder hq H hi u γ (fun _ ↦ rfl)).mpr (ht (γ 0) he)

private theorem retainedFixedTest {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hq : IsOperadFibration (q ≫ r) r q)
    (A : C.Subcomplex) (B : O.Subcomplex)
    (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : pullback (q ≫ r) unaryPoint ⟶ (A : SSet.{u})) (hv : v ≫ A.ι = pullback.fst _ _)
    (w : pullback r unaryPoint ⟶ (B : SSet.{u})) (hw : w ≫ B.ι = pullback.fst _ _)
    (m : pullback (q ≫ r) unaryPoint ⟶ pullback r unaryPoint)
    (hm : m ≫ w = v ≫ qA) (d : simplicialRightCone K ⟶ (A : SSet.{u}))
    (ht : trivialKanFibrations (activeTargetMap m hm d))
    (c : simplicialRightCone K ⟶ C)
    (s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (c ≫ q))
    {L M : FinitePointed.{u}} (p : L ⟶ M) (a : M ⟶ FinitePointed.obj 1)
    (ha : activeArity a) (hs : projectsAtApex r s (p ≫ a))
    (H : simplicialRightCone K ⊗ Δ[1] ⟶ C)
    (hx : ι₀ ≫ H = c) (hy : ι₁ ≫ H = d ≫ A.ι)
    (hi : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsInertEdge (q ≫ r) (lift (SSet.const x) (𝟙 _) ≫ H))
    (hp : lift (SSet.const (simplicialRightConeVertex K)) (𝟙 _) ≫ H ≫ q ≫ r = nerveEdge p) :
    trivialKanFibrations (fixedTest (simplicialRightConeDiagram.app K) c q s) := by
  let J := (β_ (Δ[1] : SSet.{u}) (simplicialRightCone K)).hom ≫ H
  have h₀ : leftEndpoint 1 _ ≫ J = c := by
    dsimp only [leftEndpoint, J]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
    exact hx
  have h₁ : leftEndpoint 0 _ ≫ J = d ≫ A.ι := by
    dsimp only [leftEndpoint, J]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact hy
  have hJ (x : (simplicialRightCone K) _⦋0⦌) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ J =
        lift (SSet.const x) (𝟙 _) ≫ H := by
    dsimp only [J]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
  apply inertFixedTest hq J (fun x ↦ (hJ x).symm ▸ hi x) h₀ h₁ s p a _ hs
  · intro γ hγ
    have e : (d ≫ qA) ≫ B.ι = (d ≫ A.ι) ≫ q := by rw [Category.assoc, hqA, Category.assoc]
    obtain ⟨⟨β, hb⟩, hu⟩ := terminalActiveLift r B hB _ _ e γ a ha hγ
    exact fixedTest_of_retainedActive r q A B hA hB qA hqA v hv w hw m hm d ht β γ hb hu
  · rw [coneApexEdge_eq, ← Category.assoc _ J, hJ, Category.assoc, Category.assoc]
    exact hp


-- HA p. 324. The original concatenation is arbitrary. Only the retained
-- comparison may use a newly chosen concatenation on the smaller family.
set_option backward.isDefEq.respectTransparency false in
private theorem movingUnaryComparison {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (qA : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}))
    (hqA : qA ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    (v : pullback (q ≫ r) unaryPoint ⟶ (actSub (q ≫ r) : SSet.{u}))
    (hv : v ≫ (actSub (q ≫ r)).ι = pullback.fst _ _)
    (w : pullback r unaryPoint ⟶ (actSub r : SSet.{u}))
    (hw : w ≫ (actSub r).ι = pullback.fst _ _)
    (m : pullback (q ≫ r) unaryPoint ⟶ pullback r unaryPoint) (hm : m ≫ w = v ≫ qA)
    {n : ℕ} (K : Fin n → SSet.{u})
    (b : ∀ i, simplicialRightCone (K i) ⟶ (actSub (q ≫ r) : SSet.{u}))
    (h₁ : ∀ i, (b i ≫ (actSub (q ≫ r)).ι ≫ q ≫ r).app _ (simplicialRightConeVertex (K i)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    (F : (∏ᶜ fun _ : Fin n ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u}))
    (hF : IsConcat n (q ≫ r) F)
    (ht : ∀ (P : Fin n → Prop) (k : ℕ) (e : Fin k ≃ {i // P i}),
      ∃ G, IsConcat k (q ≫ r) G ∧
        trivialKanFibrations (activeTargetMap m hm
          (Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π K (e j).val) ≫ b (e j).val) ≫ G))) :
    trivialKanFibrations (unaryComparison r q
      (Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ b i) ≫
        F ≫ (actSub (q ≫ r)).ι)) := by
  have : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hact {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : actSub p = activeSub p := by
    ext j z
    exact (mem_activeSub_iff p z).symm
  apply unaryComparison_of_retainedFibers (n := n)
  · simp only [Category.assoc]
    exact concatenationApex ((actSub (q ≫ r)).ι ≫ q ≫ r) K b h₁ F (finConcatNerve n)
      hF.1 finConcatNerve_vertex
  intro t _ _ α hα M p a e hpi ha hpa he
  obtain ⟨G, hG, hg⟩ := ht _ _ e
  obtain ⟨H, hx, hy, hi, hh⟩ := unaryInertCylinder hp K b h₁ p hpi e he hF hG
  apply fiber_of_fixedTest
  refine retainedFixedTest hq _ _ (hact _) (hact _) qA hqA v hv w hw m hm _ hg _ _ p a ha
    ?_ H hx ?_ hi hh
  · rw [hpa]
    exact hα
  · rw [Category.assoc]
    exact hy

open HigherAlgebra.Operad.OrderedBinary HABook.OrderedComparison

set_option maxHeartbeats 5000000 in
/-- HA 3.1.1.10. Concatenating operadic colimits with unary apices and weakly
contractible indexing shapes gives a relative colimit in the ambient operad. -/
public theorem operadicColimitContractibleRelative :
    HASpec.operadicColimitContractibleRelative.{u} := by
  unfold HASpec.operadicColimitContractibleRelative
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct finConcatObj finConcatMap finProj finConcatFunctor
    finConcatHomotopy mkFinArrows finConcatNerve finProjNerve IsConcat IsWeakOperadicColimit
    IsOperadicColimit O C _ _ r q hO hC hq n K pbar hp h1 hw
  refine ⟨(operadicColimitConcatenation O C r q hO hC hq n K pbar hp).1, ?_⟩
  intro F hF
  apply (relativeOperadicColimitUnaryDetection O C r q hO hC hq _ _).2
  -- Identify the two nerve maps in the reviewed definition with the ordered
  -- block maps, so that the comparison applies to the supplied F.
  let p := q ≫ r
  have base (n : ℕ) : finConcatNerve n = StrictConcatenation.finConcatNerve n ∧
      ∀ i, finProjNerve n i = StrictConcatenation.finProjNerve n i := by
    have hm {M N : Fin n → FinitePointed.{u}} (f : ∀ j, M j ⟶ N j) :
        finConcatMap f = StrictConcatenation.finConcatMap f := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let t : Σ j, Fin (M j).arity := finSigmaFinEquiv.symm x.down
        cases h : (f t.1).toFun (some ⟨t.2⟩) with
        | none => rfl
        | some z => obtain ⟨z⟩ := z; rfl
    have hc : finConcatFunctor n = StrictConcatenation.finConcatFunctor n := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      change finConcatMap f = 𝟙 _ ≫ StrictConcatenation.finConcatMap f ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using hm f
    have hpoint (i : Fin n) (M : Fin n → FinitePointed.{u}) : finProj i M = StrictConcatenation.orderedBlockProjection M i := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let β : (Σ j : Fin n, Fin (M j).arity) ≃ Fin (∑ j, (M j).arity) := finSigmaFinEquiv
        let t := β.symm x.down
        change (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none) =
          (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none)
        rfl
    have hh (i : Fin n) : finConcatHomotopy n i = StrictConcatenation.finConcatHomotopy n i := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      rcases x with ⟨M, ⟨j⟩⟩
      rcases y with ⟨N, ⟨k⟩⟩
      fin_cases j <;> fin_cases k
      · change finConcatMap f.1 = 𝟙 _ ≫ StrictConcatenation.finConcatMap f.1 ≫ 𝟙 _
        simpa only [Category.id_comp, Category.comp_id] using hm f.1
      · change finProj i M ≫ f.1 i = 𝟙 _ ≫ (StrictConcatenation.orderedBlockProjection M i ≫ f.1 i) ≫ 𝟙 _
        rw [hpoint, Category.id_comp, Category.comp_id]
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · change f.1 i = 𝟙 _ ≫ f.1 i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    have hconcat : finConcatNerve n = StrictConcatenation.finConcatNerve n := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change mkFinArrows _ ⋙ finConcatFunctor n = CategoryTheory.Functor.pi' _ ⋙ StrictConcatenation.finConcatFunctor n
      rw [hc]
      rfl
    have hproj (i : Fin n) : finProjNerve n i = StrictConcatenation.finProjNerve n i := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change (mkFinArrows _).prod' _ ⋙ finConcatHomotopy n i = (CategoryTheory.Functor.pi' _).prod' _ ⋙ StrictConcatenation.finConcatHomotopy n i
      rw [hh]
      rfl
    exact ⟨hconcat, hproj⟩
  let X := (actSub p : SSet.{u})
  have strict {n : ℕ} (G : (∏ᶜ fun _ : Fin n ↦ X) ⟶ X) (hG : IsConcat n p G) :
      StrictConcatenation.IsConcat n p G := by
    obtain ⟨hconcat, hproj⟩ := base n
    refine ⟨?_, fun i ↦ ?_⟩
    · have hg := hG.1
      change G ≫ (actSub p).ι ≫ p = Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ≫
        finConcatNerve n at hg
      rw [hconcat] at hg
      exact hg
    · obtain ⟨H, h₀, h₁, hp, hco⟩ := hG.2 i
      refine ⟨H, h₀, h₁, ?_, hco⟩
      change H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ⊗ₘ 𝟙 _) ≫
        finProjNerve n i at hp
      rw [hproj] at hp
      exact hp
  let A := actSub (q ≫ r)
  let B := actSub r
  let qA : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ q) (by
      intro n s hs α
      obtain ⟨⟨t, ht⟩, rfl⟩ := hs
      obtain ⟨M, N, f, hf, hact⟩ := ht α
      refine ⟨M, N, f, ?_, hact⟩
      rw [← hf]
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp])
  have hqA : qA ≫ B.ι = A.ι ≫ q := SSet.Subcomplex.lift_ι _ _
  let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  let v := fiberOneToAct (q ≫ r)
  let w := fiberOneToAct r
  have hqOne : qOne ≫ w = v ≫ qA := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, Category.assoc, hqA, ← Category.assoc v]
    change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
    exact pullback.lift_fst _ _ _
  apply movingUnaryComparison r q hC hq qA hqA v rfl w rfl qOne hqOne K pbar _ F (strict F hF)
  · intro P k e
    let L := fun j ↦ K (e j).val
    let b := fun j ↦ pbar (e j).val
    -- Apply 3.1.1.8 on the smaller product, including the empty family.
    obtain ⟨⟨G, hG⟩, preserve⟩ :=
      operadicColimitConcatenation O C r q hO hC hq k L b (fun j ↦ hp (e j).val)
    refine ⟨G, strict G hG, ?_⟩
    let d := Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π L j) ≫ b j) ≫ G
    have hweak : IsWeakOperadicColimit r q d := by
      -- Translate the two indexed factors to a binary product and use the
      -- nullary test of 3.1.1.2 to forget the extra constant summand.
      apply (operadicColimitDiagram.2 O C r q hO hC hq (∏ᶜ L) d).2
      obtain ⟨T, hT, ht⟩ := preserve G hG
      obtain ⟨hb, hlegs⟩ := strictlyOrdered p T (strict T hT)
      refine ⟨pairToFinTwo (A : SSet.{u}) ≫ T, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact hb.trans (congrArg (_ ≫ ·) orderedBaseLiteral.1.symm)
      · obtain ⟨H, h₀, h₁, hbase, hco⟩ := hlegs 0
        exact ⟨H, h₀, h₁, hbase.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 0).symm), hco⟩
      · obtain ⟨H, h₀, h₁, hbase, hco⟩ := hlegs 1
        exact ⟨H, h₀, h₁, hbase.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 1).symm), hco⟩
      · intro x
        change IsWeakOperadicColimit r q
          (d ≫ lift (𝟙 _) (SSet.const x) ≫ (pairToFinTwo (A : SSet.{u}) ≫ T))
        rw [← Category.assoc (lift (𝟙 _) _), lift_const_pairToFinTwo]
        exact ht x
    have act_eq {X : SSet.{u}} (a : X ⟶ FinitePointed.nerve.{u}) : actSub a = activeSub a := by
      ext j z
      exact (mem_activeSub_iff a z).symm
    let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
    exact retainedActiveComparison r q A B (act_eq _) (act_eq _) qA hqA
      v w qOne hqOne K P e (fun i _ ↦ hw i) pbar G hweak
  · intro i
    have hi := h1 i
    rw [Category.assoc] at hi
    exact hi

end HABook
