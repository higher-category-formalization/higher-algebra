module

public import HigherAlgebra.Excision.Evaluation
public import HigherAlgebra.FiniteSpaces.PointedInduction
public import HigherAlgebra.FiniteSpaces.Smallness
public import HigherAlgebra.Presentable.PullbackRightAdjoints
public import HigherAlgebra.Quasicategories.RightAdjointDetection
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Presentability of spectrum objects and the adjoint criterion

[Higher Algebra, Proposition 1.4.4.4](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=156).

For a presentable quasicategory `C`, the quasicategory `Sp(C)` of spectrum
objects is presentable and every evaluation functor `ev_x : Sp(C) ⟶ C`
admits a left adjoint (in particular `Ω∞` at any pointed zero-sphere).

For an exact functor `G : D ⟶ Sp(C)` from a presentable stable quasicategory
`D`, admitting a left adjoint is equivalent to `G ≫ Ω∞` admitting a left
adjoint. Evaluation at the vertices of a small model of pointed finite spaces
gives a small jointly conservative family of right adjoints `Sp(C) ⟶ C`.
The property of a pointed finite space `x` that `G ≫ ev_x` admits a left
adjoint is invariant under equivalence, holds at `0` and at `S^0`, is closed
under suspension (since `G ≫ ev_{Σ x} ≃ Σ_D ≫ G ≫ ev_x` by comparing both
with `Ω(G(Σ d)(Σ x))` after lifting to pointed objects of `C`), and passes
from `(10, 01, 11)` to `00` in every pushout square (by pullback closure of
right adjoints). Induction on pointed finite spaces concludes the proof.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Pointed
open HigherAlgebra.Presentable HigherAlgebra.Stable
open LeanFormalizations.Quasicategories
  (IsFinal IsPointed IsStableQuasicategory IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private abbrev Q := (Δ[1] : SSet.{u+1}) ⊗ Δ[1]

/-- Evaluation at isomorphic vertices of `A` yields homotopic functors
`Fun(A, C) ⟶ C`. -/
private theorem areHomotopic_evalAtVertex_of_iso {A C : SSet.{u}} [C.Quasicategory]
    {x y : A _⦋0⦌} (e : mk x ≅ mk y) :
    AreHomotopic (evalAtVertex x C) (evalAtVertex y C) := by
  let ev : A ⟶ (ihom ((ihom A).obj C)).obj C :=
    curry ((β_ ((ihom A).obj C) A).hom ≫ (ihom.ev A).app C)
  have hval (a : A _⦋0⦌) :
      ev.app (op ⦋0⦌) a = functionSpaceVertexEquiv ((ihom A).obj C) C (evalAtVertex a C) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have h1 : SSet.yonedaEquiv.symm (ev.app (op ⦋0⦌) a) = SSet.yonedaEquiv.symm a ≫ ev := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : uncurry (SSet.yonedaEquiv.symm (ev.app (op ⦋0⦌) a)) =
        (((ihom A).obj C) ◁ SSet.yonedaEquiv.symm a) ≫ (β_ _ _).hom ≫ (ihom.ev A).app C := by
      rw [h1, uncurry_natural_left, uncurry_curry]
    have h3 : uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv ((ihom A).obj C) C (evalAtVertex a C))) =
        CartesianMonoidalCategory.fst ((ihom A).obj C) (Δ[0] : SSet.{u}) ≫ evalAtVertex a C := by
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hconst, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (evalAtVertex a C) Δ[0]
    rw [h2, h3]
    change (((ihom A).obj C) ◁ SSet.yonedaEquiv.symm a) ≫ (β_ _ _).hom ≫ (ihom.ev A).app C =
      CartesianMonoidalCategory.fst ((ihom A).obj C) (Δ[0] : SSet.{u}) ≫
        lift (SSet.const a) (𝟙 _) ≫ (ihom.ev A).app C
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      have ha : SSet.yonedaEquiv.symm a = SSet.const a :=
        SSet.yonedaEquiv.symm_apply_eq.mpr (SSet.yonedaEquiv_const a).symm
      rw [ha, SSet.comp_const]
    · simp
  have h := (mapHomotopyCategory ev).mapIso e
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  refine ⟨eqToIso (congrArg mk (hval x)).symm ≪≫ h ≪≫ eqToIso (congrArg mk (hval y))⟩

/-- A family of loop squares in a pointed quasicategory with pullbacks is
determined up to homotopy by its `11`-vertex via the loop functor. -/
private theorem areHomotopic_loopFamily {X P : SSet.{u+1}} [P.Quasicategory]
    (hP : IsPointed P) (hp : AdmitsPullbacks P)
    {t : P ⟶ (ihom Q).obj P} (ht : IsLoopSection t)
    {a : X ⟶ (ihom Q).obj P}
    (ha : ∀ x : X _⦋0⦌, ∃ l y, IsLoopSquare l y (a.app (op ⦋0⦌) x)) :
    AreHomotopic (a ≫ evalAtVertex (squareShapeVertex 1 1) P ≫ loopFunctor t)
      (a ≫ evalAtVertex (squareShapeVertex 0 0) P) := by
  let S : ObjectProperty ((ihom Q).obj P).HomotopyCategory := fun v =>
    ∃ l y, IsLoopSquare l y (HomotopyCategory.objEquiv v)
  let L := fullSubcategory _ S
  let p := L.ι ≫ evalAtVertex (squareShapeVertex 1 1) P
  have triv : trivialKanFibrations p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    intro A B i hi
    have : Mono i := hi
    refine ⟨fun {f b} sq => ?_⟩
    obtain ⟨c, h₁, h₂, h₃⟩ := exists_extension_isLoopSquare hP
      (hasFiber_of_admitsPullbacks hP hp) i (f ≫ L.ι)
      (fun x => (mem_fullSubcategory_obj_zero S _).mp (f.app _ x).2)
      b ((Category.assoc _ _ _).trans sq.w)
    exact ⟨⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices S _ h₁),
      (cancel_mono L.ι).mp h₂, h₃⟩⟩
  let l := Subcomplex.lift a (range_le_fullSubcategory_of_vertices S _ ha)
  let r := Subcomplex.lift t (range_le_fullSubcategory_of_vertices S _ fun x =>
    ⟨_, _, ht.isLoopSquare x⟩)
  have hl : l ≫ L.ι = a := Subcomplex.lift_ι _ _
  have hr : r ≫ L.ι = t := Subcomplex.lift_ι _ _
  have h : AreHomotopic ((a ≫ evalAtVertex (squareShapeVertex 1 1) P) ≫ r) l := by
    apply areHomotopic_of_comp_trivialKanFibration triv
    unfold p
    rw [Category.assoc, ← Category.assoc r, hr, ht.comp_evalAtVertex_one_one,
      Category.comp_id, ← Category.assoc, hl]
  have e := (h.comp_right L.ι).comp_right (evalAtVertex (squareShapeVertex 0 0) P)
  rwa [Category.assoc _ r, hr, hl, Category.assoc, Category.assoc, ← loopFunctor] at e

/-- For an exact functor `G : D ⟶ Sp(C)` from a stable quasicategory `D` into
spectrum objects of a presentable quasicategory `C`, evaluating at a suspension
`Σ x` is homotopic to precomposing with the suspension functor of `D` and
evaluating at `x`. -/
private theorem areHomotopic_eval_suspension {C D : SSet.{u+1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u+1} C) (hDst : IsStableQuasicategory D)
    {G : D ⟶ (spectrumObjects C : SSet.{u+1})} (hG : IsExact G)
    {sD : D ⟶ (ihom Q).obj D} (hsD : IsSuspensionSection sD)
    {x y : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌}
    {sq : ((ihom Q).obj (pointedFiniteSpaces.{u} : SSet.{u+1})) _⦋0⦌}
    (hsq : IsSuspensionSquare x y sq) :
    AreHomotopic (G ≫ (spectrumObjects C).ι ≫ evalAtVertex y C)
      (suspension sD ≫ G ≫ (spectrumObjects C).ι ≫ evalAtVertex x C) := by
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors pointedFiniteSpaces.{u} C : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  let : (spectrumObjects C : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  have hDs : IsStable D := .of_isStableQuasicategory hDst
  have ht : ∃ t, IsFinal C t := exists_isFinal_of_admitsFiniteColimits_op hC.admitsFiniteLimits
  have hp : AdmitsPullbacks C := fun p =>
    (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mp
      hC.admitsFiniteLimits _ p
  let P : SSet.{u+1} := pointedObjects C
  let : P.Quasicategory := pointedObjects_quasicategory C
  let : (reducedExcisiveFunctors pointedFiniteSpaces.{u} P : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} P
  let : (spectrumObjects P : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} P
  let p : P ⟶ C := pointedObjectsTarget C
  have hP : IsPointed P := exists_isZeroObject_pointedObjects ht
  have hPpb : AdmitsPullbacks P := fun d => by
    obtain ⟨q, hq, h, _⟩ := exists_isLimitDiagram_pointedObjects hp d
    exact ⟨q, hq, h⟩
  obtain ⟨t, htP⟩ := exists_isLoopSection hP (hasFiber_of_admitsPullbacks hP hPpb)
  obtain ⟨u, hu, huf⟩ := exists_trivialKanFibration_reducedExcisiveFunctors
    isPointed_pointedFiniteSpaces ht hp
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations huf
  have hu_eq : categoricalEquivalences u := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at huf
    exact categoricalEquivalence_of_rlp_monomorphisms huf
  have hv_eq : categoricalEquivalences v :=
    categoricalEquivalences.of_postcomp v u hu_eq (hv ▸ categoricalEquivalences.of_isIso _)
  let G' : D ⟶ (spectrumObjects P : SSet.{u+1}) := G ≫ v
  have hG' : IsExact G' := hG.comp (IsExact.of_categoricalEquivalences hv_eq)
  have hev_comp (w : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌) :
      ((spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p =
        u ≫ (spectrumObjects C).ι ≫ evalAtVertex w C := by
    dsimp only [spectrumObjects, p]
    rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, ← hu, Category.assoc]
  have hG'_ev (w : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌) :
      (G' ≫ (spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p =
        G ≫ (spectrumObjects C).ι ≫ evalAtVertex w C := by
    let G0 : D ⟶ (reducedExcisiveFunctors pointedFiniteSpaces.{u} C : SSet.{u+1}) := G
    have h1 : ((reducedExcisiveFunctors pointedFiniteSpaces.{u} (pointedObjects C)).ι ≫
        evalAtVertex w (pointedObjects C)) ≫ pointedObjectsTarget C =
        u ≫ (reducedExcisiveFunctors pointedFiniteSpaces.{u} C).ι ≫ evalAtVertex w C :=
      hev_comp w
    change (G0 ≫ v) ≫ ((reducedExcisiveFunctors pointedFiniteSpaces.{u} (pointedObjects C)).ι ≫
        evalAtVertex w (pointedObjects C)) ≫ pointedObjectsTarget C =
      G0 ≫ (reducedExcisiveFunctors pointedFiniteSpaces.{u} C).ι ≫ evalAtVertex w C
    rw [h1, Category.assoc, ← Category.assoc v u, hv, Category.id_comp]
  -- Evaluation on `Sp(P)` preserves pullbacks and final objects (since `ev_w ≫ p = u ≫ ev_w`).
  have hev_adj := (presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC).2
  have hev_pb (w : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌)
      {τ : Q ⟶ (spectrumObjects P : SSet.{u+1})} (hτ : IsPullbackSquare τ) :
      IsPullbackSquare (τ ≫ (spectrumObjects P).ι ≫ evalAtVertex w P) := by
    obtain ⟨L, hL⟩ := hev_adj w
    rw [IsPullbackSquare, ← Category.assoc]
    apply isLimitDiagram_of_pointedObjectsTarget
    change IsLimitDiagram (((horn22LeftConeIsoSquare.hom ≫ τ) ≫
      (spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p)
    rw [Category.assoc, hev_comp]
    dsimp only [spectrumObjects]
    rw [← Category.assoc]
    exact hL.isLimitDiagram_comp _
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences hu_eq _).2 hτ)
  have hev_zero (w : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌)
      {z : (spectrumObjects P : SSet.{u+1}) _⦋0⦌} (hz : IsZero _ z) :
      IsZero P (((spectrumObjects P).ι ≫ evalAtVertex w P).app (op ⦋0⦌) z) := by
    obtain ⟨zP, hzP⟩ := hP
    apply isZero_of_isFinal hzP
    apply (isFinal_pointedObjects_iff _).mpr
    change IsFinal C ((((spectrumObjects P).ι ≫ evalAtVertex w P) ≫ p).app (op ⦋0⦌) z)
    rw [hev_comp]
    obtain ⟨L, hL⟩ := hev_adj w
    have hu_fin : IsFinal (reducedExcisiveFunctors pointedFiniteSpaces.{u} C : SSet.{u+1})
        (u.app (op ⦋0⦌) z) :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hu_eq z).mp hz.2
    -- Right adjoints preserve final objects (empty limits).
    have hemp : IsLimitDiagram
        (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u+1}) (⊥_ SSet.{u+1})) (u.app (op ⦋0⦌) z)) := by
      have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u+1})
        initialIsInitial (SSet.const (u.app (op ⦋0⦌) z))
      rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
      exact e.mpr hu_fin
    have hlim := hL.isLimitDiagram_comp _ hemp
    rw [SSet.const_comp] at hlim
    have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u+1})
      initialIsInitial (SSet.const (((spectrumObjects C).ι ≫ evalAtVertex w C).app (op ⦋0⦌)
        (u.app (op ⦋0⦌) z)))
    rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
    exact e.mp hlim
  -- Family 1: apply `G' ≫ ev_y` to the suspension squares of `D`.
  let evP (w : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌) :
      (spectrumObjects P : SSet.{u+1}) ⟶ P := (spectrumObjects P).ι ≫ evalAtVertex w P
  let a₁ : D ⟶ (ihom Q).obj P := sD ≫ (ihom Q).map (G' ≫ evP y)
  have ha₁ (d : D _⦋0⦌) : ∃ l r, IsLoopSquare l r (a₁.app (op ⦋0⦌) d) := by
    let τD := (functionSpaceVertexEquiv Q D).symm (sD.app (op ⦋0⦌) d)
    have hτD_susp := hsD.isSuspensionSquare d
    have hτD_pb : IsPullbackSquare τD :=
      (hDs.isPushoutSquare_iff_isPullbackSquare τD).1 hτD_susp.isPushoutSquare
    have hτD_z01 : IsZero D (τD.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
      have h := hτD_susp.zero_one
      rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q D) (sD.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv] at h
    have hτD_z10 : IsZero D (τD.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      have h := hτD_susp.one_zero
      rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q D) (sD.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv] at h
    have ha_eq : (functionSpaceVertexEquiv Q P).symm (a₁.app (op ⦋0⦌) d) =
        τD ≫ G' ≫ evP y := by
      dsimp only [a₁, τD]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        ← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q D) (sD.app (op ⦋0⦌) d),
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hGτ : IsFiberSequence (τD ≫ G') := hG'.isFiberSequence_comp ⟨hτD_z01, hτD_pb⟩
    refine ⟨_, _, ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩⟩
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₁.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      exact hev_zero y (hG'.isZero_app hτD_z10)
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₁.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      exact hev_zero y (hG'.isZero_app hτD_z01)
    · rw [ha_eq, ← Category.assoc]
      exact hev_pb y hGτ.2
  have h1 := areHomotopic_loopFamily hP hPpb htP ha₁
  have ha₁_00 : a₁ ≫ evalAtVertex (squareShapeVertex 0 0) P = G' ≫ evP y := by
    dsimp only [a₁]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc,
      hsD.comp_evalAtVertex_zero_zero, Category.id_comp]
  have ha₁_11 : a₁ ≫ evalAtVertex (squareShapeVertex 1 1) P = suspension sD ≫ G' ≫ evP y := by
    dsimp only [a₁]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    rfl
  rw [← Category.assoc, ha₁_00, ha₁_11] at h1
  -- Family 2: evaluate `suspension sD ≫ G'` on the suspension square `sq` in `pointedFiniteSpaces`.
  let σ : Q ⟶ (pointedFiniteSpaces.{u} : SSet.{u+1}) :=
    (functionSpaceVertexEquiv Q _).symm sq
  let a₂ : D ⟶ (ihom Q).obj P := suspension sD ≫ G' ≫ (spectrumObjects P).ι ≫ (pre σ).app P
  have ha₂ (d : D _⦋0⦌) : ∃ l r, IsLoopSquare l r (a₂.app (op ⦋0⦌) d) := by
    let F : (pointedFiniteSpaces.{u} : SSet.{u+1}) ⟶ P :=
      (functionSpaceVertexEquiv _ P).symm ((suspension sD ≫ G' ≫ (spectrumObjects P).ι).app (op ⦋0⦌) d)
    have hF_ex : IsExcisive F :=
      (mem_fullSubcategory_obj_zero _ _).mp ((suspension sD ≫ G').app (op ⦋0⦌) d).property.1
    have hF_red : IsReduced F :=
      (mem_fullSubcategory_obj_zero _ _).mp ((suspension sD ≫ G').app (op ⦋0⦌) d).property.2
    have ha_eq : (functionSpaceVertexEquiv Q P).symm (a₂.app (op ⦋0⦌) d) = σ ≫ F := by
      dsimp only [a₂, F]
      rw [← Category.assoc, ← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ P)
          (((suspension sD ≫ G') ≫ (spectrumObjects P).ι).app (op ⦋0⦌) d),
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact congrArg (fun k : D ⟶ _ => σ ≫ (functionSpaceVertexEquiv _ P).symm (k.app (op ⦋0⦌) d))
        (Category.assoc (suspension sD) G' (spectrumObjects P).ι)
    obtain ⟨zP, hzP⟩ := hP
    refine ⟨_, _, ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩⟩
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₂.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      have hz10 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
        have h := hsq.one_zero.2
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q _) sq,
          evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact isZero_of_isFinal hzP (hF_red _ hz10)
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q P) (a₂.app (op ⦋0⦌) d),
        evalAtVertex_app_functionSpaceVertexEquiv, ha_eq]
      have hz01 : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
        have h := hsq.zero_one.2
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q _) sq,
          evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact isZero_of_isFinal hzP (hF_red _ hz01)
    · rw [ha_eq]
      exact hF_ex σ hsq.isPushoutSquare
  have h2 := areHomotopic_loopFamily hP hPpb htP ha₂
  have hσ_00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x := by
    dsimp only [σ]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact hsq.zero_zero
  have hσ_11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y := by
    dsimp only [σ]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact hsq.one_one
  have ha₂_00 : a₂ ≫ evalAtVertex (squareShapeVertex 0 0) P = suspension sD ≫ G' ≫ evP x := by
    dsimp only [a₂, evP]
    rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex, hσ_00]
  have ha₂_11 : a₂ ≫ evalAtVertex (squareShapeVertex 1 1) P = suspension sD ≫ G' ≫ evP y := by
    dsimp only [a₂, evP]
    rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex, hσ_11]
  rw [← Category.assoc, ha₂_00, ha₂_11] at h2
  have hcomb : AreHomotopic (G' ≫ evP y) (suspension sD ≫ G' ≫ evP x) := h1.symm.trans h2
  have hfin := hcomb.comp_right p
  rw [hG'_ev y, Category.assoc, hG'_ev x] at hfin
  exact hfin

/-- **Higher Algebra, Proposition 1.4.4.4 (adjoint criterion).** For a presentable
quasicategory `C`, a presentable stable quasicategory `D`, and a pointed
zero-sphere `z`, an exact functor `G : D ⟶ Sp(C)` admits a left adjoint if and
only if `G ≫ Ω∞` admits a left adjoint. -/
theorem exists_leftAdjoint_iff_comp_omegaInfinity {C D : SSet.{u+1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u+1} C)
    (hD : IsPresentableQuasicategory.{u, u+1} D)
    (hDst : IsStableQuasicategory D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌ // IsZeroSphere x})
    (G : D ⟶ (spectrumObjects C : SSet.{u+1})) (hG : IsExact G) :
    (∃ F : (spectrumObjects C : SSet.{u+1}) ⟶ D, IsQuasicategoryLeftAdjoint F G) ↔
      ∃ H : C ⟶ D, IsQuasicategoryLeftAdjoint H (G ≫ omegaInfinity C z) := by
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := pointedFiniteSpaces_quasicategory
  let E : SSet.{u+1} := reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  let : E.Quasicategory := quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  obtain ⟨hE_pres, hE_adj⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨L, hL⟩ := hE_adj z.val
    exact ⟨L ≫ F, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL hF⟩
  intro hGz
  -- Pick a small model `e : A ⟶ pointedFiniteSpaces` so evaluation at vertices of `A`
  -- forms a small jointly conservative family of right adjoints `Sp(C) ⟶ C`.
  obtain ⟨A, hAsmall, hA_qcat, e, he⟩ := isEssentiallySmallQuasicategory_pointedFiniteSpaces.{u}
  let : A.Quasicategory := hA_qcat
  have : Small.{u} (A _⦋0⦌) := hAsmall (op ⦋0⦌)
  let F_ev (a : A _⦋0⦌) : E ⟶ C :=
    (reducedExcisiveFunctors pointedFiniteSpaces.{u} C).ι ≫ evalAtVertex (e.app (op ⦋0⦌) a) C
  have hjoint : ∀ f : (Δ[1] : SSet.{u+1}) ⟶ E,
      (∀ a : A _⦋0⦌, IsEquivalenceEdge (f ≫ F_ev a)) → IsEquivalenceEdge f := by
    intro f hf
    let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
    let : (reducedExcisiveFunctors A C : SSet.{u+1}).Quasicategory :=
      quasicategory_reducedExcisiveFunctors A C
    obtain ⟨r, hr_eq, hr_comm⟩ := exists_categoricalEquivalence_reducedExcisiveFunctors_pre C he
    have hcomp_eq : IsEquivalenceEdge ((f ≫ r) ≫ (reducedExcisiveFunctors A C).ι) := by
      rw [Category.assoc, hr_comm, isEquivalenceEdge_iff_pointwise]
      intro a
      rw [← comp_evalAtVertex, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex]
      exact hf a
    have hff : SimplicialMap.IsFullyFaithful (reducedExcisiveFunctors A C).ι := by
      let P_sp : ObjectProperty ((ihom A).obj C).HomotopyCategory := fun X =>
        let F := (functionSpaceVertexEquiv A C).symm (HomotopyCategory.objEquiv X)
        IsExcisive F ∧ IsReduced F
      have heq : reducedExcisiveFunctors A C = fullSubcategory _ P_sp := by
        ext n x
        exact forall_and.symm
      rw [heq]
      exact isFullyFaithful_fullSubcategory_ι P_sp
    obtain ⟨hι⟩ := hff.ordinary
    have := hι.full
    have := hι.faithful
    have : IsIso ((mapHomotopyCategory (reducedExcisiveFunctors A C).ι).map
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ r))))) :=
      isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv ((f ≫ r) ≫ (reducedExcisiveFunctors A C).ι))) _
        (SSet.yonedaEquiv_comp (f ≫ r) (reducedExcisiveFunctors A C).ι) hcomp_eq
    have hfr_eq : IsEquivalenceEdge (f ≫ r) :=
      isIso_of_reflects_iso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ r))))
        (mapHomotopyCategory (reducedExcisiveFunctors A C).ι)
    have : (mapHomotopyCategory r).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hr_eq
    have : IsIso ((mapHomotopyCategory r).map
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (f ≫ r))) _
        (SSet.yonedaEquiv_comp f r) hfr_eq
    exact isIso_of_reflects_iso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))
      (mapHomotopyCategory r)
  refine (exists_leftAdjoint_iff_of_jointlyReflectsEquivalences hE_pres hD (fun _ => hC)
    F_ev hjoint (fun a => hE_adj (e.app (op ⦋0⦌) a)) G).mpr ?_
  -- It suffices to prove `G ≫ ev_x` has a left adjoint for every pointed finite space `x`.
  suffices hall : ∀ x : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌,
      ∃ H : C ⟶ D, IsQuasicategoryLeftAdjoint H (G ≫ (spectrumObjects C).ι ≫ evalAtVertex x C) from
    fun a => hall (e.app (op ⦋0⦌) a)
  let PropAdj : ObjectProperty (pointedFiniteSpaces.{u} : SSet.{u+1}).HomotopyCategory :=
    fun X => ∃ H : C ⟶ D,
      IsQuasicategoryLeftAdjoint H
        (G ≫ (spectrumObjects C).ι ≫ evalAtVertex (HomotopyCategory.objEquiv X) C)
  have hPropAdj_iso : PropAdj.IsClosedUnderIsomorphisms := ⟨fun {X Y} iso hX => by
    induction X using SSet.HomotopyCategory.rec with | mk x =>
    induction Y using SSet.HomotopyCategory.rec with | mk y =>
    obtain ⟨H, hH⟩ := hX
    exact ⟨H, hH.of_areHomotopic_right
      ((areHomotopic_evalAtVertex_of_iso iso).comp_left (G ≫ (spectrumObjects C).ι))⟩⟩
  have hzero : ∀ x, IsZero (pointedFiniteSpaces.{u} : SSet.{u+1}) x → PropAdj (mk x) := by
    intro x hx
    apply exists_leftAdjoint_of_all_isFinal hD hC
    intro d
    have hred : IsReduced ((functionSpaceVertexEquiv _ C).symm
        ((G ≫ (spectrumObjects C).ι).app (op ⦋0⦌) d)) :=
      (mem_fullSubcategory_obj_zero _ _).mp (G.app (op ⦋0⦌) d).property.2
    have hval := evalAtVertex_app_functionSpaceVertexEquiv
      ((functionSpaceVertexEquiv _ C).symm ((G ≫ (spectrumObjects C).ι).app (op ⦋0⦌) d)) x
    rw [Equiv.apply_symm_apply] at hval
    exact hval ▸ hred x hx.2
  have hsphere : ∀ w, IsZeroSphere w → PropAdj (mk w) := by
    intro w hw
    obtain ⟨iso⟩ := nonempty_iso_of_isZeroSphere z.property hw
    exact hPropAdj_iso.of_iso iso hGz
  have hpull : ∀ σ : Q ⟶ (pointedFiniteSpaces.{u} : SSet.{u+1}), IsPushoutSquare σ →
      PropAdj (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      PropAdj (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      PropAdj (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      PropAdj (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
    intro σ hσ h₁₀ h₀₁ h₁₁
    let Φ : D ⟶ (ihom Q).obj C := G ≫ (spectrumObjects C).ι ≫ (pre σ).app C
    have hΦ_ev (v : Q _⦋0⦌) :
        Φ ≫ evalAtVertex v C = G ≫ (spectrumObjects C).ι ≫ evalAtVertex (σ.app (op ⦋0⦌) v) C := by
      dsimp only [Φ]
      rw [Category.assoc, Category.assoc, pre_app_comp_evalAtVertex]
    have hΦ_pb (d : D _⦋0⦌) :
        IsPullbackSquare ((functionSpaceVertexEquiv Q C).symm (Φ.app (op ⦋0⦌) d)) := by
      let F := (functionSpaceVertexEquiv _ C).symm ((G ≫ (spectrumObjects C).ι).app (op ⦋0⦌) d)
      have hF : IsExcisive F :=
        (mem_fullSubcategory_obj_zero _ _).mp (G.app (op ⦋0⦌) d).property.1
      have heq : (functionSpaceVertexEquiv Q C).symm (Φ.app (op ⦋0⦌) d) = σ ≫ F := by
        dsimp only [Φ, F]
        rw [← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
          ← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ C)
            ((G ≫ (spectrumObjects C).ι).app (op ⦋0⦌) d),
          functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [heq]
      exact hF σ hσ
    have hres := exists_leftAdjoint_of_isPullbackSquare hD hC Φ hΦ_pb
      (by rwa [hΦ_ev]) (by rwa [hΦ_ev]) (by rwa [hΦ_ev])
    rwa [hΦ_ev] at hres
  have hDs : IsStable D := .of_isStableQuasicategory hDst
  obtain ⟨sD, hsD⟩ := exists_isSuspensionSection hDs.1 hDs.hasCofiber
  have hsD_eq : categoricalEquivalences (suspension sD) :=
    hDs.categoricalEquivalences_suspension hsD
  obtain ⟨invD, hinv₁, hinv₂⟩ := PresheafToposCotensors.exists_homotopyInverse hsD_eq
  have hsD_adj : IsQuasicategoryLeftAdjoint invD (suspension sD) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hinv₂ hinv₁
  have hsusp : ∀ x y s, IsSuspensionSquare x y s → PropAdj (mk x) → PropAdj (mk y) := by
    intro x y s hs hx
    obtain ⟨H, hH⟩ := hx
    have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _ hH hsD_adj
    have hhom := areHomotopic_eval_suspension hC hDst hG hsD hs
    exact ⟨H ≫ invD, hcomp.of_areHomotopic_right hhom.symm⟩
  have hpush : StableUnderColimitsOfShape PropAdj (Λ[2, 0] : SSet.{u+1}) :=
    stableUnderPushouts_of_pullbackPushout_and_suspension isPointed_pointedFiniteSpaces
      (((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).mp
        admitsFiniteColimits_pointedFiniteSpaces).2)
      PropAdj hzero hpull hsusp
  intro x
  exact @forall_pointedFiniteSpaces_of_pushouts PropAdj hPropAdj_iso hzero hsphere hpush (mk x)

end HigherAlgebra.Spectra
