module

public import HASpec.Ch03.S01.S02.I001
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.BifibrationStrictFibers
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open FinitePointed (IsInert ρ)
open HigherToposTheory (IsCocartesianEdge bifibrationFiber bifibrationFiberProj
  isCocartesianEdge_of_isPullback isPullback_bifibrationFiberProj nerveEdge quasicategory_stdSimplex
  simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap
  (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (cylinderToPrefixJoin cylinderToPrefixJoin_naturality
  cylinderToPrefixJoin_stdSimplex cylinderToPrefixPointJoin_zero_comp_std simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HABook

-- An isomorphism over the finite pointed nerve exhibits the new operad as a pullback along the identity.
private theorem operadOfIdentityPullback {X Y : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} {k : Y ⟶ X} {t : Y ⟶ FinitePointed.nerve.{u}}
    (sq : IsPullback k t q (𝟙 _)) (h : IsInfinityOperad q) :
    ∃ (_ : Y.Quasicategory), IsInfinityOperad t := by
  obtain ⟨hY, ht, -, -⟩ := h.of_isPullback_nerve sq isInfinityOperad_id
  exact ⟨hY, (congrArg (fun f ↦ IsInfinityOperad f) (Category.comp_id t)).mp ht⟩

private theorem endpointOperad {M B : SSet.{u}} {p : M ⟶ FinitePointed.nerve.{u} ⊗ B}
    (b : B _⦋0⦌)
    (h : ∃ (_ : (pullback p (lift (𝟙 _) (SSet.const b))).Quasicategory),
      IsInfinityOperad (pullback.snd p (lift (𝟙 _) (SSet.const b)))) :
    ∃ (_ : (bifibrationFiber p b).Quasicategory), IsInfinityOperad (bifibrationFiberProj p b) := by
  let i := (isPullback_bifibrationFiberProj p b).isoPullback
  obtain ⟨_, h⟩ := h
  apply operadOfIdentityPullback (k := i.hom) _ h
  exact IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using
    (isPullback_bifibrationFiberProj p b).isoPullback_hom_snd⟩

-- The product map is the base change of its first factor along the first projection.
private theorem productPullback {O B : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) :
    IsPullback (fst O B) (r ⊗ₘ 𝟙 B) r (fst FinitePointed.nerve B) := by
  refine IsPullback.of_bot ?_ (CartesianMonoidalCategory.tensorHom_fst _ _).symm
    (IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _)
      terminalIsTerminal)
  rw [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
    terminalIsTerminal.hom_ext (r ≫ terminalIsTerminal.from _) (terminalIsTerminal.from O)]
  exact IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _)
    terminalIsTerminal

private theorem productInertLift {O B : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    (h : HasInertLifts r) (b : B _⦋0⦌) {X Y : FinitePointed.{u}} {f : X ⟶ Y}
    (hf : IsInert f) (x : (O ⊗ B) _⦋0⦌)
    (hx : (r ⊗ₘ 𝟙 B).app (op ⦋0⦌) x = (ComposableArrows.mk₀ X, b)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ O ⊗ B,
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e ≫ (r ⊗ₘ 𝟙 B) = lift (nerveEdge f) (SSet.const b) ∧
      IsCocartesianEdge (r ⊗ₘ 𝟙 B) e := by
  obtain ⟨y, e, he⟩ := h X Y f hf x.1 (congrArg Prod.fst hx)
  let d : (Δ[1] : SSet.{u}) ⟶ O := SSet.yonedaEquiv.symm e.edge
  have hd : d ≫ r = nerveEdge f := (symm_edge_comp_eq_nerveEdge_iff e f).2 he.1
  refine ⟨lift d (SSet.const b), ?_, ?_, ?_⟩
  · let vertex := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)
    have ha := ConcreteCategory.congr_hom
      (congr_app (CartesianMonoidalCategory.lift_fst d (SSet.const b)) (op ⦋0⦌)) vertex
    have hb := ConcreteCategory.congr_hom
      (congr_app (CartesianMonoidalCategory.lift_snd d (SSet.const b)) (op ⦋0⦌)) vertex
    have hb' : (SSet.const b : (Δ[1] : SSet.{u}) ⟶ B).app (op ⦋0⦌) vertex = b := by
      have h := congrArg SSet.yonedaEquiv
        (SSet.comp_const (SSet.const vertex : (Δ[0] : SSet.{u}) ⟶ Δ[1]) b)
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
    exact Prod.ext (ha.trans (HigherAlgebra.Quasicategories.edge_app_zero e))
      (hb.trans (hb'.trans (congrArg Prod.snd hx).symm))
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst] using hd
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd]
  · apply isCocartesianEdge_of_isPullback (productPullback r)
    rw [CartesianMonoidalCategory.lift_fst]
    exact he.2

private theorem coneLegComparison {J : Type u} (i : J) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) ≫
        cylinderToPrefixJoin (nerve (Discrete J)) = discreteConeLeg i := by
  let a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hd : a ≫ ((Δ[1] : SSet.{u}) ◁ discreteVertex i) =
      lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) := by
    dsimp only [a]
    rw [CartesianMonoidalCategory.lift_whiskerLeft]
    have hv : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ discreteVertex i =
        SSet.const (ComposableArrows.mk₀ (Discrete.mk i)) := SSet.comp_const _ _
    exact congrArg (lift (𝟙 (Δ[1] : SSet.{u}))) hv
  have ha : a ≫ cylinderToPrefixJoin (Δ[0] : SSet.{u}) = (simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
    rw [Iso.inv_hom_id, Category.assoc, cylinderToPrefixJoin_stdSimplex,
      cylinderToPrefixPointJoin_zero_comp_std]
    exact CartesianMonoidalCategory.lift_fst _ _
  rw [← hd, Category.assoc, cylinderToPrefixJoin_naturality, ← Category.assoc, ha]
  rfl

private theorem productRelativeLimit {O B : SSet.{u}} [O.Quasicategory]
    [((FinitePointed.nerve.{u}) ⊗ B).Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
    (h : IsInfinityOperad r) (b : B _⦋0⦌) (N : FinitePointed.{u})
    (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O ⊗ B)
    (hc : (simplicialLeftConePoint.app _ ≫ c ≫ (r ⊗ₘ 𝟙 B)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = (ComposableArrows.mk₀ N, b))
    (hl : ∀ i : ULift.{u} (Fin N.arity), IsCocartesianEdge (r ⊗ₘ 𝟙 B) (discreteConeLeg i ≫ c) ∧
      discreteConeLeg i ≫ c ≫ (r ⊗ₘ 𝟙 B) = lift (nerveEdge (ρ N i)) (SSet.const b)) :
    IsRelativeLimitDiagram (r ⊗ₘ 𝟙 B) c := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  apply isRelativeLimitDiagram_of_isPullback (productPullback r)
  let point : (Δ[0] : SSet.{u}) ⟶ O := simplicialLeftConePoint.app _ ≫ c ≫ fst O B
  let z := point.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hz : simplicialLeftConePoint.app _ ≫ (c ≫ fst O B) = SSet.const z := by
    change point = SSet.const z
    apply SSet.yonedaEquiv.injective
    have hzero : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [SSet.yonedaEquiv_const, ← Category.id_comp point, SSet.yonedaEquiv_comp, hzero]
  have hz' : r.app (op ⦋0⦌) z = ComposableArrows.mk₀ N := congrArg Prod.fst hc
  have hleg (i : ULift.{u} (Fin N.arity)) :
      (discreteConeLeg i ≫ (c ≫ fst O B)) ≫ r = nerveEdge (ρ N i) := by
    have hi := congrArg (· ≫ fst FinitePointed.nerve B) (hl i).2
    simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
      CartesianMonoidalCategory.lift_fst] using hi
  let α : (Σ _ : ULift.{u} (Fin N.arity), ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) ≃
      ULift.{u} (Fin N.arity) :=
    { toFun := Sigma.fst
      invFun := fun i ↦ ⟨i, ⟨0⟩⟩
      left_inv := fun ⟨i, k⟩ ↦ congrArg (Sigma.mk i) (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  refine isRelativeLimitDiagram_of_isInertEdge h.1 h.2.1 α
    (fun s ↦ (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl)
    hz' hz (fun i ↦ ⟨⟨_, _, _, hleg i, FinitePointed.isInert_ρ N i⟩, ?_⟩) hleg
  let d := Edge.mk' (SSet.yonedaEquiv (discreteConeLeg i ≫ c))
  have hd : SSet.yonedaEquiv.symm d.edge = discreteConeLeg i ≫ c :=
    Equiv.symm_apply_apply _ _
  have hm : SSet.yonedaEquiv.symm (d.map (fst O B)).edge = (discreteConeLeg i ≫ c) ≫ fst O B :=
    (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (· ≫ fst O B) hd)
  have hx := (symm_edge_comp_eq_nerveEdge_iff (p := r) (d.map (fst O B)) (ρ N i)).1
    (by rw [hm, Category.assoc]; exact hleg i)
  obtain ⟨_, e, he⟩ := h.1 N _ (ρ N i) (FinitePointed.isInert_ρ N i) _ hx.source
  have he' := isCocartesianEdge_map_of_isPullback (productPullback r) d
    (hd.symm ▸ (hl i).1) e he.2 (he.1.trans hx.symm)
  rwa [hm, Category.assoc] at he'

set_option maxHeartbeats 1200000 in
/-- The endpoint and constant-family comparisons of Higher Algebra, Definition 3.1.2.1. -/
public theorem operadCorrespondence : HASpec.operadCorrespondence.{u} := by
  unfold HASpec.operadCorrespondence
  constructor
  · intro M _ p h
    exact ⟨endpointOperad _ (h.2.2.2 _), endpointOperad _ (h.2.2.2 _)⟩
  · intro O _ r hr hf
    change IsInfinityOperad r at hr
    let I : SSet.{u} := Δ[1]
    let p := r ⊗ₘ 𝟙 I
    have : I.Quasicategory := quasicategory_stdSimplex 1
    have : (FinitePointed.nerve.{u} ⊗ I).Quasicategory :=
      quasicategory_of_innerFibration (snd FinitePointed.nerve I)
    have hp : IsCategoricalFibration p := IsCategoricalFibration.of_categoricalFibrations
      (categoricalFibrations.of_isPullback (productPullback r)
        ((isCategoricalFibration_iff_categoricalFibrations r).1 hf))
    have := hp.innerFibration
    refine ⟨quasicategory_of_innerFibration p, hp, ?_, ?_, ?_⟩
    · intro b X Y f h x hx
      exact productInertLift hr.1 b h x hx
    · intro b N c hc hl
      refine productRelativeLimit hr b N c hc fun i ↦ ?_
      rw [← coneLegComparison i]
      exact hl i
    · intro b
      let j := lift (𝟙 FinitePointed.nerve.{u}) (SSet.const b)
      have sq := (IsPullback.of_hasPullback p j).paste_horiz (productPullback r)
      rw [CartesianMonoidalCategory.lift_fst] at sq
      obtain ⟨hP, hOperad, -, -⟩ := hr.of_isPullback_nerve sq isInfinityOperad_id
      have hFiber := (congrArg (fun f ↦ IsInfinityOperad f)
        (Category.comp_id (pullback.snd p j))).mp hOperad
      exact ⟨hP, hFiber⟩

end HABook
