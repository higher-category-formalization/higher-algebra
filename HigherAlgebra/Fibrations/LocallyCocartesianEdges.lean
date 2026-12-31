module

public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
-- For the private lemma `innerFibration_op`: the opposite of an inner fibration is one.
import all HigherAlgebra.Quasicategory.RelativeLimit

/-!
# Locally coCartesian edges

We prove the forms for locally coCartesian edges of some known results on locally Cartesian edges.
They follow by passing to opposite simplicial sets.

* A locally coCartesian fibration is a coCartesian fibration if the long edge of a 2-simplex is
  locally coCartesian whenever the other two edges are.
* The base change of an inner fibration `p` along an edge `e` is a coCartesian fibration if and only
  if every lift of the source of `e` is the source of a locally coCartesian edge over `e`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp stdSimplex_opIso_inv_naturality)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}}

/-- The opposite of a 2-simplex. -/
private def opTriangle (σ : (Δ[2] : SSet.{u}) ⟶ X) : (Δ[2] : SSet.{u}) ⟶ X.op :=
  (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σ

private theorem δ_opTriangle (σ : (Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    stdSimplex.δ i ≫ opTriangle σ = opEdgeMap (stdSimplex.δ i.rev ≫ σ) := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) at h
  rw [opTriangle, opEdgeMap, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]

private theorem opTriangle_surjective (σ : (Δ[2] : SSet.{u}) ⟶ X.op) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ X, opTriangle τ = σ := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  obtain ⟨τ, hτ⟩ := opFunctor.map_surjective ((stdSimplex.opIso ⦋2⦌).hom ≫ σ)
  exact ⟨τ, by rw [opTriangle, hτ, Iso.inv_hom_id_assoc]⟩

/-- If the first edge of a 2-simplex is coCartesian, then its last edge is locally coCartesian if
and only if its long edge is. -/
theorem isLocallyCocartesianEdge_last_iff_long (p : X ⟶ S) [InnerFibration p]
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsLocallyCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsLocallyCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  have := innerFibration_op p
  rw [isLocallyCocartesianEdge_iff_op, isLocallyCocartesianEdge_iff_op]
  have h' := isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last (opFunctor.map p)
    (opTriangle σ) (by rw [δ_opTriangle]; exact h)
  rwa [δ_opTriangle, δ_opTriangle] at h'

/-- The opposite of a locally coCartesian fibration is a locally Cartesian fibration. -/
theorem isLocallyCartesianFibration_op {p : X ⟶ S} (hp : IsLocallyCocartesianFibration p) :
    IsLocallyCartesianFibration (opFunctor.map p) := by
  have := hp.1
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  refine ⟨innerFibration_op p, fun e ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, opEdgeMap g = e := ⟨_, opEdgeMap_unopEdge_self e⟩
  have pb := (IsPullback.of_hasPullback p g).map opFunctor
  let a := pullback.fst (opFunctor.map p) (opEdgeMap g)
  let b := pullback.snd (opFunctor.map p) (opEdgeMap g)
  have w : a ≫ opFunctor.map p = (b ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ opFunctor.map g := by
    rw [Category.assoc]; exact pullback.condition
  have P : IsPullback (pb.lift a (b ≫ (stdSimplex.opIso ⦋1⦌).inv) w) b
      (opFunctor.map (pullback.snd p g)) (stdSimplex.opIso ⦋1⦌).inv := by
    refine IsPullback.of_right ?_ (pb.lift_snd _ _ _) pb
    rw [pb.lift_fst]
    exact IsPullback.of_hasPullback _ _
  exact isCartesianFibration_of_isPullback P (hp.2 g)

/-- A locally coCartesian fibration is a coCartesian fibration if the long edge of a 2-simplex is
locally coCartesian whenever the other two edges are. -/
theorem isCocartesianFibration_of_forall_long {p : X ⟶ S} (hp : IsLocallyCocartesianFibration p)
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, IsLocallyCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      IsLocallyCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsLocallyCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ)) : IsCocartesianFibration p := by
  refine ((isLocallyCartesianFibration_op hp).isCartesianFibration_tfae.out 2 1).1
    fun σ h₂ h₀ ↦ ?_
  obtain ⟨τ, rfl⟩ := opTriangle_surjective σ
  rw [δ_opTriangle, ← isLocallyCocartesianEdge_iff_op] at h₂ h₀ ⊢
  exact h τ h₀ h₂

/-- In a coCartesian fibration the locally coCartesian edges are coCartesian. -/
theorem isCocartesianEdge_of_isLocallyCocartesianEdge {p : X ⟶ S} (hp : IsCocartesianFibration p)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsLocallyCocartesianEdge p e) : IsCocartesianEdge p e :=
  IsCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge (p := opFunctor.map p) hp
    ((isLocallyCocartesianEdge_iff_op _ _).1 h)

/-- A locally coCartesian edge over the identity of `Δ[1]` is coCartesian. -/
theorem isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id {E : SSet.{u}} (q : E ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : e ≫ q = 𝟙 _) (h : IsLocallyCocartesianEdge q e) :
    IsCocartesianEdge q e := by
  have P : IsPullback (pullback.lift (𝟙 E) q (by rw [he, Category.id_comp, Category.comp_id])) q
      (pullback.snd q (e ≫ q)) (𝟙 _) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q (e ≫ q)) (h₂₂ := e ≫ q) ?_
      (by rw [pullback.lift_snd, Category.comp_id]) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, he, Category.comp_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  refine isCocartesianEdge_of_isPullback P e ?_
  have hl : e ≫ pullback.lift (𝟙 E) q (by rw [he, Category.id_comp, Category.comp_id]) =
      locallyCartesianEdgeLift q e := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, he]
  rw [hl]
  exact h

/-- Constant edges are locally coCartesian for every inner fibration. -/
theorem isLocallyCocartesianEdge_const (p : X ⟶ S) [InnerFibration p] (x : X _⦋0⦌) :
    IsLocallyCocartesianEdge p (SSet.const x) := by
  have := innerFibration_op p
  rw [isLocallyCocartesianEdge_iff_op]
  exact isLocallyCartesianEdge_const _ (opObjEquiv.symm x)

/-- The base change of an inner fibration `p` along an edge `e` is a coCartesian fibration if and
only if every vertex over the source of `e` is the source of a locally coCartesian edge over
`e`. -/
theorem isCocartesianFibration_pullback_snd_iff (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCocartesianFibration (pullback.snd p e) ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ X, x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e →
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e' = x ∧ e' ≫ p = e ∧
          IsLocallyCocartesianEdge p e' := by
  have pb := IsPullback.of_hasPullback p e
  constructor
  · intro H x hx
    obtain ⟨g, hg₀, hg₁, hg⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 H).2
      (𝟙 _) (pullback.lift x (stdSimplex.δ 1) hx) (by rw [pullback.lift_snd, Category.comp_id])
    refine ⟨g ≫ pullback.fst p e, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hg₀, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hg₁, Category.id_comp]
    · exact (isLocallyCocartesianEdge_iff_of_isPullback pb g).1 hg.isLocallyCocartesianEdge
  · intro H
    refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨inferInstance,
      fun g y hy ↦ ?_⟩
    rcases stdSimplex_one_edge_cases g with hg | rfl
    · have hy' : SSet.const (SSet.yonedaEquiv y) = y := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      have h1 := stdSimplex_edge_eq_of_apply_eq g hg
      have h2 : g = SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)) := by
        rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
          Equiv.symm_apply_apply]
        exact h1
      refine ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, ?_⟩
      · rw [SSet.comp_const, hy']
      · have h3 : stdSimplex.δ (1 : Fin 2) ≫ g = stdSimplex.δ (0 : Fin 2) ≫ g := by
          rw [h2, SSet.comp_const, SSet.comp_const]
        rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy, h3]
        exact h2.symm
      · exact (isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
    · obtain ⟨e', h₀, h₁, h⟩ := H (y ≫ pullback.fst p e) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.comp_id])
      refine ⟨pullback.lift e' (𝟙 _) (by rw [h₁, Category.id_comp]), ?_,
        pullback.lift_snd _ _ _, ?_⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, h₀]
        · rw [Category.assoc, pullback.lift_snd, hy]
      · refine isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id _ _
          (pullback.lift_snd _ _ _) ?_
        rw [isLocallyCocartesianEdge_iff_of_isPullback pb, pullback.lift_fst]
        exact h

end HigherAlgebra.Quasicategory
