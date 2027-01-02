module

public import HASpec.Ch02.S02.S06.I006
import HigherAlgebra.Operad.NormMappingSpaces.NormPullback
import HigherAlgebra.Quasicategory.MapsOverSections

/-!
# Active edges in a norm of ∞-operads

This file proves `HASpec.operadNormActivePullback` (Higher Algebra, Proposition 2.2.6.6) from
`exists_isJoyalHomotopyPullback_normComparison` in `HigherAlgebra.Operad.NormMappingSpaces`.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Operad.NormMappingSpaces HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory (IsCocartesianFibration nerveEdge)
open HigherAlgebra.Operad.Corolla (activeEdge activeEdge_comp_corollaProj corollaProj)
open scoped Simplicial

universe u

namespace HABook

/-- An active edge to an object over `⟨1⟩` lies over the active edge of a corolla. -/
private theorem comp_eq_activeEdge {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {f : (Δ[1] : SSet.{u}) ⟶ O} {M N : FinitePointed.{u}} {g : M ⟶ N} (hg : f ≫ r = nerveEdge g)
    (h : g.toFun ⁻¹' {none} = {none})
    (hN : r.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1)) : f ≫ r = activeEdge M ≫ corollaProj M := by
  obtain rfl : N = FinitePointed.obj 1 := congrArg (·.obj 0)
    ((ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) _).symm.trans hN)
  rw [hg, (FinitePointed.preimage_none_eq_iff g).1 h, activeEdge_comp_corollaProj]

/-- Higher Algebra, Proposition 2.2.6.6: the sections over an active edge in a norm of ∞-operads
form a homotopy pullback square. -/
public theorem operadNormActivePullback : HASpec.operadNormActivePullback.{u} := by
  unfold HASpec.operadNormActivePullback
  dsimp only
  intro O C Ct Ot _ _ _ _ r p qC qO α hO hp hCt hqC hOt hqO hNorm hα f hf hY
  change IsInfinityOperad r at hO
  change IsCocartesianFibration p ∧ IsInfinityOperad (p ≫ r) at hp
  change IsInfinityOperad (qC ≫ p ≫ r) at hCt
  change IsOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC at hqC
  change IsInfinityOperad (qO ≫ r) at hOt
  change IsOperadFibration (qO ≫ r) r qO at hqO
  obtain ⟨_, -, hN⟩ := hNorm
  obtain ⟨M, N, g, hg, hact⟩ := hf
  have hk : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ f = pullback.fst p (SSet.const
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : (Δ[0] : SSet.{u}) ⟶ O) ≫ p := by
    rw [SSet.const_comp, pullback.condition, SSet.comp_const]
  refine exists_isJoyalHomotopyPullback_normComparison hO hp.1 hp.2 hCt hqC hOt hqO hα
    (fun f hA hf ↦ hN _ f hA hf) (comp_eq_activeEdge hg hact hY) (SSet.const_comp _ _)
    (pullback.lift_fst _ _ _) ?_ (fun w ↦ ?_)
    (pullback.lift_fst _ _ hk) (pullback.lift_snd _ _ hk) ?_
  · rw [pullback.lift_fst, overMappingSpaceHomEquiv_eq]
    rfl
  · rw [← overMappingSpaceHomEquiv_eq, Equiv.apply_symm_apply, Category.assoc, pullback.lift_fst,
      ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, braiding_hom_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, braiding_hom_snd_assoc]
  · rw [← overMappingSpaceHomEquiv_eq, ← overMappingSpaceHomEquiv_eq]
    exact (congrArg (· ≫ pullback.fst _ _) (congrArg Subtype.val
      (Equiv.apply_symm_apply _ _))).trans (pullback.lift_fst _ _ _)

end HABook
