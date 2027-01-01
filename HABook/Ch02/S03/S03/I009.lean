module

public import HASpec.Ch02.S03.S03.I009
import HigherAlgebra.Fibrations.LocallyCocartesianComposition
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Operad
open HigherAlgebra.Quasicategory (isLocallyCocartesianEdge_comp)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)

open scoped Simplicial

universe u

namespace HABook

section

variable {D O O' P : SSet.{u}} {q : D ⟶ O} {g : O' ⟶ O} {a : P ⟶ D} {q' : P ⟶ O'}
  {p : O ⟶ FinitePointed.nerve.{u}} {p' : O' ⟶ FinitePointed.nerve.{u}}

/-- Pair the locally coCartesian projection lift with the inert lift along the operad fibration. -/
private theorem hasProjectionLifts_of_approximationPullback [O.Quasicategory] [O'.Quasicategory]
    (square : IsPullback a q' q g) (hg : IsOperadFibration p' p g)
    (hp' : HasInertLifts p') (h : HasProjectionLifts p q) :
    HasProjectionLifts p' q' := by
  intro x N hx j
  have w : a ≫ q ≫ p = q' ≫ p' := by
    rw [← Category.assoc, square.w, Category.assoc, hg.1.1]
  obtain ⟨e, he, heρ, heLocal, heInert⟩ := h (a.app (op ⦋0⦌) x) N
    (by simpa only [← w, NatTrans.comp_app_apply] using hx) j
  have hs : stdSimplex.δ 1 ≫ (e ≫ q) = SSet.const ((q' ≫ g).app (op ⦋0⦌) x) := by
    rw [← Category.assoc, he, SSet.const_comp, ← NatTrans.comp_app_apply, square.w]
  let d : Edge ((q' ≫ g).app (op ⦋0⦌) x) (O.δ 0 (SSet.yonedaEquiv (e ≫ q))) :=
    Edge.mk (SSet.yonedaEquiv (e ≫ q))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs, ← SSet.yonedaEquiv_symm_zero,
        Equiv.apply_symm_apply]) rfl
  have hd : SSet.yonedaEquiv.symm d.edge = e ≫ q := Equiv.symm_apply_apply _ _
  obtain ⟨_, l, hl, hlg⟩ := hg.exists_inertLift hp' (q'.app (op ⦋0⦌) x) d (hd.symm ▸ heInert)
  let lMap := SSet.yonedaEquiv.symm l.edge
  have hw : e ≫ q = lMap ≫ g := by
    rw [← hd, SSet.yonedaEquiv_symm_comp, hlg]
  let v := square.lift e lMap hw
  have hva : v ≫ a = e := square.lift_fst _ _ _
  have hvq : v ≫ q' = lMap := square.lift_snd _ _ _
  refine ⟨v, square.hom_ext ?_ ?_, ?_, ?_, hvq ▸ hl⟩
  · rw [Category.assoc, hva, he, SSet.const_comp]
  · rw [Category.assoc, hvq, l.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  · rw [← w, ← Category.assoc, hva, heρ]
  · rw [← w]
    refine isLocallyCocartesianEdge_comp a (q ≫ p) v
      (isCocartesianEdge_of_isPullback square.flip v ?_) (hva ▸ heLocal)
    rw [hvq]
    exact ((hg.isInertEdge_iff lMap).1 hl).1

/-- Pair a Cartesian lift with the prescribed active edge in the new target. -/
private theorem hasActiveCartesianLifts_of_approximationPullback
    (square : IsPullback a q' q g) (w : g ≫ p = p')
    (h : HasActiveCartesianLifts p q) : HasActiveCartesianLifts p' q' := by
  intro x α hαx hα
  have ht : stdSimplex.δ 0 ≫ (α ≫ g) = SSet.const (q.app (op ⦋0⦌) (a.app (op ⦋0⦌) x)) := by
    rw [← Category.assoc, hαx, SSet.const_comp, ← NatTrans.comp_app_apply, ← square.w,
      NatTrans.comp_app_apply]
  obtain ⟨M, N, m, hm, hactive⟩ := hα
  have hm' : (α ≫ g) ≫ p = nerveEdge m := by rwa [Category.assoc, w]
  obtain ⟨e, he, hw, heCart⟩ := h (a.app (op ⦋0⦌) x) (α ≫ g) ht ⟨M, N, m, hm', hactive⟩
  let v := square.lift e α hw
  have hva : v ≫ a = e := square.lift_fst _ _ _
  have hvq : v ≫ q' = α := square.lift_snd _ _ _
  refine ⟨v, square.hom_ext ?_ ?_, hvq, isCartesianEdge_of_isPullback square v (hva ▸ heCart)⟩
  · rw [Category.assoc, hva, he, SSet.const_comp]
  · rw [Category.assoc, hvq, hαx, SSet.const_comp]

end

/-- Higher Algebra, Remark 2.3.3.9 (September 2017, p. 260).
Pull back the approximation factorization along the operad fibration. -/
public theorem operadApproximationBaseChange : HASpec.operadApproximationBaseChange.{u} := by
  intro C O O' _ _ _ p p' f g _ hp' hg hf P a f' square
  obtain ⟨D, hD, i, q, fac, hi, hq, hProj, hActive⟩ := hf
  have : D.Quasicategory := hD
  let b := pullback.fst q g
  let q' := pullback.snd q g
  have replacement : IsPullback b q' q g := IsPullback.of_hasPullback q g
  have w : (a ≫ i) ≫ q = f' ≫ g := by
    rw [Category.assoc, fac, square.w]
  let j := replacement.lift (a ≫ i) f' w
  have hj₁ : j ≫ b = a ≫ i := replacement.lift_fst _ _ _
  have hj₂ : j ≫ q' = f' := replacement.lift_snd _ _ _
  have hq' : IsCategoricalFibration q' :=
    IsCategoricalFibration.of_categoricalFibrations (categoricalFibrations.of_isPullback replacement
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq))
  have : InnerFibration q' := hq'.innerFibration
  have hg' := categoricalFibrations_le_quasicategoryIsofibrations g
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations g).1 hg.2)
  have hj : IsCategoricalEquivalence j := IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_of_pullbackMap square replacement hg' hg'
      ((Category.comp_id _).trans fac.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
      hi.categoricalEquivalences (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      hj₁ (hj₂.trans (Category.comp_id _).symm))
  exact ⟨_, quasicategory_of_innerFibration q', j, q', hj₂, hj, hq',
    hasProjectionLifts_of_approximationPullback replacement hg hp'.1 hProj,
    hasActiveCartesianLifts_of_approximationPullback replacement hg.1.1 hActive⟩

end HABook
