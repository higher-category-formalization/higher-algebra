module
public import HASpec.Ch03.S01.S01.I015

import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HigherToposTheory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial
universe u

namespace HABook

private theorem isEquivalenceEdge_of_cocartesian {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) (hp : IsEquivalenceEdge (e ≫ p)) :
    IsEquivalenceEdge e := by
  let f := Edge.mk' (SSet.yonedaEquiv e)
  have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  have hfp : SSet.yonedaEquiv.symm (f.map p).edge = e ≫ p := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf]
  rw [← hf, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  exact (isIso_homMk_iff_nonempty_invStruct f).2
    (nonempty_invStruct_of_isCocartesianEdge f (hf.symm ▸ he)
      ((isIso_homMk_iff_nonempty_invStruct (f.map p)).1
        ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (f.map p)).1 (hfp.symm ▸ hp))))

private theorem trivialKanFibrations_restrict_equivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsEquivalenceEdge e) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e) e
        (stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)) := by
  let p : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹X.Quasicategory›
  have hc : IsCocartesianEdge p e := by
    let f := Edge.mk' (SSet.yonedaEquiv e)
    have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
    rw [← hf]
    let : IsIso (HomotopyCategory.homMk f) :=
      ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff f).1 (hf.symm ▸ he))
    exact isCocartesianEdge_of_isIso_homMk p f
  exact trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate p e hc
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end HABook
