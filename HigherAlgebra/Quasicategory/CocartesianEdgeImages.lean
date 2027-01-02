module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategory.CocartesianLifts
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Images of coCartesian edges

Two coCartesian lifts of an edge with the same source differ by an invertible edge. So a map
between the total spaces of two inner fibrations sends both to coCartesian edges if it sends one of
them to such an edge (`isCocartesianEdge_comp_of_isCocartesianEdge_comp`).
-/

public section

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe v

namespace HigherAlgebra.Quasicategory

variable {X S X' S' : SSet.{v}} [S.Quasicategory] [S'.Quasicategory] {p : X ⟶ S} {p' : X' ⟶ S'}

/-- Let `J : X ⟶ X'` send one coCartesian lift of an edge to a coCartesian edge. Then it sends all
coCartesian lifts with the same source to coCartesian edges. -/
theorem isCocartesianEdge_comp_of_isCocartesianEdge_comp [InnerFibration p] [InnerFibration p']
    (J : X ⟶ X') {e e' : Δ[1] ⟶ X}
    (he : IsCocartesianEdge p e) (he' : IsCocartesianEdge p e')
    (h₀ : stdSimplex.δ 1 ≫ e = stdSimplex.δ 1 ≫ e') (h : e ≫ p = e' ≫ p)
    (hJ : IsCocartesianEdge p' (e ≫ J)) : IsCocartesianEdge p' (e' ≫ J) := by
  let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
  have hx : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e') = x := congrArg _ h₀.symm
  let E : Edge x _ := .mk (SSet.yonedaEquiv e) (SSet.yonedaEquiv_naturality _ e)
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) e)
  let E' : Edge x _ := .mk (SSet.yonedaEquiv e') ((SSet.yonedaEquiv_naturality _ e').trans hx)
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) e')
  have hE : SSet.yonedaEquiv.symm E.edge = e := Equiv.symm_apply_apply _ _
  have hE' : SSet.yonedaEquiv.symm E'.edge = e' := Equiv.symm_apply_apply _ _
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (p := p) E E'
    (hE.symm ▸ he) (hE'.symm ▸ he') ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_comp _ _)))
  have hmap {z z' : X _⦋0⦌} (k : Edge z z') : SSet.yonedaEquiv.symm (k.map J).edge =
      SSet.yonedaEquiv.symm k.edge ≫ J := (SSet.yonedaEquiv_symm_comp _ _).symm
  have h' := (isCocartesianEdge_iff_of_compStruct (p := p') (τ.map J) (by rwa [hmap, hE])).1
    ((isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p' _
        ⟨(I.map J).ofEq (by simp [Edge.mk'_edge])⟩))
  rwa [hmap, hE'] at h'

end HigherAlgebra.Quasicategory
