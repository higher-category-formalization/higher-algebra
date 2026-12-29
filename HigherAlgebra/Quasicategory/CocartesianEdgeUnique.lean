module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Uniqueness of factorizations through a coCartesian edge

Let `e : x ⟶ y` be a coCartesian edge and let `f` and `f'` be edges from `y` to `z`. If two
triangles with first edge `e`, second edges `f` and `f'` and the same long edge have the same image
in the base, then `f` and `f'` are homotopic (`nonempty_compStruct_id_of_isCocartesianEdge`). The
homotopy is a face of a 3-simplex that fills an outer horn.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} {x y z : X _⦋0⦌}

private theorem firstOuterHornInitialEdge_one :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 1 =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
  rw [← cancel_mono (horn 3 (0 : Fin 4)).ι, Category.assoc, horn.ι_ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 1).trans ?_
  refine Eq.trans ?_ (stdSimplex.map_comp (SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ (3 : Fin 4)))
  exact congrArg stdSimplex.map (by decide)

/-- Let `e` be a coCartesian edge. If two triangles with first edge `e` and the same long edge have
the same image in the base, then their second edges are homotopic. -/
theorem nonempty_compStruct_id_of_isCocartesianEdge {e : Edge x y}
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) {f f' : Edge y z} {h : Edge x z}
    (τ : Edge.CompStruct e f h) (τ' : Edge.CompStruct e f' h)
    (hτ : p.app (op ⦋2⦌) τ.simplex = p.app (op ⦋2⦌) τ'.simplex) :
    Nonempty (Edge.CompStruct f (Edge.id z) f') := by
  let κ : Edge.CompStruct h (Edge.id z) h := .compId h
  let G (j : Fin 4) (_ : j ≠ 0) : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm
    (if j = 1 then κ.simplex else if j = 2 then τ'.simplex else τ.simplex)
  have hs {s s' : X _⦋2⦌} (j k : Fin 3) (h : X.δ j s = X.δ k s') :
      stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s = stdSimplex.δ k ≫ SSet.yonedaEquiv.symm s' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h]
  have hG : horn.IsCompatible (i := (0 : Fin 4)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide)
    · exact hs _ _ (κ.d₁.trans τ'.d₁.symm)
    · exact hs _ _ (κ.d₂.trans τ.d₁.symm)
    · exact hs _ _ (τ'.d₂.trans τ.d₂.symm)
  have hd (j : Fin 4) (hj : j ≠ 0) : horn.ι 0 j hj ≫ hG.desc = G j hj := hG.ι_desc j hj
  have sq : CommSq hG.desc (horn 3 (0 : Fin 4)).ι p
      (SSet.yonedaEquiv.symm (S.σ (2 : Fin 3) (p.app _ τ.simplex))) := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hd, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_comp]
    congr 1
    fin_cases j
    · exact absurd rfl hj
    · change p.app _ (X.σ (1 : Fin 2) h.edge) =
        S.δ (1 : Fin 4) (S.σ (2 : Fin 3) (p.app _ τ.simplex))
      rw [SSet.σ_naturality_apply, ← τ.d₁, SSet.δ_naturality_apply]
      exact (SSet.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).symm
    · exact hτ.symm.trans (SSet.δ_comp_σ_self_apply (2 : Fin 3) _).symm
    · exact (SSet.δ_comp_σ_succ_apply (2 : Fin 3) _).symm⟩
  obtain ⟨l⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 he 1 sq (by
    rw [firstOuterHornInitialEdge_one, Category.assoc, hd]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₂))).exists_lift
  let L : X _⦋3⦌ := SSet.yonedaEquiv l.l
  have hl (j : Fin 4) (hj : j ≠ 0) : X.δ j L = SSet.yonedaEquiv (G j hj) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 4) j hj, Category.assoc, l.fac_left,
      hd]
  have hδ (j : Fin 3) : X.δ j (X.δ (0 : Fin 4) L) =
      X.δ (0 : Fin 3) (SSet.yonedaEquiv (G j.succ (Fin.succ_ne_zero j))) := by
    rw [← hl _ (Fin.succ_ne_zero j)]
    exact (SSet.δ_comp_δ_apply (Fin.zero_le j) L).symm
  refine ⟨Edge.CompStruct.mk (X.δ (0 : Fin 4) L) ?_ ?_ ?_⟩
  · exact (hδ 2).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans τ.d₀)
  · exact (hδ 0).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans κ.d₀)
  · exact (hδ 1).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans τ'.d₀)

end HigherAlgebra.Quasicategory
