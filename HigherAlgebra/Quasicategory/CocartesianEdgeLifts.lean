module

public import HigherToposTheory.Chapter2.CocartesianEdges

/-!
# Lifting edges and triangles along coCartesian edges

Let `p : X ⟶ S` be a map of simplicial sets. We state two lifting properties for edges with given
endpoints. If `p` is a coCartesian fibration, then every edge of `S` has a coCartesian lift with a
given source. If `e : x ⟶ y` is a coCartesian edge and `h : x ⟶ z` an edge with the same source,
then every triangle of `S` with first edge `p(e)` and long edge `p(h)` lifts to a triangle with
first edge `e` and long edge `h`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A coCartesian fibration has a coCartesian lift of each edge `g` with a given source over the
source of `g`. -/
theorem exists_cocartesian_edge (hp : IsCocartesianFibration p) {s t : S _⦋0⦌} (g : Edge s t)
    {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = s) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), p.app (op ⦋1⦌) e.edge = g.edge ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨e, he, heg, hc⟩ :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).2
      (SSet.yonedaEquiv.symm g.edge) (SSet.const x) (by
        rw [SSet.const_comp, hx, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  refine ⟨_, Edge.mk (SSet.yonedaEquiv e)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_const]) rfl, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv heg).trans (Equiv.apply_symm_apply _ _))
  · exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm ▸ hc

private theorem firstOuterHornInitialEdge_zero :
    firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
  apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  exact congrArg stdSimplex.map (by decide)

/-- Let `e : x ⟶ y` be a coCartesian edge and `h : x ⟶ z` an edge. Every triangle of the base with
first edge `p(e)` and long edge `p(h)` lifts to a triangle with first edge `e` and long edge `h`. -/
theorem exists_edge_of_compStruct {x y z : X _⦋0⦌} {e : Edge x y}
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) (h : Edge x z) {a b c : S _⦋0⦌}
    {e' : Edge a b} {f : Edge b c} {h' : Edge a c} (τ : Edge.CompStruct e' f h')
    (hee' : p.app (op ⦋1⦌) e.edge = e'.edge) (hhh' : p.app (op ⦋1⦌) h.edge = h'.edge) :
    ∃ f' : Edge y z, p.app (op ⦋1⦌) f'.edge = f.edge ∧ Nonempty (Edge.CompStruct e f' h) := by
  let H := horn₂₀.isPushout.{u}
  obtain ⟨d, hd₂, hd₁⟩ : ∃ d : (Λ[2, 0] : SSet.{u}) ⟶ X,
      horn₂₀.ι₀₁ ≫ d = SSet.yonedaEquiv.symm e.edge ∧
        horn₂₀.ι₀₂ ≫ d = SSet.yonedaEquiv.symm h.edge :=
    ⟨H.desc _ _ (by rw [e.δ_one_yonedaEquiv_symm, h.δ_one_yonedaEquiv_symm]), H.inl_desc _ _ _,
      H.inr_desc _ _ _⟩
  have sq : CommSq d (horn 2 0).ι p (SSet.yonedaEquiv.symm τ.simplex) := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ.d₂, SSet.yonedaEquiv_symm_comp, hee']
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        τ.d₁, SSet.yonedaEquiv_symm_comp, hhh']⟩
  obtain ⟨l⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 he 0 sq
    (by rw [firstOuterHornInitialEdge_zero]; exact hd₂)).exists_lift
  let t := SSet.yonedaEquiv l.l
  have h₂ : X.δ (2 : Fin 3) t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc,
      l.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₂).trans (Equiv.apply_symm_apply _ _)
  have h₁ : X.δ (1 : Fin 3) t = h.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc,
      l.fac_left]
    exact (congrArg SSet.yonedaEquiv hd₁).trans (Equiv.apply_symm_apply _ _)
  refine ⟨Edge.mk (X.δ (0 : Fin 3) t)
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂).trans e.tgt_eq))
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm.trans
      ((congrArg _ h₁).trans h.tgt_eq)), ?_, ⟨Edge.CompStruct.mk t h₂ rfl h₁⟩⟩
  change p.app (op ⦋1⦌) (X.δ (0 : Fin 3) t) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, l.fac_right,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact τ.d₀

end HigherAlgebra.Quasicategory
