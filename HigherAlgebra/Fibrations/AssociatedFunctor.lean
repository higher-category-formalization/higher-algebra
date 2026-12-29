module

public import HigherToposTheory.Chapter5.CocartesianSectionPullback

/-!
# Associated functors of coCartesian fibrations over an edge

Let `e` be an edge from `s` to `t` in the base of a map `p`. A functor `F` from the fiber over `s`
to the fiber over `t` is associated to `e` if there is a natural family of edges from the inclusion
of the first fiber to its composite with `F` that is coCartesian at each object. The pullback of `p`
along `e` is a map to `Δ[1]`, and `IntervalCorrespondence.IsAssociatedLeft` expresses the same
condition for the fibers of this pullback. We compare the two.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {X S : SSet.{u}}

private theorem exists_fiber_iso (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) {w : (Δ[0] : SSet.{u}) ⟶ S} (hw : v ≫ e = w) :
    ∃ α : pullback p w ≅ pullback (pullback.snd p e) v,
      α.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  subst hw
  refine ⟨(pullbackLeftPullbackSndIso p e v).symm, ?_⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq, pullbackLeftPullbackSndIso_hom_fst]

/-- Let `H` be a homotopy over the edge `e` from the inclusion of the fiber over `s` to its
composite with `F`, and suppose that `H` is a coCartesian edge at each object. Then `F` is
associated to the pullback of `p` along `e`, up to the canonical identifications `α` and `β` of
the fibers. -/
theorem exists_isAssociatedLeft {p : X ⟶ S} {s t : S _⦋0⦌} (e : Edge s t)
    {F : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⟶
      pullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)}
    (H : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⊗ Δ[1] ⟶
      pullback p (SSet.yonedaEquiv.symm e.edge))
    (h : H ≫ pullback.snd p (SSet.yonedaEquiv.symm e.edge) = snd _ _)
    (h₀ : ι₀ ≫ H ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₁ : ι₁ ≫ H ≫ pullback.fst _ _ = F ≫ pullback.fst _ _)
    (hH : ∀ x, IsCocartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm e.edge))
      (lift (SSet.const x) (𝟙 _) ≫ H)) :
    ∃ (α : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅
          correspondenceFiber (pullback.snd p (SSet.yonedaEquiv.symm e.edge)) 0)
      (β : pullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ≅
          correspondenceFiber (pullback.snd p (SSet.yonedaEquiv.symm e.edge)) 1),
      (strictSectionIntervalCorrespondence
        (pullback.snd p (SSet.yonedaEquiv.symm e.edge))).IsAssociatedLeft
          (α.inv ≫ F ≫ β.hom) := by
  obtain ⟨α, hα⟩ := exists_fiber_iso p (SSet.yonedaEquiv.symm e.edge)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (w := SSet.const s) (by
      rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  obtain ⟨β, hβ⟩ := exists_fiber_iso p (SSet.yonedaEquiv.symm e.edge)
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (w := SSet.const t) (by
      rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  let q := pullback.snd p (SSet.yonedaEquiv.symm e.edge)
  have hsnd (i : Fin 2) {K : SSet.{u}} (a : K ⟶ correspondenceFiber q i) :
      a ≫ pullback.fst _ _ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    rw [pullback.condition, ← Category.assoc, SSet.comp_const]
  refine ⟨α, β, ⟨(α.inv ▷ Δ[1]) ≫ H, ?_, ?_, ?_⟩, fun x => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ h).trans
      (CartesianMonoidalCategory.whiskerRight_snd _ _))
  · change ι₀ ≫ (α.inv ▷ Δ[1]) ≫ H = 𝟙 _ ≫ pullback.fst _ _
    rw [ι₀_comp_assoc, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₀, ← hα, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, Category.assoc, h, ι₀_snd, SSet.comp_const]
      exact ((Category.id_comp _).symm.trans (hsnd 0 (𝟙 _))).symm
  · change ι₁ ≫ (α.inv ▷ Δ[1]) ≫ H = (α.inv ≫ F ≫ β.hom) ≫ 𝟙 _ ≫ pullback.fst _ _
    rw [ι₁_comp_assoc, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, ← hβ]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, h, ι₁_snd, SSet.comp_const]
      exact ((Category.assoc _ _ _).trans (hsnd 1 _)).symm
  · have := hH (α.inv.app _ x)
    change IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ (α.inv ▷ Δ[1]) ≫ H)
    rwa [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

end HigherAlgebra.Fibrations
