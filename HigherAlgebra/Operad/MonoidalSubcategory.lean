module

public import HigherAlgebra.Operad.FullSubcategory
public import HigherAlgebra.Operad.MultimorphismSpace
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Subcategories that are stable under the operations of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. Let `D`
be a class of objects of `X` over `⟨1⟩` that is closed under equivalences over the identity. It is
stable under the operations of `p` if the target of a `p`-coCartesian edge over the active morphism
`⟨n⟩ ⟶ ⟨1⟩` belongs to `D` whenever its source is a direct sum of objects of `D`
(`IsStableUnderOperations r p D`).

In this case the direct sums of objects of `D` are preserved along all `p`-coCartesian edges
(`IsStableUnderOperations.directSums_of_isCocartesianEdge`). For the proof, each component of the
target is reached by a `p`-coCartesian edge to an object over `⟨1⟩`. Such an edge is an inert edge
followed by an edge over an active morphism. It follows that the restriction of `p` to the full
subcategory on the direct sums is a coCartesian fibration, and that the inclusion preserves and
detects coCartesian edges.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherAlgebra.FinitePointed (IsInert allToOne isInert_ρ ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}}

/-- The class `D` of objects of `X` is stable under the operations of `p`: if `x` is a direct sum of
objects of `D` along `p`-coCartesian edges, then the target of a `p`-coCartesian edge from `x` over
the active morphism to `⟨1⟩` belongs to `D`. -/
def IsStableUnderOperations (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (D : X _⦋0⦌ → Prop) :
    Prop :=
  ∀ ⦃N : FinitePointed.{u}⦄ ⦃x y : X _⦋0⦌⦄ ⦃z : ULift.{u} (Fin N.arity) → X _⦋0⦌⦄
    ⦃e : ∀ i, Edge x (z i)⦄ ⦃d : Edge x y⦄,
    IsDirectSum r (fun i ↦ p.app (op ⦋0⦌) (z i)) (p.app (op ⦋0⦌) x) (fun i ↦ (e i).map p) →
      (∀ i, IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge)) →
        EdgeOver (p ≫ r) d (allToOne N) → IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge) →
          (∀ i, D (z i)) → D y

namespace IsStableUnderOperations

variable [X.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
  {D : X _⦋0⦌ → Prop}

/-- An edge factors as a coCartesian lift of an inert morphism, followed by an edge over a morphism
that sends only the basepoint to the basepoint. -/
private theorem exists_factorization {q : X ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q)
    {x z : X _⦋0⦌} (d : Edge x z) : ∃ (y : X _⦋0⦌) (e : Edge x y) (k : Edge y z),
      Nonempty (Edge.CompStruct e k d) ∧
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), IsInert f ∧ IsCocartesianLift q e f) ∧
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), EdgeOver q k f ∧
        f.toFun ⁻¹' {none} = {none} := by
  obtain ⟨σ, h₁, h₂, h₀⟩ := hq.isFactorizationSystem.exists_factorization
    (SSet.yonedaEquiv.symm d.edge)
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂ h₀
  have h₁ : X.δ 1 σ = d.edge := SSet.yonedaEquiv.symm.injective h₁
  let e : Edge x (X.δ 0 (X.δ 2 σ)) := Edge.mk (X.δ 2 σ)
    ((X.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) σ).trans
      ((congrArg _ h₁).trans d.src_eq)) rfl
  let k : Edge (X.δ 0 (X.δ 2 σ)) z := Edge.mk (X.δ 0 σ)
    (X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) σ).symm
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) σ).symm.trans
      ((congrArg _ h₁).trans d.tgt_eq))
  obtain ⟨M, N, f, hf, hf'⟩ := h₀
  exact ⟨_, e, k, ⟨Edge.CompStruct.mk σ rfl rfl h₁⟩, isInertEdge_iff.1 h₂, M, N, f,
    (symm_edge_comp_eq_nerveEdge_iff k f).1 hf, hf'⟩

/-- A `p`-coCartesian edge from a direct sum of objects of `D` to an object over `⟨1⟩` ends at an
object of `D`. -/
private theorem of_directSums (h : IsStableUnderOperations r p D) (hp : IsCocartesianFibration p)
    (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D) {x z : X _⦋0⦌} {d : Edge x z}
    (hd : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (hz : (p ≫ r).app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hx : directSums (p ≫ r) D (HomotopyCategory.mk x)) : D z := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hpr := hr.comp hp
  obtain ⟨y, e, k, ⟨τ⟩, ⟨M, N, a, ha, he⟩, ⟨N', K, b, hk, hb⟩⟩ := exists_factorization hpr d
  obtain rfl : N' = N := nerveEquiv.symm.injective (hk.source.symm.trans he.1.target)
  obtain rfl : K = FinitePointed.obj 1 := nerveEquiv.symm.injective (hk.target.symm.trans hz)
  obtain rfl := (FinitePointed.preimage_none_eq_iff b).1 hb
  have hy := (hD.isSuboperad hpr).of_isCocartesianLift ha he hx
  obtain ⟨w, c, -, hc⟩ := hpr.exists_isDirectSum he.1.target
  have hc' (i) := hr.isCocartesianLift_map hp (isInert_ρ N' i) (hc.2 i)
  exact h ⟨hc.1, fun i ↦ (hc' i).1⟩ (fun i ↦ (hc' i).2) hk
    ((isCocartesianEdge_iff_of_compStruct τ (hr.isCocartesianLift_map hp ha he).2).2 hd)
      ((hD.directSums_iff hc).1 hy)

/-- If `D` is stable under the operations of `p`, then the direct sums of objects of `D` are
preserved along `p`-coCartesian edges. -/
theorem directSums_of_isCocartesianEdge (h : IsStableUnderOperations r p D)
    (hp : IsCocartesianFibration p) (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D)
    {x y : X _⦋0⦌} (e : Edge x y) (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hx : directSums (p ≫ r) D (HomotopyCategory.mk x)) :
    directSums (p ≫ r) D (HomotopyCategory.mk y) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective ((p ≫ r).app (op ⦋0⦌) y)
  obtain ⟨z, c, hz, hc⟩ := (hr.comp hp).exists_isDirectSum hN
  refine (hD.directSums_iff hc).2 fun i ↦ ?_
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct e (c i)
  exact h.of_directSums hp hr hD ((isCocartesianEdge_iff_of_compStruct τ he).1
    (hr.isCocartesianLift_map hp (isInert_ρ N i) (hc.2 i)).2) (hz i) hx

/-- If `D` is stable under the operations of `p`, then the restriction of `p` to the full
subcategory on the direct sums of objects of `D` is a coCartesian fibration. -/
theorem isCocartesianFibration (h : IsStableUnderOperations r p D)
    (hp : IsCocartesianFibration p) (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D) :
    IsCocartesianFibration ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p) :=
  isCocartesianFibration_fullSubcategory_ι_comp hp
    (h.directSums_of_isCocartesianEdge hp hr hD)

/-- If `D` is stable under the operations of `p`, then an edge of the full subcategory on the direct
sums of objects of `D` is coCartesian for the restriction of `p` if and only if it is
`p`-coCartesian. -/
theorem isCocartesianEdge_iff (h : IsStableUnderOperations r p D)
    (hp : IsCocartesianFibration p) (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D)
    {x y : (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u}) _⦋0⦌} {e : Edge x y} :
    IsCocartesianEdge ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p)
        (SSet.yonedaEquiv.symm e.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm
        (e.map (fullSubcategory X (directSums (p ≫ r) D)).ι).edge) :=
  isCocartesianEdge_fullSubcategory_ι_comp_iff_of_isCocartesianFibration hp
    (h.directSums_of_isCocartesianEdge hp hr hD)

end IsStableUnderOperations

end HigherAlgebra.Operad
