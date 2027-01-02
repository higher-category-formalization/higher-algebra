module

public import HigherAlgebra.Operad.FinalObjects
public import HigherAlgebra.Operad.InertEdge
public import HigherToposTheory.Chapter5.FactorizationHelpers
-- `compare_fibers` and `compare_composites` compare the inertness of a map and of its composite
-- with an inert map, for finite pointed sets and for the edges of a triangle.
import all HigherAlgebra.Operad.SemiInert
-- `isInertEdge_of_target_over_zero` states that arrows with target over `⟨0⟩` are inert.
import all HigherAlgebra.Module.NullArrowRestriction
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Inert edges in triangles

If `f` is an inert morphism of finite pointed sets, then `f ≫ g` is inert if and only if `g` is
inert (`FinitePointed.isInert_comp_iff`).

Let `p : X ⟶ N(Fin⁎)` be a map from a quasicategory. We collect rules for the edges of a 2-simplex
of `X`. If its first edge is inert, then the last edge is inert if and only if the long edge is
inert (`isInertEdge_last_iff_long`). If its last edge is an equivalence, then the first edge is
inert if and only if the long edge is inert (`isInertEdge_first_iff_long`).

If `p` is an ∞-operad, then each edge whose target is a final object of `X` is inert
(`IsInfinityOperad.isInertEdge_of_isFinal`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (isInertEdge_of_isEquivalenceEdge)
open HigherAlgebra.Module (isInertEdge_of_target_over_zero)
open HigherAlgebra.Quasicategories (IsTriangle)
open Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A map of finite pointed sets sends only ordinary elements to ordinary elements. -/
theorem FinitePointed.exists_eq_some {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : Option (ULift.{u} (Fin M.arity))} {i : ULift.{u} (Fin N.arity)}
    (h : f.toFun x = some i) : ∃ j, x = some j := by
  cases x with
  | none => exact absurd (f.map_point.symm.trans h) (Option.some_ne_none _).symm
  | some j => exact ⟨j, rfl⟩

/-- Let `f` be an inert morphism. Then `f ≫ g` is inert if and only if `g` is inert. -/
theorem FinitePointed.isInert_comp_iff {M N P : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (g : N ⟶ P) : IsInert (f ≫ g) ↔ IsInert g :=
  (Operad.compare_fibers hf g).2

namespace Operad

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- If the first edge of a 2-simplex is inert, then the last edge is inert if and only if the long
edge is inert. -/
theorem isInertEdge_last_iff_long (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsInertEdge p (stdSimplex.δ 2 ≫ σ)) :
    IsInertEdge p (stdSimplex.δ 0 ≫ σ) ↔ IsInertEdge p (stdSimplex.δ 1 ≫ σ) := by
  obtain ⟨x, y, z, e, f, g, h₂, h₀, h₁, ⟨τ⟩⟩ :=
    IsTriangle.exists_edges (X := X) ⟨σ, rfl, rfl, rfl⟩
  rw [← h₂] at h
  rw [← h₀, ← h₁]
  exact (compare_composites τ h).2.2

/-- If the last edge of a 2-simplex is an equivalence, then the first edge is inert if and only if
the long edge is inert. -/
theorem isInertEdge_first_iff_long (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ)) :
    IsInertEdge p (stdSimplex.δ 2 ≫ σ) ↔ IsInertEdge p (stdSimplex.δ 1 ≫ σ) := by
  obtain ⟨x, y, z, e, f, g, h₂, h₀, h₁, ⟨τ⟩⟩ :=
    IsTriangle.exists_edges (X := X) ⟨σ, rfl, rfl, rfl⟩
  rw [← h₀] at h
  rw [← h₂, ← h₁]
  refine ⟨fun he ↦ (compare_composites τ he).2.2.1 (isInertEdge_of_isEquivalenceEdge h),
    fun hg ↦ ?_⟩
  have := (isEquivalenceEdge_edge_iff f).1 h
  obtain ⟨k, hk⟩ : ∃ k : Edge z y, homMk k = inv (homMk f) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (inv (homMk f))
  have hk' : IsIso (homMk k) := hk ▸ IsIso.inv_isIso
  obtain ⟨τ'⟩ : Nonempty (Edge.CompStruct g k e) := nonempty_compStruct_iff.2 (by
    rw [hk, ← homMk_comp_homMk τ, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  exact (compare_composites τ' hg).2.2.1 (isInertEdge_of_isEquivalenceEdge
    ((isEquivalenceEdge_edge_iff k).2 hk'))

/-- In an ∞-operad each edge whose target is a final object is inert. -/
theorem IsInfinityOperad.isInertEdge_of_isFinal (hp : IsInfinityOperad p)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsFinal X (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e))) :
    IsInertEdge p e := by
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  have hy : IsFinal X (X.δ 0 d) := by
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact (congrArg (fun z ↦ IsFinal X (X.δ 0 z)) (Equiv.apply_symm_apply _ d)).mp h
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) (X.δ 1 d))
  obtain ⟨f, hf⟩ := exists_edgeOver (Edge.mk' d) hM (((finalObjectsOfOperad X p hp).1 _).1 hy)
  exact isInertEdge_of_target_over_zero hp _ hf

end Operad

end HigherAlgebra
