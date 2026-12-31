module

public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.FactorizationSystems.CocartesianLift
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Lifting a factorization system along Cartesian edges

This is the Cartesian dual of Higher Algebra, Proposition 2.1.2.5. It applies to
Remark 2.3.3.8, where the right class consists of active arrows. Only the
arrows of that class need Cartesian lifts with prescribed target.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.FactorizationSystems

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- Orthogonality of the images implies orthogonality if the right edge is Cartesian.
The map between the quasicategories can be arbitrary. -/
theorem isOrthogonal_of_isCartesianEdge (p : C ⟶ D) {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (hg : IsCartesianEdge p g) (h : IsOrthogonal (f ≫ p) (g ≫ p)) : IsOrthogonal f g := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  apply isOrthogonal_op_iff.mp
  refine isOrthogonal_of_isCocartesianEdge (SSet.opFunctor.map p)
    ((isCartesianEdge_iff_isCocartesianEdge_op p g).mp hg) ?_
  simpa only [edgeOp, Functor.map_comp, Category.assoc] using isOrthogonal_op_iff.mpr h

/-- Suppose every edge of the right class admits a Cartesian lift with any
prescribed target. The edges over the left class and the Cartesian edges
over the right class then form a factorization system on the total space. -/
theorem isFactorizationSystem_of_exists_isCartesianEdge (p : C ⟶ D) [InnerFibration p]
    {L R : Set ((Δ[1] : SSet.{u}) ⟶ D)} (F : IsFactorizationSystem L R)
    (hp : ∀ (x : C _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ D),
      stdSimplex.δ 0 ≫ a = SSet.const (p.app (op ⦋0⦌) x) → a ∈ R →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
          stdSimplex.δ 0 ≫ e = SSet.const x ∧ e ≫ p = a ∧ IsCartesianEdge p e) :
    IsFactorizationSystem {e | e ≫ p ∈ L} {e | IsCartesianEdge p e ∧ e ≫ p ∈ R} := by
  have he' {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsEquivalenceEdge e) : IsEquivalenceEdge (e ≫ p) :=
    UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor he p
  refine isFactorizationSystem_of_isOrthogonal_of_exists ?_ ?_ ?_ ?_
  · intro f g hf hg
    exact isOrthogonal_of_isCartesianEdge p hg.1 (F.orthogonal hf hg.2)
  · intro h
    obtain ⟨τ, h₁, h₂, h₀⟩ := F.exists_factorization (h ≫ p)
    -- The last edge and long edge have the same target.
    have ht : stdSimplex.δ (0 : Fin 2) ≫ h = SSet.const (edgeTarget h) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
    have ha : stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ τ =
        SSet.const (p.app (op ⦋0⦌) (edgeTarget h)) := by
      have hδ : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
        (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl).symm
      rw [← Category.assoc, hδ, Category.assoc, h₁, ← Category.assoc, ht, SSet.const_comp]
    obtain ⟨e, ht', hep, he⟩ := hp _ _ ha h₀
    obtain ⟨σ, hσ, rfl, rfl⟩ := he.exists_triangle h (ht.trans ht'.symm) τ hep.symm h₁
    refine ⟨σ, rfl, ?_, ?_, ?_⟩
    · change (_ ≫ σ) ≫ p ∈ L
      rwa [Category.assoc]
    · rwa [hσ]
    · rwa [Category.assoc]
  · intro σ hσ he
    change (_ ≫ σ) ≫ p ∈ L
    rw [Category.assoc]
    refine F.left_comp (σ ≫ p) ?_ ?_
    · rw [← Category.assoc]; exact hσ
    · rw [← Category.assoc]; exact F.left_of_isEquivalenceEdge (he' he)
  · intro σ hσ he
    refine ⟨(isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ hσ.1).mp ?_, ?_⟩
    · have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p
        (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)))).mp he).1
      rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h
    · rw [Category.assoc]
      refine F.right_comp (σ ≫ p) ?_ ?_
      · rw [← Category.assoc]; exact F.right_of_isEquivalenceEdge (he' he)
      · rw [← Category.assoc]; exact hσ.2

end HigherAlgebra.FactorizationSystems
