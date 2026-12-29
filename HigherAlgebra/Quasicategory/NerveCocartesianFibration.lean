module

public import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# CoCartesian fibrations between nerves

Let `F : E ⥤ C` be a functor of ordinary categories. If every morphism `F.obj a ⟶ N` has a strongly
coCartesian lift with source `a`, then the nerve of `F` is a coCartesian fibration.
-/

public section

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E C : Type u} [SmallCategory E] [SmallCategory C]

/-- The nerve of a functor with strongly coCartesian lifts is a coCartesian fibration. -/
theorem isCocartesianFibration_nerveMap (F : E ⥤ C)
    (h : ∀ (a : E) (N : C) (f : F.obj a ⟶ N), ∃ (b : E) (φ : a ⟶ b),
      F.IsStronglyCocartesian f φ) : IsCocartesianFibration (nerveMap.{u, u} F) := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨(innerFibration_nerve_iff_quasicategory _).2 inferInstance, fun g x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain ⟨M, N, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : F.obj a = M := by
    have := (SSet.yonedaEquiv.symm_apply_eq.1
      ((SSet.yonedaEquiv_symm_comp _ _).symm.trans hx)).trans
        ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
          (congrArg ((nerve C).δ 1) (Equiv.apply_symm_apply SSet.yonedaEquiv _)))
    exact congrArg (fun G : ComposableArrows C 0 ↦ G.left) this
  obtain ⟨b, φ, hφ⟩ := h a N f
  have hc := isCocartesianLift_nerveMap (F := F) φ f
  refine ⟨SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge, (nerve.edgeMk φ).δ_one_yonedaEquiv_symm,
    ?_, hc.2⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ hc.1

end HigherAlgebra.Quasicategory
