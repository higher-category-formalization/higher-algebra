module

public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
import HigherAlgebra.Quasicategories.TruncatedKanComplexes
import HigherAlgebra.Stable.MappingSpaceHomotopyGroups
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Truncated mapping spaces of a stable quasicategory

Let `x` and `y` be objects of a stable quasicategory. The mapping space from `x` to `y` is a loop
space. So its homotopy group of degree `n > 0` at every base point is in bijection with the maps
from `x[n]` to `y` in the homotopy category. Hence the mapping space is `k`-truncated if these maps
are trivial for all `n > k`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiber_kanComplex)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

attribute [local instance] cylinderMappingFiber_kanComplex

variable {C : SSet.{u}}

private theorem IsSuspension.exists_isSuspensionSquare {x y : C _⦋0⦌} (h : IsSuspension x y) :
    ∃ q, IsSuspensionSquare x y q := by
  obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := h
  have key (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : (evalAtVertex v C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ C σ) = σ.app (op ⦋0⦌) v :=
    evalAtVertex_app_functionSpaceVertexEquiv _ _
  refine ⟨SSet.functionSpaceVertexEquiv _ C σ, ⟨⟨(key _).trans h₂, (key _).trans h₃, ?_, ?_⟩, ?_⟩⟩
  · rwa [key]
  · rw [key]
    exact hσ.1
  · rw [Equiv.symm_apply_apply]
    exact hσ.2

variable [C.Quasicategory]

private theorem nonempty_equiv_homotopyGroup_of_eq (hC : IsStable C) {x : ℕ → C _⦋0⦌}
    (hx : ∀ i, IsSuspension (x i) (x (i + 1))) (y : C _⦋0⦌) (n : ℕ) {a b : C _⦋0⦌}
    (ha : x 1 = a) (hb : x (n + 2) = b) (o : (cylinderMappingFiber a y) _⦋0⦌) :
    Nonempty ((mk b ⟶ mk y) ≃ SimplicialHomotopyGroup (cylinderMappingFiber a y) (n + 1) o) := by
  subst ha hb
  choose q hq using fun i => (hx i).exists_isSuspensionSquare
  obtain ⟨a₀, h₀⟩ := exists_isNullMap hC (x 0) y
  obtain ⟨a₁, h₁⟩ := exists_isNullMap hC (x 1) y
  obtain ⟨φ, -, hφ, -⟩ := exists_suspensionLoopMap hC (hq 0) h₀ h₁
  exact ⟨(homotopyGroupEquiv hC (n + 1) hq h₀).trans (deloopEquiv φ hφ o n).symm.toEquiv⟩

/-- Let `s n` be the shifts of an object `s 0` of a stable quasicategory. The homotopy group of
degree `n + 1` of the mapping space from `s 0` to `y`, at any base point, is in bijection with the
maps from `s (n + 1)` to `y` in the homotopy category. -/
theorem IsSuspensionFamily.nonempty_equiv_homotopyGroup (hC : IsStable C) {s : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) (y : C _⦋0⦌) (n : ℕ) (o : (cylinderMappingFiber (s 0) y) _⦋0⦌) :
    Nonempty ((mk (s (n + 1)) ⟶ mk y) ≃
      SimplicialHomotopyGroup (cylinderMappingFiber (s 0) y) (n + 1) o) := by
  refine nonempty_equiv_homotopyGroup_of_eq hC (x := fun i => s (i - 1)) (fun i => ?_) y n
    (congrArg s (by simp)) (congrArg s (by push_cast; ring)) o
  have := hs (i - 1)
  rwa [show (i : ℤ) - 1 + 1 = (i + 1 : ℕ) - 1 by push_cast; ring] at this

/-- Let `s n` be the shifts of an object `s 0` of a stable quasicategory, and let `k` be a natural
number. If there is at most one map from `s n` to `y` in the homotopy category for all `n > k`, then
the mapping space from `s 0` to `y` is `k`-truncated. -/
theorem IsSuspensionFamily.isHomotopyTruncated (hC : IsStable C) {s : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) {y : C _⦋0⦌} {k : ℕ}
    (h : ∀ n : ℤ, k < n → Subsingleton (mk (s n) ⟶ mk y)) :
    IsHomotopyTruncated k (cylinderMappingFiber (s 0) y) := by
  refine isHomotopyTruncated_of_subsingleton (by lia) fun n hn o => ?_
  obtain _ | n := n
  · lia
  obtain ⟨e⟩ := hs.nonempty_equiv_homotopyGroup hC y n o
  have := h (n + 1) (by push_cast at hn; exact hn)
  exact e.symm.subsingleton

end HigherAlgebra.Stable
