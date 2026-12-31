module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Target evaluation on a comma category

Given a functor `p : C ⟶ O`, consider pairs consisting of `c : C` and an arrow `p c ⟶ y`.
Projection to `y` is a coCartesian fibration, and an edge is coCartesian precisely when
its component in `C` is an equivalence. This is the dual of HTT 2.4.7.12, used before
restricting to active arrows in HA 2.2.4.15 and 2.3.3.32.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HigherToposTheory
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C O : SSet.{u}} (p : C ⟶ O)

local notation "ev₀" => evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O
local notation "ev₁" => evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O

-- The arrow bifibration has the target in the first factor. Base change
-- along 𝟙 × p leaves that component unchanged and replaces the source by c.
private theorem commaBifibration [O.Quasicategory] :
    IsBifibration (lift (pullback.snd p ev₀ ≫ ev₁) (pullback.fst p ev₀)) := by
  have sq : IsPullback (snd O C) (𝟙 O ⊗ₘ p) p (snd O O) := by
    refine IsPullback.of_bot ?_ (tensorHom_snd _ _).symm
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct O O) terminalIsTerminal).flip
    rw [tensorHom_fst, Category.comp_id,
      terminalIsTerminal.hom_ext (p ≫ terminalIsTerminal.from O) (terminalIsTerminal.from C)]
    exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct O C) terminalIsTerminal).flip
  have h : IsBifibration (lift ev₁ ev₀) := isBifibration_arrowEndpoint O
  apply h.of_isPullback (g := pullback.snd p ev₀) (a := 𝟙 O) (b := p)
  refine IsPullback.of_bot ?_ ?_ sq.flip
  · rw [lift_snd, lift_snd]
    exact (IsPullback.of_hasPullback p ev₀).flip
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst, Category.comp_id]
    · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, pullback.condition]

variable [C.Quasicategory] [O.Quasicategory]

/-- For an arbitrary functor of quasicategories, target evaluation on the pullback
of source evaluation along that functor is a coCartesian fibration. -/
public theorem isCocartesianFibration_commaProjection :
    IsCocartesianFibration (pullback.snd p ev₀ ≫ ev₁) := by
  have h := (commaBifibration p).isCocartesianFibration_fst
  rwa [lift_fst] at h

/-- An edge over target evaluation is coCartesian if and only if its projection to
the original source category is an equivalence. -/
public theorem isCocartesianEdge_commaProjection_iff
    (e : (Δ[1] : SSet.{u}) ⟶ pullback p ev₀) :
    IsCocartesianEdge (pullback.snd p ev₀ ≫ ev₁) e ↔
      IsEquivalenceEdge (e ≫ pullback.fst p ev₀) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := ((isBifibration_iff_bifibrationOp _).1
    (commaBifibration p)).isCartesianEdge_snd_iff (opEdgeMap e)
  rw [bifibrationOp_snd, bifibrationOp_fst, lift_fst, lift_snd, ← opEdgeMap_comp] at h
  exact h.trans (isEquivalenceEdge_op_iff (f := e ≫ pullback.fst p ev₀))

end HigherAlgebra.Quasicategory
