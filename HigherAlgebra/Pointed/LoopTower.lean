module

public import HigherAlgebra.Limits.TowerLimits
public import HigherAlgebra.Pointed.LoopFunctor
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import Mathlib.CategoryTheory.Functor.OfSequence
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Limits in the loop tower

In the proof of [HA 1.4.2.24](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=149),
the target is pointed and has finite limits. Its loop functor preserves
limits by duality with suspension, without a colimit hypothesis. Thus
finite limits in the homotopy limit of the loop tower exist and are
detected by evaluation at all levels.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C K : SSet.{u}} [C.Quasicategory]
  {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- Every choice of loop functor on a pointed quasicategory with pullbacks
preserves all existing limits. -/
public theorem IsLoopSection.isLimitDiagram_comp (ht : IsLoopSection t)
    (hC : IsPointed C) (hp : AdmitsPullbacks C)
    (c : simplicialLeftCone K ⟶ C) (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ loopFunctor t) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hC
  have ho : IsPointed C.op := ⟨_, (isZero_op_iff z).mpr hz⟩
  have hf := hasCofiber_of_admitsPushouts ho (admitsPushouts_op_of_admitsPullbacks hp)
  have h := ht.isSuspensionSection_oppositeSection.isColimitDiagram_comp ho hf
    (oppositeLimitConeDiagram c) ((isLimitDiagram_iff_isColimitDiagram_opposite c).mp hc)
  rw [suspension_oppositeSection] at h
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).mpr
  change IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c ≫ loopFunctor t))
  erw [Functor.map_comp, ← Category.assoc]
  exact h

/-- Limits of any shape admitted by the target exist in its loop tower
and are computed at every level. In particular the zeroth projection
preserves finite limits when the target admits them. -/
public theorem IsLoopSection.limitDiagrams_loopTower (ht : IsLoopSection t)
    (hC : IsPointed C) (hp : AdmitsPullbacks C)
    (hl : ∀ p : K ⟶ C, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) :
    let Y : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun _ => C) (fun _ => loopFunctor t)
    let T := AmbientTower.towerHomotopyEqualizer Y
    (∀ p : K ⟶ T, ∃ c : simplicialLeftCone K ⟶ T,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
    (∀ c : simplicialLeftCone K ⟶ T, IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram
      (c ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩)) := by
  intro Y T
  let : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs C.Quasicategory
  apply HigherAlgebra.Limits.limitDiagrams_towerHomotopyEqualizer Y (fun _ => hl)
  intro n c hc
  have h : Y.map (homOfLE (Nat.le_succ n)).op = loopFunctor t :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => C) (fun _ => loopFunctor t) n
  rw [h]
  exact ht.isLimitDiagram_comp hC hp c hc

end HigherAlgebra.Pointed
