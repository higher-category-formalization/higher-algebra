module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Stable.ExactFunctor
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Exact functors commute with suspension

Let `F : C ⟶ D` be an exact functor between stable quasicategories. We show that `F` commutes with
the suspension functors up to homotopy. The images under `F` of the chosen suspension squares of `C`
and the chosen suspension squares of the images are two families of suspension squares in `D` with
the same vertices at 00. Such families are homotopic.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HigherAlgebra.Pointed
open HigherToposTheory.StronglySaturatedClasses
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [D.Quasicategory] {F : C ⟶ D}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  {τ : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D}

/-- An exact functor between stable quasicategories commutes with the suspension functors up to
homotopy. -/
theorem IsExact.areHomotopic_suspension_comp (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    (hσ : IsSuspensionSection σ) (hτ : IsSuspensionSection τ) :
    AreHomotopic (suspension σ ≫ F) (F ≫ suspension τ) := by
  have ha (x : C _⦋0⦌) : ∃ X S, IsSuspensionSquare X S
      ((σ ≫ (ihom _).map F).app (op ⦋0⦌) x) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isSuspensionSquare_iff.1 (hσ.isSuspensionSquare x)
    refine ⟨_, _, isSuspensionSquare_iff.2 ⟨?_, ?_, rfl, rfl⟩⟩
    · exact hF.isCofiberSequence_comp hC hD h₁
    · exact hF.isZero_app h₂
  have h := (areHomotopic_of_comp_trivialKanFibration
    (trivialKanFibrations_suspensionSquares hD.1 hD.hasCofiber)
    (f := SSet.Subcomplex.lift _ (range_le_suspensionSquares _ ha))
    (g := SSet.Subcomplex.lift (F ≫ τ) (range_le_suspensionSquares _ fun x ↦
      ⟨_, _, hτ.isSuspensionSquare (F.app _ x)⟩)) (by
        rw [SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι_assoc, Category.assoc,
          Category.assoc, hτ.comp_evalAtVertex_zero_zero, ihom_map_comp_evalAtVertex,
          ← Category.assoc, hσ.comp_evalAtVertex_zero_zero, Category.id_comp, Category.comp_id]
        )).comp_right ((suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D)
  rwa [SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι_assoc, Category.assoc,
    Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc] at h

end HigherAlgebra.Stable
