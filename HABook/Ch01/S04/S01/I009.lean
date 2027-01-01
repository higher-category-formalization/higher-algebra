module

public import HASpec.Ch01.S04.S01.I009
import HigherAlgebra.BrownRepresentability.CohomologyRepresentability

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.BrownRepresentability HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HABook

/-- Higher Algebra, Remark 1.4.1.9. Each degree of a cohomology theory takes coproducts
to products and sends pushout squares to weak pullbacks. -/
theorem cohomologyTheorySatisfiesBrownConditions :
    HASpec.cohomologyTheorySatisfiesBrownConditions.{u, v, w} := by
  unfold HASpec.cohomologyTheorySatisfiesBrownConditions
  intro K coneLeg mkEdge1 squareEdge eTop eLeft eRight eBottom Squares square SuspensionSection
    suspension C _ hPt hColim PreservesCoproducts IsZeroElement' ExactOnCofiber' s hs H δ hH n
  refine ⟨(hH n).1, ?_⟩
  have sides (σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C) :
      IsSquareWithSides σ (eTop.map σ) (eLeft.map σ) (eRight.map σ) (eBottom.map σ) := by
    have side {e : ((Δ[1] : SSet.{max v u}) ⊗ Δ[1]) _⦋1⦌}
        {f : (Δ[1] : SSet.{max v u}) ⟶ Δ[1] ⊗ Δ[1]} (h : e = SSet.yonedaEquiv f) :
        SSet.yonedaEquiv.symm (σ.app (op ⦋1⦌) e) = f ≫ σ := by
      rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    refine ⟨side (e := eTop.edge) ?_, side (e := eLeft.edge) ?_,
      side (e := eRight.edge) ?_, side (e := eBottom.edge) ?_⟩
    all_goals
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl
  have hCoprod (m : ℤ) (I : Type u)
      (q : simplicialJoin (nerve (Discrete (ULift.{v} I))) (Δ[0] : SSet.{max v u}) ⟶ C)
      (hq : IsColimitDiagram q) :
      Function.Bijective (fun x : (H m).obj (op (mk (colimitConeApex q))) ↦
        fun i : I ↦ (H m).map (homMk (colimitConeLeg q (discreteVertex (ULift.up i)))).op x) := by
    have h : (fun x : (H m).obj (op (mk (colimitConeApex q))) ↦
        fun i : I ↦ (H m).map (homMk (colimitConeLeg q (discreteVertex (ULift.up i)))).op x) =
        (fun x : (H m).obj (op (mk (q.app (op ⦋0⦌) (simplicialRightConeVertex (K I))))) ↦
          fun β : I ↦ (H m).map (homMk ((coneLeg I β).map q)).op x) := by
      funext x i
      refine congrArg (fun e ↦ (H m).map (homMk e).op x) (Edge.ext ?_)
      exact (colimitConeLeg_edge q _).trans (SSet.yonedaEquiv_comp _ _)
    exact h.symm ▸ (hH m).1 I q hq
  have hExact (m : ℤ) : ExactOnCofiber.{max v u, w} (H m) := by
    intro σ x y z f g hσ η hη
    -- Identify the three vertices before comparing the two represented morphisms.
    have hx := hσ.app_zero_zero
    have hy : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = y := hσ.top.app_one
    have hz := hσ.app_one_one
    subst hx hy hz
    have hf : f = homMk (eTop.map σ) :=
      hσ.top.unique ⟨eTop.map σ, (sides σ).left, rfl⟩
    have hg : g = homMk (eRight.map σ) :=
      hσ.right.unique ⟨eRight.map σ, (sides σ).bottom, rfl⟩
    subst hf hg
    exact (hH m).2 σ hσ.isCofiberSequence.1 hσ.isCofiberSequence.2 η hη
  intro σ hσ
  exact cohomology_pushout_amalgamation hPt hColim (isSuspensionSection_iff.2 hs)
    H δ hCoprod hExact n hσ (sides σ)

end HABook
