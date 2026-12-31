module

public import HASpec.Ch04.S02.S03.I003
import HigherAlgebra.Module.ForgetfulFibration

/-!
# Limits of left modules over a fixed algebra
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Corollary 4.2.3.3. Limits of modules over a fixed algebra are computed on
underlying modules, and restriction of scalars preserves them. -/
theorem leftModuleLimits : HASpec.leftModuleLimits.{u} := by
  unfold HASpec.leftModuleLimits
  intro IsLinOrd LinOrd AssocObj toFP fiber idLinOrd compLinOrd assocCat assocProj LMObj lmCat
    lmToAssoc assocToLM AssocNerve LMNerve lmMap assocInc objM inert ρ isInfinityOperad inertEdge
    isOperadMap isOperadCocartesianFibration Fun map AlgOver iOver AdmitsLimitsOfShape
    PreservesLimitsOfShape
  -- The categories in the statement are the library's categories of operators.
  change ∀ (X K : SSet.{u}) [X.Quasicategory] (q : X ⟶ nerve LeftModuleOperators.{u}), _
  intro X K _ q
    (hq : IsCocartesianFibration q ∧
      IsInfinityOperad (q ≫ nerveMap LeftModuleOperators.projection)) mVert M LMod AlgC hK
  refine ⟨forgetModule q, underlyingModule q, forgetModule_comp_inclusion q,
    underlyingModule_fst q, fun A ↦ ⟨fun d ↦ ?_, fun p ↦ ?_, ?_⟩⟩
  · obtain ⟨p, h₁, h₂, -⟩ := exists_isLimitDiagram_leftModulesOver hq.1 hq.2 d (hK _)
    exact ⟨p, h₁, h₂⟩
  · exact isLimitDiagram_leftModulesOver_iff hq.1 hq.2 p (hK _)
  · rintro B φ F ⟨H, h₀, h₁, -, hH⟩ p hp
    exact isLimitDiagram_comp_of_isCartesianEdge hq.1 hq.2 F H h₀ h₁ hH p (hK _) hp

end HABook
