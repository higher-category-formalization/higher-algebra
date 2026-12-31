module

public import HASpec.Ch04.S02.S03.I001
import HigherAlgebra.Module.RelativeLimits

/-!
# Limits of left modules relative to their algebras
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 4.2.3.1. Limits of left modules relative to the algebras exist and
are detected on underlying modules. -/
theorem leftModuleRelativeLimits : HASpec.leftModuleRelativeLimits.{u} := by
  unfold HASpec.leftModuleRelativeLimits
  intro IsLinOrd LinOrd AssocObj toFP fiber idLinOrd compLinOrd assocCat assocProj LMObj lmCat
    lmToAssoc assocToLM AssocNerve LMNerve lmMap assocInc objM inert ρ isInfinityOperad inertEdge
    isOperadMap isOperadCocartesianFibration Fun map AlgOver iOver AdmitsLimitsOfShape
  -- The categories in the statement are the library's categories of operators.
  change ∀ (X K : SSet.{u}) [X.Quasicategory] (q : X ⟶ nerve LeftModuleOperators.{u}), _
  intro X K _ q
    (hq : IsCocartesianFibration q ∧
      IsInfinityOperad (q ≫ nerveMap LeftModuleOperators.projection)) mVert M LMod AlgC hK
  refine ⟨forgetModule q, underlyingModule q, forgetModule_comp_inclusion q,
    underlyingModule_fst q, fun d b hb ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨g, h₁, h₂, h₃, -⟩ :=
      exists_isRelativeLimitDiagram_forgetModule hq.1 hq.2 d b hb (hK _)
    exact ⟨g, h₁, h₂, h₃⟩
  · exact isRelativeLimitDiagram_forgetModule_iff hq.1 hq.2 g (hK _)

end HABook
