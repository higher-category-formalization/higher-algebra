module

public import HASpec.Ch04.S02.S03.I002
import HigherAlgebra.Module.ForgetfulFibration

/-!
# The Cartesian fibration from left modules to algebras
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Corollary 4.2.3.2. The map from left modules to algebras is a Cartesian
fibration, and its Cartesian edges are the maps that are equivalences on underlying modules. -/
theorem leftModuleForgetfulCartesian : HASpec.leftModuleForgetfulCartesian.{u} := by
  unfold HASpec.leftModuleForgetfulCartesian
  intro IsLinOrd LinOrd AssocObj toFP fiber idLinOrd compLinOrd assocCat assocProj LMObj lmCat
    lmToAssoc assocToLM AssocNerve LMNerve lmMap assocInc objM inert ρ isInfinityOperad inertEdge
    isOperadMap isOperadCocartesianFibration Fun map AlgOver iOver
  -- The categories in the statement are the library's categories of operators.
  change ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ nerve LeftModuleOperators.{u}), _
  intro X _ q
    (hq : IsCocartesianFibration q ∧
      IsInfinityOperad (q ≫ nerveMap LeftModuleOperators.projection))
  exact ⟨forgetModule q, underlyingModule q, forgetModule_comp_inclusion q,
    underlyingModule_fst q, isCartesianFibration_forgetModule hq.1 hq.2,
    isCartesianEdge_forgetModule_iff hq.1 hq.2⟩

end HABook
