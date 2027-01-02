module

public import HASpec.Ch04.S02.S04.I003
-- for the inner fibration from modules to algebras
import all HABook.Ch04.S02.S04.I006
import HigherAlgebra.Adjunction.UniversalArrowRestriction

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HASpec.FreeLeftModules
open HigherToposTheory (IsUniversalArrowTo opEdge)
open LeanFormalizations.Quasicategories (isIso_toKanHomotopyCategory_map_iff_of_kan
  rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

/-- HA 4.2.4.3. Free left modules on the same object are equivalent, and the equivalence is unique
up to homotopy. -/
public theorem HABook.freeLeftModuleUnique : HASpec.freeLeftModuleUnique.{u} := by
  intro O _ q hq A M₀ M M' lam lam' h h'
  have : (fiberM q).Quasicategory := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have : (fiberM q).op.Quasicategory := HigherToposTheory.quasicategory_op
  have := innerFibration_restrictToAlgFun hq.1
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (LModOfAlg q A).Quasicategory := quasicategory_of_innerFibration
    (pullback.snd (restrictToAlgFun q) (SSet.const ((AlgC q).ι.app (op ⦋0⦌) A)))
  have key (M : (LModOfAlg q A) _⦋0⦌)
      (lam : (fiberM q).Edge M₀ ((forgetToFiberMA q A).app (op ⦋0⦌) M))
      (h : IsFreeLeftModuleOfAlg q A M M₀ lam) :
      IsUniversalArrowTo (opFunctor.map (forgetToFiberMA q A)) (w := opObjEquiv.symm M)
        (opEdge lam) := by
    have : (LModOfAlg q A).op.Quasicategory := HigherToposTheory.quasicategory_op
    refine (Adjunction.isUniversalArrow_iff_op M₀ M lam).1 fun N ↦ ?_
    have := rightMappingSpace_kanComplex (opObjEquiv.symm N) (opObjEquiv.symm M)
    have := rightMappingSpace_kanComplex
      (opObjEquiv.symm ((forgetToFiberMA q A).app (op ⦋0⦌) N)) (opObjEquiv.symm M₀)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (freeLeftModuleMappingSpace O q hq A M M₀ lam h N)
  exact Adjunction.exists_unique_equivalence_of_universalArrows (forgetToFiberMA q A) lam lam'
    (key M lam h) (key M' lam' h')
