module

public import HASpec.Ch04.S02.S04.I006
-- for the quasicategory of maps over `LM⊗`
import all HABook.Ch04.S02.S04.I002
import HigherAlgebra.Adjunction.FiberUniversalArrow
import HigherAlgebra.Quasicategory.SectionRestriction
import HigherToposTheory.Chapter2.FibrationClasses

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HASpec.FreeLeftModules
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace_kanComplex
  rightMappingSpaceMap_comp)
open scoped Simplicial

universe u

namespace HABook

/-- The functor from left modules to algebras is an inner fibration. -/
private theorem innerFibration_restrictToAlgFun {O : SSet.{u}} {q : O ⟶ LM.{u}}
    (hq : HigherToposTheory.IsCocartesianFibration q) : InnerFibration (restrictToAlgFun q) := by
  have : assocToLM.{u}.Faithful := ⟨fun h ↦ congrArg Subtype.val h⟩
  have : Mono assocIncl.{u} := HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective
    assocToLM.{u} fun _ _ h ↦ congrArg (fun X ↦ AssocObj.mk X.base) h
  delta restrictToAlgFun
  exact Quasicategory.innerFibration_restrictFullSections
    (HigherToposTheory.IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hq)
    assocIncl _ _

/-- HA 4.2.4.6. The maps from a free left module to a module over the same algebra are the maps
from the generating object. -/
public theorem freeLeftModuleMappingSpace : HASpec.freeLeftModuleMappingSpace.{u} := by
  intro O _ q hq A M M₀ lam
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : (fiberM q).Quasicategory := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have : (fiberM q).op.Quasicategory := HigherToposTheory.quasicategory_op
  have := quasicategory_funOver (q := q) assocIncl.{u}
  have := innerFibration_restrictToAlgFun hq.1
  intro hlam N
  have := rightMappingSpace_kanComplex (X := (fiberM q).op)
    (opObjEquiv.symm ((forgetToFiberM q).app (op ⦋0⦌)
      ((lModOfAlgToLMod q A).app (op ⦋0⦌) N))) (opObjEquiv.symm M₀)
  have h := Adjunction.hasSimplicialHomotopyInverse_fiberComparison
    (IsPullback.of_hasPullback (restrictToAlgFun q) (SSet.const ((AlgC q).ι.app (op ⦋0⦌) A)))
    N M _ ((freeLeftModuleUniversal O q hq A M₀).2 M lam hlam A N)
  refine (congrArg HasSimplicialHomotopyInverse ?_).mp h
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (rightMappingSpaceMap_comp _ _ _ _).symm)

end HABook
