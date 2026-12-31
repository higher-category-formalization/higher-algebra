module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import HigherToposTheory.Chapter7.ClosedComplementLocality

/-!
# Contractible mapping spaces and adjunctions

For an adjunction `f ⊣ g` between quasicategories, the mapping space from `f x` to `y` is weakly
contractible if and only if the mapping space from `x` to `g y` is. The proof uses the comparison
map of the two spaces that is given by the unit.
-/

public section

open CategoryTheory Opposite
open HigherToposTheory hiding rightMappingSpace
open LeanFormalizations.Quasicategories (rightMappingSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

private theorem isWeaklyContractible_rightMappingSpace_op_iff {C : SSet.{u}} [C.Quasicategory]
    [C.op.Quasicategory] (x y : C _⦋0⦌) :
    IsWeaklyContractible (rightMappingSpace (X := C.op) (SSet.opObjEquiv.symm y)
      (SSet.opObjEquiv.symm x)) ↔ IsWeaklyContractible (rightMappingSpace x y) :=
  ((isWeaklyContractible_iff_of_iso
    (LeanFormalizations.Quasicategories.leftMappingSpaceOpIso x y)).symm.trans
      (isWeaklyContractible_op_iff _)).trans
    (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace x y)

/-- Let `f` be a left adjoint of `g`. The mapping space from `f x` to `y` is weakly contractible if
and only if the mapping space from `x` to `g y` is. -/
theorem isWeaklyContractible_rightMappingSpace_iff_of_isQuasicategoryLeftAdjoint {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    IsWeaklyContractible (rightMappingSpace (f.app (op ⦋0⦌) x) y) ↔
      IsWeaklyContractible (rightMappingSpace x (g.app (op ⦋0⦌) y)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  refine (isWeaklyContractible_rightMappingSpace_op_iff _ _).symm.trans
    (Iff.trans ?_ (isWeaklyContractible_rightMappingSpace_op_iff _ _))
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
      (pointwiseUnitComparison g (η.component x) y)).2 (η.isPointwiseUnit_component hη x y))

end HigherAlgebra.Quasicategory
