module

public import HigherAlgebra.Nerve.IntegersReflection
public import HigherAlgebra.Quasicategories.OppositeDiagrams
public import HigherAlgebra.Stable.Towers

/-!
# The opposite of a diagram indexed by the integers

The opposite of a diagram `F : ℤ ⟶ C`, composed with the reflection `n ↦ -n` of the integers, is a
diagram in the opposite of `C`. This gives an isomorphism `reflectedDiagramIso` from the opposite of
`Fun(ℤ, C)` to `Fun(ℤ, C.op)`. The new diagram has at `n` the value of `F` at `-n`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (opFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- The isomorphism from the opposite of `Fun(ℤ, C)` to `Fun(ℤ, C.op)`. It sends a diagram to its
opposite, composed with the reflection of the integers. -/
noncomputable abbrev reflectedDiagramIso (C : SSet.{u}) :
    ((ihom intNerve).obj C).op ≅ (ihom intNerve).obj C.op :=
  oppositeDiagramIso intReflection.symm C

/-- The value at `n` of the opposite of a diagram is the value of the diagram at `-n`. -/
theorem towerValue_reflectedDiagramIso (x : ((ihom intNerve).obj C) _⦋0⦌) (n : ℤ) :
    towerValue ((reflectedDiagramIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) n =
      SSet.opObjEquiv.symm (towerValue x (-n)) := by
  rw [towerValue, functionSpaceVertexEquiv_symm_oppositeDiagramIso]
  exact congrArg ((opFunctor.map ((SSet.functionSpaceVertexEquiv intNerve C).symm x)).app (op ⦋0⦌))
    (intReflection_inv_app n)

end HigherAlgebra.Stable
