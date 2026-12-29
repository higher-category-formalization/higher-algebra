module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter7.PointedObjects
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Pushouts and finite colimits of pointed objects

The target projection is a left fibration. The span shape is weakly
contractible, so pushouts lift along this projection. For the empty shape
we instead use the zero object of the pointed category.
-/

public section

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.PointedObjects

private theorem span_contractible : IsWeaklyContractible (Λ[2, 0] : SSet.{u}) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (SSet.anodyneExtensions.horn_ι (0 : Fin 3)))).mpr (isWeaklyContractible_stdSimplex ⦋2⦌)

variable {C : SSet.{u}} [C.Quasicategory]

/-- A square of pointed objects is a pushout exactly when the underlying
square is a pushout. This does not require the existence of all pushouts. -/
theorem isPushoutSquare_iff_pointedObjectsTarget (ht : ∃ t, IsFinal C t)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjects C : SSet.{u})) :
    IsPushoutSquare σ ↔ IsPushoutSquare (σ ≫ pointedObjectsTarget C) := by
  unfold IsPushoutSquare
  rw [← Category.assoc]
  exact isColimitDiagram_iff_comp_of_isLeftFibration _
    (isLeftFibration_pointedObjectsTarget ht) span_contractible _

/-- A final object and pushouts in the base suffice for all finite colimits
in the category of pointed objects. -/
theorem admitsFiniteColimits_pointedObjects (ht : ∃ t, IsFinal C t)
    (hp : AdmitsPushouts C) : AdmitsFiniteColimits (pointedObjects C : SSet.{u}) := by
  obtain ⟨z, hz⟩ := exists_isZeroObject_pointedObjects ht
  refine (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).mpr
    ⟨⟨z, hz.1⟩, fun p => ?_⟩
  obtain ⟨q, h, hq⟩ := hp (p ≫ pointedObjectsTarget C)
  obtain ⟨r, hr, -, hc⟩ := exists_colimitDiagram_lift_of_isLeftFibration _
    (isLeftFibration_pointedObjectsTarget ht) span_contractible p q h hq
  exact ⟨r, hr, hc⟩

end HigherAlgebra.PointedObjects
