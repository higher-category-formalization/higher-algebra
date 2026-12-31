module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter2.CartesianMappingFibers
-- Identify the target of each chosen leg under the comma projection.
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits

/-!
# Projecting from the comma category of an initial object

In [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296),
the targets of one initial arrow in each component suffice. Initiality
of the source vertex makes the projection to the full subcategory a
trivial Kan fibration.
-/

open CategoryTheory SSet
open HigherToposTheory (IsCofinal fullSubcategory
  isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection
  isLeftCofinal_iff_isCofinal_opFunctor simplicialUndercategoryProjection
  trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms)
open LeanFormalizations.Quasicategories (isLeftCofinal_of_leftAnodyne
  isLeftCofinal_of_rlp_monomorphisms)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B : SSet.{u}} {b : B _⦋0⦌}

/-- The target projection from the comma object of an initial vertex is left cofinal. -/
public theorem isCofinal_op_rightCommaTarget_of_isInitial
    (T : ObjectProperty B.HomotopyCategory)
    (hb : LeanFormalizations.Quasicategories.IsInitial B b) :
    IsCofinal (opFunctor.map (rightCommaTarget T b)) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).1
  apply isLeftCofinal_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  have hp : trivialKanFibrations (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm b)) := by
    rw [SSet.yonedaEquiv_symm_zero]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection b).1 hb
  exact trivialKanFibrations.pullback_snd _ (fullSubcategory B T).ι hp

/-- The targets of a left anodyne family at an initial vertex are left cofinal. -/
public theorem IsLeftAnodyneFamily.exists_isCofinal_op_of_isInitial
    {T : ObjectProperty B.HomotopyCategory} {I : Type u} {e : I → ((Δ[1] : SSet.{u}) ⟶ B)}
    (he : IsLeftAnodyneFamily T b e) (hb : LeanFormalizations.Quasicategories.IsInitial B b) :
    ∃ j : nerve (Discrete I) ⟶ (fullSubcategory B T : SSet.{u}),
      IsCofinal (opFunctor.map j) ∧
        ∀ i, discreteVertex i ≫ j ≫ (fullSubcategory B T).ι = stdSimplex.δ 0 ≫ e i := by
  obtain ⟨j, hj, hl⟩ := he
  refine ⟨j ≫ rightCommaTarget T b, ?_, fun i ↦ ?_⟩
  · rw [Functor.map_comp]
    exact ((isLeftCofinal_iff_isCofinal_opFunctor j).1 (isLeftCofinal_of_leftAnodyne hj)).comp
      (isCofinal_op_rightCommaTarget_of_isInitial T hb)
  · rw [Category.assoc, ← hl, δ_zero_leg_comp_map_rightCommaCone]

end HigherAlgebra.Quasicategory
