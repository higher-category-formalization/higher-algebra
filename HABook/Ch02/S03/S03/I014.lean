module

public import HASpec.Ch02.S03.S03.I014
import HABook.Ch02.S03.S03.I011
import HABook.Ch02.S03.S03.I015
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.TupleFibers
import HigherAlgebra.Operad.TupleReplacement
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory Limits Opposite SSet HigherAlgebra HigherToposTheory
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HABook

attribute [local instance] joyalModelCategory

private theorem tupleCriterionOfFibration {C O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)
    (ho : isInfinityOperad O p) (hu : unaryKan p)
    (hf : SimplicialMap.IsCategoricalFibration f) (hl : hasInertLifts p f) :
    weakApproximationConditions p f ↔ ∀ c : C _⦋0⦌, simplicialGeometricWeakEquivalences
      (comparison p f c (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))) := by
  refine (weakApproximationCriterion O p ho C f hf hl).trans ?_
  apply forall_congr'
  intro c
  have : InnerFibration f := hf.innerFibration
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration f
  have ht := tupleComparisonKan.1 O p ho hu C f hl c
  refine Iff.trans ?_ (Operad.Tuples.comparison_iff_contractible p f c
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).1 hf) ht).symm
  apply forall_congr'
  intro a
  apply imp_congr_left
  -- Both descriptions use the same arrow in the arity slice.
  unfold Operad.Tuples.isActiveVertex
  simp only [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem factorForTupleTest {C O : SSet.{u}} (f : C ⟶ O) :
    ∃ (D : SSet.{u}) (i : C ⟶ D) (g : D ⟶ O),
      i ≫ g = f ∧ categoricalEquivalences i ∧ categoricalFibrations g := by
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
  refine ⟨_, d.i, d.p, d.fac, ?_, ?_⟩
  · rw [← joyalModelCategory_classes.2.1]
    exact d.hi.2
  · rw [← joyalModelCategory_classes.2.2]
    exact d.hp

/-- Higher Algebra, Proposition 2.3.3.14 (September 2017, p. 263).
Compare an arbitrary functor with a categorical-fibration replacement.
The tuple test and the compatible inert lifts both pass across the equivalence. -/
public theorem weakApproximationIffTupleEquivalences :
    HASpec.weakApproximationIffTupleEquivalences.{u} := by
  intro O hO p ho hu C hC f hl
  have hop : Operad.IsInfinityOperad p := ho
  have hp := hop.categoricalFibrations
  have hchange (D : SSet.{u}) (i : C ⟶ D) (g : D ⟶ O)
      (w : i ≫ g = f) (hi : categoricalEquivalences i) (hg : categoricalFibrations g) :
      weakApproximationConditions p g ↔ Operad.Tuples.IsTupleEquivalence p f := by
    subst f
    have h := Operad.Tuples.iff_of_equivalence p i g hp hi
      (Operad.Tuples.categoricalFibrations_of_lifts p _ hl) (categoricalFibrations.comp_mem _ _ hg hp)
    exact (tupleCriterionOfFibration p g ho hu
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hg)
      (h.1.mp hl)).trans h.2.symm
  constructor
  · rintro ⟨D, _, i, g, w, hi, hg, h⟩
    exact (hchange D i g w ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hi)
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hg)).mp h
  · intro h
    obtain ⟨D, i, g, w, hi, hg⟩ := factorForTupleTest f
    have : InnerFibration g := ((quasicategoryIsofibrations_iff _).1
      (categoricalFibrations_le_quasicategoryIsofibrations _ hg)).1
    exact ⟨D, SSet.quasicategory_of_innerFibration g, i, g, w,
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hi,
      (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hg,
      (hchange D i g w hi hg).mpr h⟩

end HABook
