module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.RelativeColimitProductCones
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Relative limits on a product of left cones

The dual of HTT Lemma 5.5.2.3 applies over any categorical fibration. The
opposite of the diagram on the product of left cones has the same slices
as in the absolute comparison, with relative colimits over the opposite map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Suppose every slice in the second variable is a relative limit cone, and the
slices in the first variable are relative limit cones over all vertices of the
second diagram. Then this also holds at the second cone point. -/
public theorem isRelativeLimitDiagram_productLeftCones
    {X Y C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (hq : SimplicialMap.IsCategoricalFibration q)
    (p : simplicialLeftCone X ⊗ simplicialLeftCone Y ⟶ C)
    (h₁ : ∀ x : (simplicialLeftCone X) _⦋0⦌, IsRelativeLimitDiagram (K := Y) q
      (lift (SSet.const x) (𝟙 (simplicialLeftCone Y)) ≫ p))
    (h₂ : ∀ y : Y _⦋0⦌, IsRelativeLimitDiagram (K := X) q
      (lift (𝟙 (simplicialLeftCone X)) (SSet.const (leftConeBaseVertex y)) ≫ p)) :
    IsRelativeLimitDiagram (K := X) q
      (lift (𝟙 (simplicialLeftCone X)) (SSet.const (simplicialLeftConeVertex Y)) ≫ p) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hop : SimplicialMap.IsCategoricalFibration (opFunctor.map q) := by
    rw [SimplicialMap.isCategoricalFibration_iff_categoricalFibrations,
      categoricalFibrations_op_iff, ← SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
    exact hq
  let P := oppositeProductDiagram p
  have first (x : (simplicialRightCone X.op) _⦋0⦌) :
      lift (SSet.const x) (𝟙 _) ≫ P = oppositeLimitConeDiagram (K := Y)
        (lift (SSet.const (opObjEquiv ((simplicialLeftConeOpIso X).inv.app _ x))) (𝟙 _) ≫ p) := by
    apply lift_oppositeProductDiagram
    · rw [opFunctor_map_const, SSet.const_comp, SSet.comp_const, Equiv.symm_apply_apply]
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have second (y : (simplicialRightCone Y.op) _⦋0⦌) :
      lift (𝟙 _) (SSet.const y) ≫ P = oppositeLimitConeDiagram (K := X)
        (lift (𝟙 _) (SSet.const (opObjEquiv ((simplicialLeftConeOpIso Y).inv.app _ y))) ≫ p) := by
    apply lift_oppositeProductDiagram
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · rw [opFunctor_map_const, SSet.const_comp, SSet.comp_const, Equiv.symm_apply_apply]
  have h := isRelativeColimitDiagram_productRightCones (X := X.op) (Y := Y.op)
    (opFunctor.map q) hop P (fun x ↦ by
      erw [toPoint_comp_eq_const (A := simplicialRightCone Y.op) x, first]
      exact (isRelativeLimitDiagram_iff_op q _).mp (h₁ _)) (fun y ↦ by
      erw [toPoint_comp_eq_const (A := simplicialRightCone X.op)
        (y ≫ simplicialRightConeDiagram.app Y.op), second, SSet.yonedaEquiv_comp,
        oppositeCone_baseVertex]
      exact (isRelativeLimitDiagram_iff_op q _).mp (h₂ _))
  erw [toPoint_comp_eq_const (A := simplicialRightCone X.op) (simplicialRightConePoint.app Y.op),
    second, oppositeCone_apex] at h
  exact (isRelativeLimitDiagram_iff_op q _).mpr h

end HigherAlgebra.Quasicategory
