module

public import HASpec.Ch02.S03.S03.I013
import HigherAlgebra.Quasicategory.KanBasePullback
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

open CategoryTheory Limits
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 2.3.3.13 (pp. 262–263). The strict fiber of a categorical
fibration over a vertex of a Kan complex computes its Kan–Quillen homotopy fiber. -/
public theorem HABook.categoricalFibrationVertexPullback :
    HASpec.categoricalFibrationVertexPullback.{u} := by
  intro X Y _ θ hθ x
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact HigherAlgebra.Quasicategory.isHomotopyPullback_of_categoricalFibration_of_kan
    (IsPullback.of_hasPullback θ (SSet.const x : Δ[0] ⟶ X)) hθ
