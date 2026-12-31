module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

open CategoryTheory Limits HigherToposTheory SSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 2.3.3.13 (September 2017, pp. 262–263).
For a categorical fibration over a Kan complex, the strict fiber square at
each vertex is a homotopy pullback in the Kan–Quillen model structure. -/
@[expose] public def HASpec.categoricalFibrationVertexPullback : Prop :=
  ∀ (X Y : SSet.{u}) [X.KanComplex] (θ : Y ⟶ X),
    IsCategoricalFibration θ → ∀ x : X _⦋0⦌,
      let i : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
      letI := kanQuillenModelCategory.{u}
      IsHomotopyPullback (IsPullback.of_hasPullback θ i).toCommSq
