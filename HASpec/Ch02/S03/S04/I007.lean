module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.FactorizationHelpers

open CategoryTheory
open HigherToposTheory (IsColimitDiagram IsEquivalenceEdge simplicialGeometricWeakEquivalences
  simplicialRightCone simplicialRightConeDiagram simplicialRightConeFunctor)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 2.3.4.7 (September 2017, p. 277).
Restricting a colimit diagram along a weak homotopy equivalence of simplicial sets
preserves the colimit if every edge of the base diagram maps to an equivalence. -/
@[expose] public def HASpec.WeakEquivalenceOfShapesColimit : Prop :=
  ∀ (X Y : SSet.{u}) (f : X ⟶ Y), simplicialGeometricWeakEquivalences f →
    ∀ (C : SSet.{u}) [C.Quasicategory] (p : simplicialRightCone Y ⟶ C),
      IsColimitDiagram p →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ Y, IsEquivalenceEdge (e ≫ simplicialRightConeDiagram.app Y ≫ p)) →
      IsColimitDiagram (simplicialRightConeFunctor.map f ≫ p)
