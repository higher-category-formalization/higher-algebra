module

public import HASpec.Ch02.S03.S03.I007
public import HigherToposTheory.Chapter5.FactorizationSystems

open CategoryTheory HigherAlgebra SSet
open HigherToposTheory (IsCartesianEdge IsFactorizationSystem nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 2.3.3.8 (September 2017, p. 260).
For a categorical fibration which is an approximation, the f-inert edges
form the left class and the f-active edges form the right class. Only
the latter require Cartesianity for f. -/
@[expose] public def HASpec.approximationFactorizationSystem : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O),
      IsCategoricalFibration f → isApproximation p f →
      let fInert (e : (Δ[1] : SSet.{u}) ⟶ C) : Prop := isInertEdge p (e ≫ f)
      let fActive (e : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
        IsCartesianEdge f e ∧ ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
          e ≫ f ≫ p = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}
      IsFactorizationSystem {e | fInert e} {e | fActive e}
