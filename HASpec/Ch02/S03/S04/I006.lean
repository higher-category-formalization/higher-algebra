module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter4.Cofinality

open CategoryTheory HigherToposTheory

universe u

/-- Higher Algebra, Lemma 2.3.4.6 (September 2017, p. 277). A weak homotopy equivalence
of simplicial sets with Kan codomain is left cofinal.

By the convention on p. 13, left cofinality is HTT cofinality, tested against right fibrations. -/
@[expose] public def HASpec.LeftCofinalIntoKanOfWeakEquivalence : Prop :=
  ∀ (X Y : SSet.{u}) (f : X ⟶ Y),
    simplicialGeometricWeakEquivalences f → Y.KanComplex → IsCofinal f
