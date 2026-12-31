module

public import HigherToposTheory.Chapter2.CartesianFibrations

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCartesianFibration IsCocartesianFibration)

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.7.4.1 (p. 694). A map of simplicial sets `q : X ⟶ S` is a
biCartesian fibration if it is both a Cartesian fibration and a coCartesian fibration.

This statement records the definition and its immediate structural closure properties:
self-duality under `opFunctor`, isomorphisms being biCartesian, and closure under composition
and pullback. -/
def biCartesianFibration : Prop :=
  let isBiCartesian {X S : SSet.{u}} (q : X ⟶ S) : Prop :=
    IsCartesianFibration q ∧ IsCocartesianFibration q
  (∀ (X S : SSet.{u}) (q : X ⟶ S), isBiCartesian q ↔ isBiCartesian (opFunctor.map q)) ∧
  (∀ (X S : SSet.{u}) (q : X ⟶ S) [IsIso q], isBiCartesian q) ∧
  (∀ (X Y S : SSet.{u}) (f : X ⟶ Y) (g : Y ⟶ S),
    isBiCartesian f → isBiCartesian g → isBiCartesian (f ≫ g)) ∧
  (∀ (X' X S' S : SSet.{u}) (f : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S),
    IsPullback f p' p g → isBiCartesian p → isBiCartesian p')

end HASpec
