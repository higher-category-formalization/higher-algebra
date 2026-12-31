module

public import HigherToposTheory.Chapter7.StalkwiseEquivalences

/-! # Higher Algebra, Lemma A.3.9 -/

open CategoryTheory HigherToposTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- A sheaf morphism is infinity-connective if and only if its inverse image
at each point is an equivalence of spaces. `Small` places the topological
site in the universe used by the sheaf model. -/
@[expose] public def HASpec.infinityConnectiveIffStalkwiseEquivalence : Prop :=
  ∀ (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (f : Edge F G),
    IsNConnective ⊤ f ↔ ∀ x : X, IsIso (homMk (f.map (pointOfSpace x).inverseImage))
