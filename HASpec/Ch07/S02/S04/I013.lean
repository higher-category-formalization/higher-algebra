module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Defs

/-! # Higher Algebra, Definition 7.2.4.13 -/

universe u

/-- The definition of a left coherent associative ring agrees with the
condition that finite submodules of the left regular module are finitely
presented. The left ideals carry their induced left module structures. -/
@[expose] public def HASpec.leftCoherentRingDefinition : Prop :=
  ∀ (R : Type u) [Ring R],
    (∀ I : Ideal R, I.FG → Module.FinitePresentation R I) ↔
    (∀ P : Submodule R R, Module.Finite R P → Module.FinitePresentation R P)
