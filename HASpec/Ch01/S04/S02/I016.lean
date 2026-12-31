module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsStableQuasicategory)
open HigherAlgebra.Excision

universe u

/-- Higher Algebra, Proposition 1.4.2.16 (p. 145). If `C` is pointed and admits
finite colimits and `D` admits finite limits, then the full subcategory of
reduced excisive functors from `C` to `D` is stable.

As in 1.4.2.10, finite limits include the empty diagram. Stability is the
shared pullback and pushout formulation identified with 1.1.1.9 in 1.1.3.4. -/
@[expose] public def HASpec.stableReducedExcisiveFunctors : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C →
    (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) →
    IsStableQuasicategory (reducedExcisiveFunctors C D : SSet.{u})
