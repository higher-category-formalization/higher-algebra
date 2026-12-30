module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsPointed IsZero)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.4.2.10 (p. 142). Suppose that `C` is pointed and admits
finite colimits, and `D` admits finite limits. Then the full subcategory `E` of
reduced excisive functors is a pointed quasicategory admitting finite limits.
The cones witnessing these limits take values in `E` itself.

The last clause records the witness in the proof. For any final object of `D`,
the constant functor at that object is final in the ambient functor category,
initial among reduced functors and a zero object among reduced excisive functors.
The two equalities identify the underlying functor in each full subcategory. -/
@[expose] public def HASpec.reducedExcisivePointedFiniteLimits : Prop :=
  let FiniteLimits (X : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X), ∃ q : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C → FiniteLimits D →
      let R : SSet.{u} := reducedFunctors C D
      let E : SSet.{u} := reducedExcisiveFunctors C D
      E.Quasicategory ∧ IsPointed E ∧ FiniteLimits E ∧
      ∀ t : D _⦋0⦌, IsFinal D t →
        let X := functionSpaceVertexEquiv C D (SSet.const t)
        IsFinal ((ihom C).obj D) X ∧
        (∃ r : R _⦋0⦌, r.val = X ∧ IsInitial R r) ∧
        ∃ z : E _⦋0⦌, z.val = X ∧ IsZero E z
