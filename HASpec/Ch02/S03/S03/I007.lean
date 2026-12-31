module

public import HASpec.Ch02.S03.S03.I014
public import HigherToposTheory.Chapter2.CartesianEdges

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (IsCartesianEdge IsLocallyCocartesianEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

open Ch04S05S01

namespace Ch02S03S03

variable {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)

/-- HA 2.3.3.6 (1) and (2), applied to a categorical fibration. The projection
lifts are locally coCartesian over the arity nerve. The lifts of active arrows
are Cartesian for f itself. -/
def approximationConditions : Prop :=
  (∀ (c : C _⦋0⦌) (N : FinitePointed.{u}), (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
    ∀ i : ULift.{u} (Fin N.arity), ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ f ≫ p = nerveEdge (finStarRho N i) ∧
      IsLocallyCocartesianEdge (f ≫ p) e ∧ isInertEdge p (e ≫ f)) ∧
  ∀ (c : C _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O),
    stdSimplex.δ 0 ≫ α = SSet.const (f.app (op ⦋0⦌) c) →
    (∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      α ≫ p = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}) →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 0 ≫ e = SSet.const c ∧ e ≫ f = α ∧ IsCartesianEdge f e

/-- Approximation for an arbitrary functor, as in HA Definition 2.3.3.6. -/
def isApproximation : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (g : D ⟶ O),
    i ≫ g = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration g ∧
      approximationConditions p g

end Ch02S03S03

open Ch02S03S03

/-- Higher Algebra, Remark 2.3.3.7 (September 2017, p. 260).
Any specified factorization of the prescribed kind tests both properties. -/
def approximationFactorizationIndependence : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O) (D : SSet.{u}) [D.Quasicategory]
      (i : C ⟶ D) (g : D ⟶ O), i ≫ g = f →
      IsCategoricalEquivalence i → IsCategoricalFibration g →
      (isApproximation p f ↔ approximationConditions p g) ∧
      (isWeakApproximation p f ↔ weakApproximationConditions p g)

end HASpec
