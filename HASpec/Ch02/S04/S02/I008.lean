module

public import HASpec.Ch02.S03.S03.I014
public import HigherToposTheory.Chapter4.FiniteProductDiagrams

open CategoryTheory MonoidalClosed Opposite SSet HigherAlgebra
open HASpec.Ch02S03S03 (isWeakApproximation)
open HASpec.Ch04S05S01 (finStarRho isInfinityOperad)
open HigherToposTheory (fullSubcategory IsLimitDiagram IsLocallyCocartesianEdge
  IsProductDiagram nerveEdge simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 2.4.2.8 (September 2017, p. 294).
For each choice of replacement, compare the product condition on projection
edges with the limit condition on discrete cones in the original source.
Local coCartesianity is tested in the replacement. The two tests determine
the same full subcategory, also accounting for the empty product. -/
@[expose] public def HASpec.approximationMonoidCriterion : Prop :=
  let leg {J : Type u} (j : J) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk j)))
  ∀ (O E : SSet.{u}) [O.Quasicategory] [E.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O),
    isInfinityOperad O p → isWeakApproximation p f →
    ∀ (Y : SSet.{u}) [Y.Quasicategory] (i : E ⟶ Y) (g : Y ⟶ O),
      i ≫ g = f → IsCategoricalEquivalence i → IsCategoricalFibration g →
      ∀ (C : SSet.{u}) [C.Quasicategory],
      let byLegs (M : E ⟶ C) : Prop :=
        ∀ (N : FinitePointed.{u}) (s : E _⦋0⦌),
          (f ≫ p).app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
          ∀ e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ E),
            (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const s ∧
              e j ≫ f ≫ p = nerveEdge (finStarRho N j) ∧
              IsLocallyCocartesianEdge (g ≫ p) (e j ≫ i)) →
            ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C,
              simplicialLeftConePoint.app _ ≫ d = SSet.const (M.app (op ⦋0⦌) s) ∧
              (∀ j, leg j ≫ d = e j ≫ M) ∧ IsProductDiagram d
      let byCones (M : E ⟶ C) : Prop :=
        ∀ (N : FinitePointed.{u}) (s : E _⦋0⦌),
          (f ≫ p).app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
          ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ E,
            simplicialLeftConePoint.app _ ≫ c = SSet.const s →
            (∀ j, IsLocallyCocartesianEdge (g ≫ p) ((leg j ≫ c) ≫ i)) →
            (∀ j, leg j ≫ c ≫ f ≫ p = nerveEdge (finStarRho N j)) →
              IsLimitDiagram (c ≫ M)
      let span (P : (E ⟶ C) → Prop) := fullSubcategory ((ihom E).obj C) fun v ↦
        P ((functionSpaceVertexEquiv E C).symm (HomotopyCategory.objEquiv v))
      (∀ M : E ⟶ C, byLegs M ↔ byCones M) ∧ span byLegs = span byCones
