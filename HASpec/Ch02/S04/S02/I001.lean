module

public import HASpec.Ch04.S05.S01.I001
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.FiniteProductDiagrams

open CategoryTheory MonoidalClosed Opposite SSet HigherAlgebra
open HASpec.Ch04S05S01 (finStarRho isInfinityOperad isInertEdge)
open HigherToposTheory (fullSubcategory IsCocartesianEdge IsLimitDiagram IsProductDiagram
  nerveEdge simplicialJoinStdIso simplicialLeftCone simplicialLeftConeFunctor
  simplicialLeftConePoint)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 2.4.2.1 (September 2017, p. 293).
The canonical projection edges must exhibit the image of each object as the
product of the images of its components. Compare this with sending the associated
discrete cones to limits, both on functors and on the full subcategories they span.
The test includes the empty product and assumes no ambient finite products. -/
@[expose] public def HASpec.operadMonoidCriterion : Prop :=
  let leg {J : Type u} (j : J) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk j)))
  ∀ (X C : SSet.{u}) [X.Quasicategory] [C.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad X p →
    let byLegs (M : X ⟶ C) : Prop :=
      ∀ (n : ℕ) (x : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj n) →
        ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
          (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const x ∧
            e j ≫ p = nerveEdge (finStarRho (FinitePointed.obj n) j) ∧ IsCocartesianEdge p (e j)) →
          ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n)))) ⟶ C,
            simplicialLeftConePoint.app _ ≫ d = SSet.const (M.app (op ⦋0⦌) x) ∧
            (∀ j, leg j ≫ d = e j ≫ M) ∧ IsProductDiagram d
    let byCones (M : X ⟶ C) : Prop :=
      ∀ (N : FinitePointed.{u}) (s : X _⦋0⦌), p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
        ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X,
          simplicialLeftConePoint.app _ ≫ c = SSet.const s →
          (∀ j, isInertEdge p (leg j ≫ c)) →
          (∀ j, leg j ≫ c ≫ p = nerveEdge (finStarRho N j)) →
            IsLimitDiagram (c ≫ M)
    let span (P : (X ⟶ C) → Prop) := fullSubcategory ((ihom X).obj C) fun v ↦
      P ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv v))
    (∀ M : X ⟶ C, byLegs M ↔ byCones M) ∧ span byLegs = span byCones
