module

public import HASpec.Ch02.S03.S03.I014
public import HigherToposTheory.Chapter4.FiniteProductDiagrams

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherAlgebra
open HASpec.Ch02S03S03 (isWeakApproximation)
open HASpec.Ch04S05S01 (finStarRho isInfinityOperad isInertEdge)
open HigherToposTheory (AdmitsFiniteProducts fullSubcategory IsLimitDiagram
  IsLocallyCocartesianEdge nerveEdge simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 2.4.2.11 (September 2017, p. 295).
Restriction along a weak approximation inducing an equivalence on unary fibers
is an equivalence on monoids when the target admits finite products. For every
factorization in Definition 2.4.2.8, test the projection legs in the replacement
and the product cones, including the empty product, in the target. -/
@[expose] public def HASpec.monoidsOfWeakApproximation : Prop :=
  let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  let leg {J : Type u} (j : J) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk j)))
  ∀ (O E : SSet.{u}) [O.Quasicategory] [E.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O),
    isInfinityOperad O p → isWeakApproximation p f →
    let f₁ : pullback (f ≫ p) one ⟶ pullback p one :=
      pullback.lift (pullback.fst (f ≫ p) one ≫ f) (pullback.snd (f ≫ p) one)
        (by rw [Category.assoc, pullback.condition])
    IsCategoricalEquivalence f₁ →
    ∀ (E' : SSet.{u}) [E'.Quasicategory] (i : E ⟶ E') (g : E' ⟶ O),
      i ≫ g = f → IsCategoricalEquivalence i → IsCategoricalFibration g →
      ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteProducts C →
      let products {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u})
          (eligible : ((Δ[1] : SSet.{u}) ⟶ X) → Prop) (M : X ⟶ C) : Prop :=
        ∀ (N : FinitePointed.{u}) (s : X _⦋0⦌), r.app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
          ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X,
            simplicialLeftConePoint.app _ ≫ c = SSet.const s →
            (∀ j, eligible (leg j ≫ c)) →
            (∀ j, leg j ≫ c ≫ r = nerveEdge (finStarRho N j)) →
              IsLimitDiagram (c ≫ M)
      let span {X : SSet.{u}} (P : (X ⟶ C) → Prop) := fullSubcategory ((ihom X).obj C) fun v ↦
        P ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv v))
      let A := span (products p (isInertEdge p))
      let B := span (products (f ≫ p) fun e ↦ IsLocallyCocartesianEdge (g ≫ p) (e ≫ i))
      ∃ θ : (A : SSet.{u}) ⟶ (B : SSet.{u}),
        θ ≫ B.ι = A.ι ≫ (pre f).app C ∧ IsCategoricalEquivalence θ
