module

public import HASpec.Ch04.S02.S02.I012
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherAlgebra
open HASpec.Ch04S05S01 (finStarRho isInfinityOperad isOperadMap)
open HASpec.WeaklyEnriched (mapsOver mapsOverInclusion)
open HigherToposTheory (fullSubcategory IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsProductDiagram nerveEdge simplicialJoinStdIso simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 2.4.2.5 (September 2017, p. 293).
Postcomposition with the given Cartesian structure induces an equivalence from
algebra objects to monoid objects. The product test includes the empty family.
The equation with the inclusions specifies the comparison on all simplices. -/
@[expose] public def HASpec.cartesianAlgebrasEquivMonoids : Prop :=
  let leg {J : Type u} (j : J) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk j)))
  let products {Y D : SSet.{u}} (q : Y ⟶ FinitePointed.nerve.{u}) (M : Y ⟶ D) : Prop :=
    ∀ (n : ℕ) (x : Y _⦋0⦌), q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj n) →
      ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ Y),
        (∀ j, stdSimplex.δ 1 ≫ e j = SSet.const x ∧
          e j ≫ q = nerveEdge (finStarRho (FinitePointed.obj n) j) ∧ IsCocartesianEdge q (e j)) →
        ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n)))) ⟶ D,
          simplicialLeftConePoint.app _ ≫ d = SSet.const (M.app (op ⦋0⦌) x) ∧
          (∀ j, leg j ≫ d = e j ≫ M) ∧ IsProductDiagram d
  ∀ (X D O : SSet.{u}) [X.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) (r : O ⟶ FinitePointed.nerve.{u}),
    IsCocartesianFibration p → isInfinityOperad X p → isInfinityOperad O r →
    products p π →
    (∀ (n : ℕ) (α : FinitePointed.obj n ⟶ FinitePointed.obj 1), α.toFun ⁻¹' {none} = {none} →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ≫ p = nerveEdge α → IsCocartesianEdge p f →
        IsEquivalenceEdge (f ≫ π)) →
    categoricalEquivalences
      (pullback.fst p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve) ≫ π) →
    let P := isOperadMap r p
    let B := fullSubcategory ((ihom O).obj D) fun v ↦
      products r ((functionSpaceVertexEquiv O D).symm (HomotopyCategory.objEquiv v))
    ∃ θ : (mapsOver r p P : SSet.{u}) ⟶ (B : SSet.{u}),
      θ ≫ B.ι = mapsOverInclusion r p P ≫ (ihom O).map π ∧ categoricalEquivalences θ
