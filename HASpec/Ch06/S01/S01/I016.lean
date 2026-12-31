module

public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 6.1.1.16 (p. 1019). Let `C` be a stable ∞-category, `S` a finite set
and `X` an `S`-cube in `C`. Let `X'` be the `S`-cube in the opposite of `C` with `X'(T) = X(S - T)`.
Then:
(1) `X` is strongly coCartesian if and only if `X'` is;
(2) `X` is Cartesian if and only if `X'` is.

The formula for `X'` is a formula on objects. The cube `X'` itself is the opposite of `X`, composed
with the map `δ` from the nerve of the subsets of `S` to its opposite which sends `T` to its
complement. There is exactly one such map. The simplices of the opposite `C.op` are those of `C`,
with the reverse order of vertices.

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there.
`Stable` lists the three conditions of 1.1.1.9. -/
@[expose] public def HASpec.cubesInStableCategories : Prop :=
  let Cartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex (∅ : Set S)) ∧
      simplicialJoinInr _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧ IsLimitDiagram (c ≫ X)
  let StronglyCocartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∀ T : Set S, ∃ c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1})
        (Δ[0] : SSet.{u}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T) ∧ IsColimitDiagram (c ≫ X)
  let corner {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (corner σ) →
      (FiberSequence σ ↔ CofiberSequence σ)
  ∀ (S : Type u) [Finite S],
    let IsComplement (δ : nerve (Set S) ⟶ (nerve (Set S)).op) : Prop :=
      ∀ T : Set S, δ.app (op ⦋0⦌) (nerveVertex T) = opObjEquiv.symm (nerveVertex Tᶜ)
    (∃! δ, IsComplement δ) ∧
    ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ (X : nerve (Set S) ⟶ C) (δ), IsComplement δ →
      let X' : nerve (Set S) ⟶ C.op := δ ≫ opFunctor.map X
      (StronglyCocartesian X ↔ StronglyCocartesian X') ∧ (Cartesian X ↔ Cartesian X')
