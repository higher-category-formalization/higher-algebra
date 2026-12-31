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

/-- Higher Algebra, Corollary 6.1.1.17 (p. 1019). Let `C` and `D` be stable ∞-categories and `n` a
natural number. A functor from `C` to `D` is `n`-excisive if and only if the opposite functor, from
the opposite of `C` to the opposite of `D`, is `n`-excisive.

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there.
`Excisive n` is the condition of Definition 6.1.1.3. `Stable` lists the three conditions of
1.1.1.9. -/
@[expose] public def HASpec.excisiveOpposite : Prop :=
  let Cartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex (∅ : Set S)) ∧
      simplicialJoinInr _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧ IsLimitDiagram (c ≫ X)
  let StronglyCocartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∀ T : Set S, ∃ c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1})
        (Δ[0] : SSet.{u}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T) ∧ IsColimitDiagram (c ≫ X)
  let Excisive {C D : SSet.{u}} (n : ℕ) (F : C ⟶ D) : Prop :=
    ∀ X : nerve (Set (ULift.{u} (Fin (n + 1)))) ⟶ C,
      StronglyCocartesian X → Cartesian (X ≫ F)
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
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory], Stable C → Stable D →
    ∀ (n : ℕ) (F : C ⟶ D), Excisive n F ↔ Excisive n (opFunctor.map F)
