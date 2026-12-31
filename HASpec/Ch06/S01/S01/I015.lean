module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 6.1.1.15 (p. 1018). Let `S` be a finite set, let `C` have finite
colimits and let `X` be an `S`-cube in `C`. The following are equivalent:
(1) `X` is strongly coCartesian;
(2) for all subsets `T` and `T'` of `S`, the square with the vertices `X(T ∩ T')`, `X(T)`, `X(T')`
and `X(T ∪ T')` is a pushout square;
(3) for every subset `T` of `S` and every `s` in `S` outside `T`, the square with the vertices
`X(∅)`, `X(T)`, `X({s})` and `X(T ∪ {s})` is a pushout square.

`StronglyCocartesian` is the condition of Definition 6.1.1.2, written with the unique cocones
described there. `PushoutAt X U V V' W` says that the square with these vertices is a pushout. The
square in the partially ordered set of subsets is determined by its vertices. The first coordinate
is horizontal. -/
@[expose] public def HASpec.stronglyCocartesianCubes : Prop :=
  let StronglyCocartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∀ T : Set S, ∃ c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1})
        (Δ[0] : SSet.{u}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T) ∧ IsColimitDiagram (c ≫ X)
  let PushoutAt {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) (U V V' W : Set S) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (Set S),
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex U ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex V ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex V' ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex W ∧ IsPushoutSquare (σ ≫ X)
  ∀ (S : Type u) [Finite S] (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteColimits C →
    ∀ X : nerve (Set S) ⟶ C,
      [StronglyCocartesian X,
        ∀ T T' : Set S, PushoutAt X (T ∩ T') T T' (T ∪ T'),
        ∀ (T : Set S) (s : S), s ∉ T → PushoutAt X ∅ T {s} (T ∪ {s})].TFAE
