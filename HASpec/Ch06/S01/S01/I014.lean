module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.Idempotents
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 6.1.1.14 (p. 1018). Let `C` have finite colimits and let `D` have
finite limits. If a functor `F` from `C` to `D` is `n`-excisive, then it is `m`-excisive for every
`m ≥ n`.

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there.
`Excisive n` is the condition of Definition 6.1.1.3. -/
@[expose] public def HASpec.excisiveOfLargerDegree : Prop :=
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
  let FiniteLimits (A : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ A), ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A,
      simplicialJoinInr _ _ ≫ q = p ∧ IsLimitDiagram q
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory], AdmitsFiniteColimits C → FiniteLimits D →
    ∀ (F : C ⟶ D) (n m : ℕ), n ≤ m → Excisive n F → Excisive m F
