module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.Idempotents
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 6.1.1.13 (p. 1017). Let `S` be a finite set, `T` a subset of `S` and
`X` an `S`-cube in an ∞-category `C`.
(1) If `X` is strongly coCartesian, then every `T`-face of `X` is strongly coCartesian.
(2) If every `T`-face of `X` is Cartesian, then `X` is Cartesian.

The `T`-faces are those of Definition 6.1.1.12. A decomposition of `S` into disjoint subsets `A`,
`T` and `B` is the same as a subset `A` disjoint from `T`, since `B` is the rest of `S`. The face
`Face A X` is the `T`-cube which sends a subset `T₀` of `T` to `X(A ∪ T₀)`.

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there. -/
@[expose] public def HASpec.facesOfCubes : Prop :=
  let Cartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex (∅ : Set S)) ∧
      simplicialJoinInr _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧ IsLimitDiagram (c ≫ X)
  let StronglyCocartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∀ T : Set S, ∃ c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1})
        (Δ[0] : SSet.{u}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T) ∧ IsColimitDiagram (c ≫ X)
  ∀ (S : Type u) [Finite S] (T : Set S) (C : SSet.{u}) [C.Quasicategory] (X : nerve (Set S) ⟶ C),
    let Face (A : Set S) : nerve (Set T) ⟶ C :=
      nerveMap (Monotone.functor (f := fun T₀ : Set T ↦ A ∪ Subtype.val '' T₀)
        fun _ _ h ↦ Set.union_subset_union_right A (Set.image_mono h)) ≫ X
    (StronglyCocartesian X → ∀ A, Disjoint A T → StronglyCocartesian (Face A)) ∧
    ((∀ A, Disjoint A T → Cartesian (Face A)) → Cartesian X)
