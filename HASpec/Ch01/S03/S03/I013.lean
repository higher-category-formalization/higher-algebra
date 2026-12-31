module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.3.13 (p. 105). Let `A` be a small abelian category with enough
projective objects, let `Aproj` be its full subcategory of projective objects, and let `A^` be the
full subcategory of functors `Aprojᵒᵖ ⥤ Type u` that preserve finite products. Then:
(1) `A^` can be identified with the category `Ind A` of Ind-objects of `A`.
(2) `A^` is an abelian category.
(3) `A^` has enough projective objects.

Smallness of `A` is `SmallCategory A`, meaning `Category.{u} A` for `A : Type u`, so both `Ind A`
and `A^` are locally `u`-small categories whose objects lie in `Type (u + 1)`. As in §HTT 5.5.9
and the proof of Proposition 1.3.3.13 (which cites Lemma 1.3.3.9 with `B = (Type u)ᵒᵖ`),
product-preserving means preserving finite products (`PreservesFiniteProducts`, including the empty
product).

Clause (1) names the canonical comparison functor `θ : Ind A ⥤ A^` given by restricting an
Ind-object `F : Aᵒᵖ ⥤ Type u` along the inclusion `Aprojᵒᵖ ⥤ Aᵒᵖ`. The first part asserts that the
restriction of every Ind-object preserves finite products, and the second asserts that the lifted
functor `θ` is an equivalence of categories. Clauses (2) and (3) state `Nonempty (Abelian A^)` and
`EnoughProjectives A^`. -/
def projectiveIndCompletion : Prop :=
  ∀ (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A],
    let ProdPreserving : ObjectProperty ((isProjective A).FullSubcategoryᵒᵖ ⥤ Type u) :=
      fun F => PreservesFiniteProducts F
    let Ahat := ProdPreserving.FullSubcategory
    let res : Ind A ⥤ ((isProjective A).FullSubcategoryᵒᵖ ⥤ Type u) :=
      Ind.inclusion A ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (isProjective A).ι.op
    (∃ h : ∀ X : Ind A, ProdPreserving (res.obj X),
      let θ : Ind A ⥤ Ahat := ProdPreserving.lift res h
      θ.IsEquivalence) ∧
    Nonempty (Abelian Ahat) ∧
    EnoughProjectives Ahat

end HASpec
