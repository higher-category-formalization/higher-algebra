module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.SlicePresentability
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

@[expose] public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.4.22 (September 2017, p. 118).
The underlying ∞-category is the localization of the ordinary nerve of the full
subcategory of cofibrant objects at the edges marked by the inherited weak
equivalences. Presentability uses the same smallness universe as combinatoriality. -/
def combinatorialModelUnderlyingPresentable : Prop :=
  ∀ (A : Type u) [Category.{v} A] [ModelCategory A]
    (_ : IsCombinatorialModelCategory.{w} A)
    (D : SSet.{max u v}) [D.Quasicategory] (L : nerve (CofibrantObject A) ⟶ D),
    IsLocalizationAt (fun _ _ e =>
      WeakEquivalence (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L →
    IsPresentableQuasicategory.{w, max u v} D

end HASpec
