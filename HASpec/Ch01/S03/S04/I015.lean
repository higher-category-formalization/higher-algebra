module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

@[expose] public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.4.15 (September 2017, p. 116).
Fix a localization `q` of the ordinary nerve of the full subcategory of cofibrant
objects at its inherited weak equivalences. A functor `f` exhibits `C` as the
underlying ∞-category of `A` precisely when it induces an equivalence from this
localization to `C`. The homotopy identifies the restriction of that equivalence
along `q` with the given functor `f`. -/
def UnderlyingInfinityCategoryFromCofibrantLocalization : Prop :=
  ∀ (A : Type u) [Category.{v} A] [ModelCategory A],
    let W : ∀ ⦃x y⦄, (nerve (CofibrantObject A)).Edge x y → Prop :=
      fun _ _ e => WeakEquivalence (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)
    ∀ (D : SSet.{max u v}) [D.Quasicategory] (q : nerve (CofibrantObject A) ⟶ D),
      IsLocalizationAt W q →
      ∀ (C : SSet.{max u v}) [C.Quasicategory] (f : nerve (CofibrantObject A) ⟶ C),
        IsLocalizationAt W f ↔
          ∃ g : D ⟶ C, SSet.categoricalEquivalences g ∧ AreHomotopic (q ≫ g) f

end HASpec
