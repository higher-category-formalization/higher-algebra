module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory MonoidalClosed

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.4.25 (September 2017, p. 119).
For either diagram model structure, evaluation on cofibrant diagrams takes values
in cofibrant objects. Include these in the ambient category before localizing.
The equivalence must restrict along the diagram localization to this specific
curried evaluation, up to homotopy. The lifts put both nerves in a common universe. -/
def strictModelDiagramLocalization : Prop :=
  ∀ (A : Type u) [Category.{v} A] [ModelCategory A]
    (_ : IsCombinatorialModelCategory.{w} A) (I : Type w) [SmallCategory I]
    [ModelCategory (I ⥤ A)],
    weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A →
    (fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A) →
    let B := CofibrantObject (I ⥤ A)
    let ev : I × B ⥤ A := Functor.uncurry.obj (CofibrantObject.ι (C := I ⥤ A)).flip
    ∃ h : ∀ x, IsCofibrant (ev.obj x),
    ∀ (D : SSet.{max u v}) [D.Quasicategory] (L : nerve A ⟶ D),
      IsLocalizationAt (fun _ _ e =>
        WeakEquivalence (ComposableArrows.hom (C := A) (n := 1) e.edge)) L →
    ∀ (E : SSet.{max w u v}) [E.Quasicategory] (Q : nerve B ⟶ E),
      IsLocalizationAt (fun _ _ e =>
        diagramWeakEquivalences I A (ComposableArrows.hom (C := B) (n := 1) e.edge).hom) Q →
    let eval := (cofibrantObjects A).lift ev h
    let J := AsSmall.{max u v} I
    let K := AsSmall.{0} B
    let raised : J × K ⥤ AsSmall.{w} (CofibrantObject A) :=
      AsSmall.down.prod AsSmall.down ⋙ eval ⋙ AsSmall.up
    let U := SSet.uliftFunctor.{w, max u v}
    let comparison := curry (nerveProdComparison J K ≫ nerveMap raised ≫
      (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
      U.map (nerveMap CofibrantObject.ι ≫ L))
    let up : nerve B ⟶ SSet.uliftFunctor.{0, max w u v}.obj (nerve B) :=
      { app := fun _ => ↾ULift.up
        naturality := fun _ _ _ => rfl }
    ∃ F : E ⟶ (ihom (nerve J)).obj (U.obj D),
      SSet.categoricalEquivalences F ∧
      AreHomotopic (Q ≫ F) (up ≫ (nerveAsSmallIso.{_, _, 0} B).hom ≫ comparison)

end HASpec
