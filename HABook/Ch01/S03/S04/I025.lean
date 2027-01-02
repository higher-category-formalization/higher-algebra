module

public import HASpec.Ch01.S03.S04.I025
import HigherAlgebra.ModelCategory.StrictDiagramLocalization.Evaluation

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.4.25: the localization of the category of cofibrant diagrams
in a combinatorial model category is the `∞`-category of diagrams in the localization. -/
theorem strictModelDiagramLocalization : HASpec.strictModelDiagramLocalization.{w, v, u} := by
  intro A _ _ hA I _ _ hW hM
  refine ⟨fun x ↦ ?_, fun D _ L hL E _ Q hQ ↦ ?_⟩
  · have : IsCofibrant x.2.obj := x.2.property
    exact HigherAlgebra.ModelCategory.isCofibrant_obj_of_isCofibrant_diagram hA hW hM x.2.obj x.1
  · have hQ' : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
        (ComposableArrows.hom (C := CofibrantObject (I ⥤ A)) (n := 1) e.edge)) Q := by
      refine cast (congrArg (IsLocalizationAt · Q) (funext₃ fun _ _ e ↦ propext ?_)) hQ
      rw [weakEquivalence_iff_of_objectProperty, weakEquivalence_iff, hW]
    obtain ⟨F, hF, h⟩ := HigherAlgebra.ModelCategory.exists_categoricalEquivalence_diagrams
      hA hW hM hL hQ'
    refine ⟨F, hF, cast (congrArg (AreHomotopic (Q ≫ F)) ?_) h⟩
    exact congrArg ((HigherAlgebra.Limits.nerveAsSmallIso _).hom ≫ ·)
      (HigherAlgebra.ModelCategory.curriedNerve_eq_curry_nerveProdComparison _ _)

end HABook
