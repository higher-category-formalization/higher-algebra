module

public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherAlgebra.Quasicategories.PrecompositionFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport

/-!
# Equivalent cones

If two cones in a quasicategory are joined by an equivalence, then one of them is a limit diagram
exactly when the other one is.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- Cones that are joined by an equivalence are limit diagrams at the same time. -/
theorem isLimitDiagram_iff_of_isEquivalenceEdge {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C}
    (h : IsArrow f (functionSpaceVertexEquiv _ C p) (functionSpaceVertexEquiv _ C q))
    (hf : IsEquivalenceEdge f) : IsLimitDiagram p ↔ IsLimitDiagram q := by
  obtain ⟨rfl, rfl⟩ := isArrow_functionSpaceVertexEquiv_iff.1 h
  refine isLimitDiagram_iff_of_equivalenceCylinder (uncurry f) ?_
  have h : IsEquivalenceEdge (curry (uncurry f)) := by rwa [curry_uncurry]
  exact h

end HigherAlgebra.Limits
