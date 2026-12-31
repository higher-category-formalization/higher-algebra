module

public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter7.SheafLimitEquivalence

/-!
# Limit diagrams and comparison maps

Let `q` be a cone over a diagram `p`, and let `l` be a limit of `p`. An edge from `q` to `l` in the
quasicategory of cones over `p` gives a comparison map from the cone point of `q` to the limit. Such
an edge always exists, and `q` is a limit diagram exactly when the comparison map is an equivalence.
-/

public section

open CategoryTheory HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K C : SSet.{u}} [C.Quasicategory] {p : K ⟶ C}

/-- Every cone has a comparison map to a limit. The cone is a limit diagram exactly when this map
is an equivalence. -/
theorem nonempty_comparison_and_isLimitDiagram_iff (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = p) {l : (simplicialOvercategory p) _⦋0⦌}
    (hl : IsInfinityLimit p l) :
    Nonempty (SSet.Edge ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) l) ∧
      ∀ e : SSet.Edge ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) l,
        IsLimitDiagram q ↔ IsIso (homMk (e.map (simplicialOvercategoryProjection p))) := by
  obtain ⟨⟨q', hq'⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv p).symm.surjective l
  have h : IsLimitDiagram q' := by
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply] at hl
  refine ⟨exists_coneComparisonEdge q q' hq hq' h, fun e ↦ ?_⟩
  exact (isLimitDiagram_iff_isEquivalence_coneComparison (hc := hq) (hq := hq') h e).trans
    ⟨fun h ↦ isIso_homMk_of_edge_eq (coneComparisonApexEdge e)
        (e.map (simplicialOvercategoryProjection p)) rfl h,
      fun h ↦ isIso_homMk_of_edge_eq (e.map (simplicialOvercategoryProjection p))
        (coneComparisonApexEdge e) rfl h⟩

/-- A cone is a limit diagram exactly when there is a limit for which some comparison map is an
equivalence. -/
theorem isLimitDiagram_iff_exists_comparison (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = p) :
    IsLimitDiagram q ↔ ∃ l, IsInfinityLimit p l ∧
      ∃ e : SSet.Edge ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) l,
        IsIso (homMk (e.map (simplicialOvercategoryProjection p))) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, e, he⟩ ↦
    ((nonempty_comparison_and_isLimitDiagram_iff q hq hl).2 e).2 he⟩
  have hl : IsInfinityLimit p ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) := by
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  obtain ⟨⟨e⟩, he⟩ := nonempty_comparison_and_isLimitDiagram_iff q hq hl
  exact ⟨_, hl, e, (he e).1 h⟩

end HigherAlgebra.Limits
