module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Reduced and excisive functors under composition and equivalence

Composition with a functor that preserves finite limits takes reduced functors to reduced functors
and excisive functors to excisive functors. Both properties are invariant under equivalence of
functors. We also describe the maps to the ∞-category of reduced excisive functors by their values
at the vertices.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A C D : SSet.{u}}

/-- A functor that preserves finite limits preserves final objects. -/
private theorem isFinal_app {G : C ⟶ D} (hG : PreservesFiniteLimits G) {x : C _⦋0⦌}
    (hx : IsFinal C x) : IsFinal D (G.app (op ⦋0⦌) x) := by
  have key {E : SSet.{u}} (y : E _⦋0⦌) :
      IsLimitDiagram (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) y) ↔
        IsFinal E y := by
    have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial
      (SSet.const y)
    rwa [SSet.comp_const, SSet.yonedaEquiv_const] at e
  have h := hG (⊥_ SSet.{u}) _ ((key x).2 hx)
  rwa [SSet.const_comp, key] at h

/-- The composite of a reduced functor and a functor that preserves finite limits is reduced. -/
theorem IsReduced.comp {F : A ⟶ C} (hF : IsReduced F) {G : C ⟶ D}
    (hG : PreservesFiniteLimits G) : IsReduced (F ≫ G) :=
  fun x hx ↦ isFinal_app hG (hF x hx)

/-- The composite of an excisive functor and a functor that preserves finite limits is excisive. -/
theorem IsExcisive.comp {F : A ⟶ C} (hF : IsExcisive F) {G : C ⟶ D}
    (hG : PreservesFiniteLimits G) : IsExcisive (F ≫ G) := by
  intro σ hσ
  have h := hG (Λ[2, 2] : SSet.{u}) _ (hF σ hσ)
  rwa [Category.assoc, Category.assoc] at h

/-- A functor that is equivalent to a reduced functor is reduced. -/
theorem IsReduced.of_areHomotopic [D.Quasicategory] {F G : A ⟶ D} (hF : IsReduced F)
    (h : AreHomotopic F G) : IsReduced G := by
  obtain ⟨i⟩ := h.nonempty_mapHomotopyCategory_iso
  exact fun x hx ↦ isFinal_of_nonempty_iso (hF x hx) ⟨i.app (HomotopyCategory.mk x)⟩

/-- A functor that is equivalent to an excisive functor is excisive. -/
theorem IsExcisive.of_areHomotopic [D.Quasicategory] {F G : A ⟶ D} (hF : IsExcisive F)
    (h : AreHomotopic F G) : IsExcisive G :=
  fun σ hσ ↦ (Limits.isPullbackSquare_iff_of_areHomotopic (h.comp_left σ)).1 (hF σ hσ)

/-- A map to the functor category has values in the reduced excisive functors if and only if its
vertices are reduced and excisive. -/
theorem range_le_reducedExcisiveFunctors_iff {K : SSet.{u}} (f : K ⟶ (ihom A).obj D) :
    Subcomplex.range f ≤ reducedExcisiveFunctors A D ↔ ∀ x : K _⦋0⦌,
      IsReduced ((functionSpaceVertexEquiv A D).symm (f.app (op ⦋0⦌) x)) ∧
        IsExcisive ((functionSpaceVertexEquiv A D).symm (f.app (op ⦋0⦌) x)) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ le_inf (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (h x).2)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (h x).1)⟩
  have hx := h (op ⦋0⦌) ⟨x, rfl⟩
  exact ⟨(mem_fullSubcategory_obj_zero _ _).1 hx.2, (mem_fullSubcategory_obj_zero _ _).1 hx.1⟩

end HigherAlgebra.Excision
