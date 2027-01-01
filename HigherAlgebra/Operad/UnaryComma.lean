module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.TrivialOperadAlgebras
public import HigherAlgebra.Quasicategory.LocallyCocartesianComma
-- Reuse the classification of the projection components over the inert maps.
import all HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Comma limits over the unary subcategory

For [HA 2.4.2.11(a)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296),
the projections with locally coCartesian lifts give initial objects in
the components of the comma category. A single such family suffices to
compute the cone condition for the right Kan extension.
-/

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HigherToposTheory (IsLocallyCocartesianEdge fullSubcategory nerveEdge nerveVertex
  simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConePoint
  IsLimitDiagram)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

variable {O C : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
  {x : O _⦋0⦌} {N : FinitePointed.{u}} (hx : r.app (op ⦋0⦌) x = nerveVertex N)
  {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
  (hs : ∀ j, stdSimplex.δ 1 ≫ e j = SSet.const x)
  (he : ∀ j, e j ≫ r = nerveEdge (ρ N j))
  (hc : ∀ j, IsLocallyCocartesianEdge r (e j))

include hr hx hs he hc

/-- The chosen projection lifts form a left anodyne family in the comma
category from this vertex into the unary subcategory. -/
public theorem isLeftAnodyneFamily_overOne : IsLeftAnodyneFamily (overOne r) x e := by
  refine isLeftAnodyneFamily_of_isLocallyCocartesianEdge hs hc (fun i b hb ↦ ?_)
    fun n f g hf hg ↦ ?_
  · rw [he, δ_zero_nerveEdge] at hb
    exact const_vertex_injective hb
  · simp only [he]
    refine existsUnique_edgeCone hr f ?_ ?_
    · rw [← Category.assoc, hf, SSet.const_comp, hx]
    · rw [← Category.assoc, hg, Category.assoc, fullSubcategory_overOne_comp hr, SSet.comp_const]

/-- Restriction to the chosen lifts preserves and detects the limit. -/
public theorem isLimitDiagram_rightCommaCone_overOne_iff [C.Quasicategory] (M : O ⟶ C)
    (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O)
    (hpoint : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hlegs : ∀ j, discreteConeLeg j ≫ c = e j) :
    IsLimitDiagram (rightCommaCone (overOne r) x ≫ M) ↔ IsLimitDiagram (c ≫ M) := by
  obtain ⟨j, hj, hl⟩ := isLeftAnodyneFamily_overOne hr hx hs he hc
  have hj' : HigherToposTheory.IsCofinal (opFunctor.map j) :=
    HigherToposTheory.isCofinal_of_isRightAnodyne
      ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).2
        ((LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions
          j).1 hj))
  have h := (existsUnique_discreteCone x e hs).unique ⟨hpoint, hlegs⟩
    ⟨point_comp_map_rightCommaCone j, hl⟩
  rw [h]
  exact HigherToposTheory.isLimitDiagram_restrict_iff_of_op_cofinal hj' _

/-- It suffices to test the product on one chosen family of local lifts at this vertex. -/
public theorem isProductCone_iff_isLimitDiagram_rightCommaCone [C.Quasicategory] (M : O ⟶ C) :
    IsProductCone (M.app (op ⦋0⦌) x) (fun j ↦ e j ≫ M) ↔
      IsLimitDiagram (rightCommaCone (overOne r) x ≫ M) := by
  obtain ⟨c, ⟨hp, hl⟩, -⟩ := existsUnique_discreteCone x e hs
  rw [isLimitDiagram_rightCommaCone_overOne_iff hr hx hs he hc M c hp hl]
  have hpoint : simplicialLeftConePoint.app _ ≫ c ≫ M = SSet.const (M.app (op ⦋0⦌) x) := by
    rw [← Category.assoc, hp, SSet.const_comp]
  have hlegs (j) : discreteConeLeg j ≫ c ≫ M = e j ≫ M := by rw [← Category.assoc, hl]
  refine ⟨fun ⟨d, hd, hd', hlim⟩ ↦ ?_, fun h ↦ ⟨_, hpoint, hlegs, h⟩⟩
  have hsrc (j) : stdSimplex.δ 1 ≫ e j ≫ M = SSet.const (M.app (op ⦋0⦌) x) := by
    rw [← Category.assoc, hs, SSet.const_comp]
  have h := (existsUnique_discreteCone _ _ hsrc).unique ⟨hd, hd'⟩ ⟨hpoint, hlegs⟩
  subst d
  exact hlim

end HigherAlgebra.Operad
