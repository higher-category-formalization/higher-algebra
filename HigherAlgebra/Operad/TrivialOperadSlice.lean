module

public import HigherAlgebra.ModelCategory.SliceBaseChange
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.Operad.TrivialOperadFiber

/-!
# The slice over the trivial ∞-operad

Consider the model structure for ∞-operads on `MarkedOver inertEdges`. The inclusion of the point
`⟨1⟩` into the trivial ∞-operad is a weak equivalence, and it stays a weak equivalence after base
change along every fibration. So base change along this inclusion is a Quillen equivalence of the
slice over the trivial ∞-operad with the slice over the point
(`isEquivalence_leftDerived_mapPullbackAdj_trivialOperad`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory HomotopicalAlgebra
open HigherToposTheory (IsQuillenAdjunction simplicialGeometricWeakEquivalences)
open Limits SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

attribute [local instance] ModelCategory.over

/-- Composition with the inclusion of the point `⟨1⟩` into the trivial ∞-operad and base change
along it form a Quillen equivalence of the slices. -/
theorem isEquivalence_leftDerived_mapPullbackAdj_trivialOperad
    [ModelCategory (MarkedOver inertEdges.{u})]
    (hW : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hF : ∀ Z : MarkedOver inertEdges.{u}, IsFibrant Z ↔ IsMarkedOperad Z)
    {P : MarkedOver inertEdges.{u}} (i : P ⟶ naturalPreoperad trivialOperad.{u})
    (φ : P.obj.left.obj ≅ Δ[0])
    (hi : i.hom.left.hom = SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩)) :
    ∃ h : IsQuillenAdjunction (Over.mapPullbackAdj i), h.leftDerived.IsEquivalence := by
  refine ⟨_, isEquivalence_leftDerived_mapPullbackAdj i fun Y p _ ↦ (hW _).2 fun Z hZ ↦ ?_⟩
  have : IsFibrant (naturalPreoperad trivialOperad.{u}) :=
    (hF _).2 (isMarkedOperad_naturalPreoperad isInfinityOperad_inert)
  exact simplicialGeometricWeakEquivalences_precomp_of_isPullback_trivialOperad
    ((hF Y).1 (isFibrant_of_fibration p)) φ hi (IsPullback.of_hasPullback p i) hZ

end HigherAlgebra.Operad
