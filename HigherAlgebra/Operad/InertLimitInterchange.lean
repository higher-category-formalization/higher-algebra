module

public import HigherAlgebra.Operad.InertLimit
public import HigherAlgebra.Quasicategory.RelativeLimitProductCones
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Relative limits detected by inert decompositions

In the first step of the proof of HA 3.2.2.1 (p. 363), a coherent family
of inert decompositions splits a cone into cones over the individual
colors. The same argument works for arbitrary blocks. Each decomposition
is already a relative limit, so interchange recovers the limit at its apex.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (leftConeBaseVertex nerveEdge simplicialLeftCone
  simplicialLeftConePoint simplicialLeftConeVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory (discreteConeLeg isRelativeLimitDiagram_productLeftCones)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y K : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
  {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
  {F : X ⟶ Y} {J : Type u} {N : FinitePointed.{u}}
  {M : J → FinitePointed.{u}} {g : ∀ i, N ⟶ M i}

/-- Given a family of decompositions by inert edges over a partition of the
ordinary elements of `N`, the cone at the common source is an `F`-limit if
each cone at a target is an `F`-limit. This includes the empty partition. -/
public theorem IsOperadFibration.isRelativeLimitDiagram_of_inertSlices
    (hF : IsOperadFibration p q F)
    (hp₁ : HasInertLifts p) (hp₂ : HasSegalMappingSpaces p)
    (hq₁ : HasInertLifts q) (hq₂ : HasSegalMappingSpaces q)
    (α : (Σ i, ULift.{u} (Fin (M i).arity)) ≃ ULift.{u} (Fin N.arity))
    (hα : ∀ s, (g s.1).toFun (some (α s)) = some s.2)
    (H : simplicialLeftCone K ⊗ simplicialLeftCone (nerve (Discrete J)) ⟶ X)
    (hrows : ∀ x : (simplicialLeftCone K) _⦋0⦌,
      let c := lift (SSet.const x) (𝟙 (simplicialLeftCone (nerve (Discrete J)))) ≫ H
      ∃ a : X _⦋0⦌, p.app (op ⦋0⦌) a = ComposableArrows.mk₀ N ∧
        simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const a ∧
        ∀ i, IsInertEdge p (discreteConeLeg i ≫ c) ∧
          (discreteConeLeg i ≫ c) ≫ p = nerveEdge (g i))
    (hcols : ∀ i : J, IsRelativeLimitDiagram F
      (lift (𝟙 (simplicialLeftCone K))
        (SSet.const (leftConeBaseVertex (ComposableArrows.mk₀ (Discrete.mk i)))) ≫ H)) :
    IsRelativeLimitDiagram F (lift (𝟙 (simplicialLeftCone K))
      (SSet.const (simplicialLeftConeVertex (nerve (Discrete J)))) ≫ H) := by
  apply isRelativeLimitDiagram_productLeftCones F hF.2 H
  · intro x
    obtain ⟨a, ha, hc, he⟩ := hrows x
    exact hF.isRelativeLimitDiagram_of_isInertEdge hp₁ hp₂ hq₁ hq₂ α hα ha hc
      (fun i => (he i).1) (fun i => (he i).2)
  · intro y
    have hy : y = ComposableArrows.mk₀ (Discrete.mk (y.obj 0).as) := ComposableArrows.ext₀ rfl
    rw [hy]
    exact hcols _

end HigherAlgebra.Operad
