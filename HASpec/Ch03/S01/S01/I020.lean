module

public import HASpec.Ch04.S04.S02.I008
public import HigherToposTheory.Chapter1.SimplicialCones

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianFibration simplicialRightCone simplicialRightConeDiagram
  simplicialRightConeVertex)
open scoped Simplicial

universe u

namespace HASpec

open Ch04S04S02I008Helpers

/-- Higher Algebra, Proposition 3.1.1.20 (p. 328). Let the coCartesian fibration of
∞-operads `q` be compatible with `K`-indexed colimits. Given an active diagram `p` and
a prescribed active cone `p₀` on its image whose vertex lies over ⟨1⟩, there is an
operadic `q`-colimit cone extending `p` and lifting that very cone `p₀`. -/
def OperadicColimitLiftPrescribedCone : Prop :=
  ∀ (K O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → IsCocartesianFibration q → isInfinityOperad C (q ≫ r) →
    compatibleWithColimits r q K →
    ∀ (p : K ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
      (p₀ : simplicialRightCone K ⟶ (activeSubcomplex r : SSet.{u})),
      simplicialRightConeDiagram.app K ≫ p₀ = p ≫ activeMap q rfl →
      r.app (op ⦋0⦌) (p₀.app (op ⦋0⦌) (simplicialRightConeVertex K)).val =
        ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ pbar : simplicialRightCone K ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
        simplicialRightConeDiagram.app K ≫ pbar = p ∧
        pbar ≫ activeMap q rfl = p₀ ∧ isOperadicColimit r q pbar

end HASpec
