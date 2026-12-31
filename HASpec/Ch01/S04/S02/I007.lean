module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Chapter6.RealizationSmallFibers
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

open CategoryTheory SSet HigherToposTheory HigherAlgebra.FiniteSpaces

universe u

/-- Higher Algebra, Warning 1.4.2.7 (p. 142). The inclusion of finite
spaces into compact spaces is strict and exhibits the latter as the
idempotent completion of the former.

A compact space is finite exactly when the Wall finiteness obstruction
vanishes on each component. On a component Y, a map to BG inducing an
equivalence of fundamental groupoids classifies the universal cover.
Compute the obstruction in the reduced projective class group of ℤ[G]
using a bounded finitely generated projective model of the cover chains.
We require witnesses for the classifier and the model. The test on the
empty space has no components to check. -/
@[expose] public def HASpec.finiteAndCompactSpaces : Prop :=
  let compact := kappaCompactObjects.{u + 1, 0, u} spaces.{u} Cardinal.aleph0
  let WallVanishes (Y : KanCat.{u}) : Prop :=
    ∃ (G : Type u) (_ : Group G) (α : Y.obj ⟶ BG G),
      (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
      ∃ (D : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ)
        (_ : ∀ n, Module.Finite (MonoidAlgebra ℤ G) (D.X n))
        (_ : ∀ n, Module.Projective (MonoidAlgebra ℤ G) (D.X n)),
        (∀ n ≥ N, Subsingleton (D.X n)) ∧
        (∃ ψ : D ⟶ coverChainComplex α, QuasiIso ψ) ∧ wallEulerChar D N = 0
  (∃ h : finiteSpaces.{u} < compact, IsIdempotentCompletion (Subcomplex.homOfLE h.le)) ∧
  ∀ X : KanCat.{u}, IsCompactObject.{u + 1, u} (spaces.ofKan X) →
    (IsFiniteSpace (HomotopyCategory.mk (spaces.ofKan X)) ↔
      ∀ c : π₀ X.obj, WallVanishes (kanComponent X c))
