module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.13 (p. 143). A reduced functor between
pointed quasicategories, with finite colimits in the source and finite limits
in the target, is excisive if and only if the canonical comparison from
`F(X)` to the loop object of `F(Σ X)` is an equivalence for every `X`.

A suspension of `X` is a pushout with `X` at 00 and zero objects at 10 and 01.
For every such square the image corners are zero, so a limit of the image
cospan represents the loop object. As in 1.4.2.12, the test uses the class of
the projection of a map of cones over that cospan. We require existence of
the squares, limits and comparison edges and test all choices. -/
@[expose] public def HASpec.excisiveIffSuspensionComparison : Prop :=
  let FiniteLimits (D : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q
  let vertex {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) (i j : Fin 2) :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let ZeroCorners {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
    IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C → IsPointed D → FiniteLimits D →
    ∀ F : C ⟶ D, IsReduced F →
      (IsExcisive F ↔ ∀ X : C _⦋0⦌,
        let Susp (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
          vertex τ 0 0 = X ∧ ZeroCorners τ ∧ IsPushoutSquare τ
        (∃ τ, Susp τ) ∧ ∀ τ, Susp τ →
          let q := horn22LeftConeIsoSquare.hom ≫ τ ≫ F
          let p := simplicialJoinInr Δ[0] _ ≫ q
          let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
          let π := simplicialOvercategoryProjection p
          ZeroCorners (τ ≫ F) ∧ π.app (op ⦋0⦌) c = F.app (op ⦋0⦌) X ∧
          (∃ l, IsInfinityLimit p l) ∧ ∀ l, IsInfinityLimit p l →
            Nonempty (Edge c l) ∧ ∀ e : Edge c l, IsIso (homMk (e.map π)))
