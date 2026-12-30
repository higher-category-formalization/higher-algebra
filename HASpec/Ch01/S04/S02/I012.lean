module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Notation 1.4.2.12 (p. 143). For a square `τ` with vertices
`W, X, Y, Z` at 00, 10, 01, 11, the image square gives a cone `c` on the cospan
`F(X) → F(Z) ← F(Y)`. A map of cones from `c` to a limit `l` projects to the
comparison from `F(W)` to the pullback. This map is well defined up to homotopy.
For another limit, the comparison agrees after composing with the equivalence
between the two pullbacks.

If `τ` is a pushout with zero off-diagonal vertices and their images are zero,
then `Z` represents the suspension of `W`. The square of `l` exhibits its cone
point as the loop object of `F(Z)`. This uses the same comparison as above.

The equivalence test for the image square is an additional check for 1.4.2.13.
All comparisons are projected from edges over the given cospan. -/
@[expose] public def HASpec.pullbackComparison : Prop :=
  let FiniteLimits (D : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q
  let vertex {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) (i j : Fin 2) :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let ZeroCorners {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
    IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory], FiniteLimits D →
    ∀ (F : C ⟶ D) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      let q := horn22LeftConeIsoSquare.hom ≫ τ ≫ F
      let p := simplicialJoinInr Δ[0] _ ≫ q
      let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
      let π := simplicialOvercategoryProjection p
      π.app (op ⦋0⦌) c = F.app (op ⦋0⦌) (vertex τ 0 0) ∧
      (∃ l, IsInfinityLimit p l) ∧
      ∀ l, IsInfinityLimit p l →
        Nonempty (Edge c l) ∧
        (∀ e e' : Edge c l, homMk (e.map π) = homMk (e'.map π)) ∧
        (∀ l', IsInfinityLimit p l' → Nonempty (Edge l l') ∧
          ∀ (e : Edge c l) (i : Edge l l') (e' : Edge c l'),
            IsIso (homMk (i.map π)) ∧ homMk (e.map π) ≫ homMk (i.map π) = homMk (e'.map π)) ∧
        (∀ e : Edge c l, IsIso (homMk (e.map π)) ↔ IsPullbackSquare (τ ≫ F)) ∧
        (IsPushoutSquare τ → ZeroCorners τ → ZeroCorners (τ ≫ F) →
          let σ := horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv p l).val
          IsPullbackSquare σ ∧ ZeroCorners σ ∧
            vertex σ 0 0 = π.app (op ⦋0⦌) l ∧
            vertex σ 1 1 = F.app (op ⦋0⦌) (vertex τ 1 1))
