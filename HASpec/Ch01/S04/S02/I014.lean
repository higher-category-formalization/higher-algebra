module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsStableQuasicategory IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.2.14 (pp. 143–144). A functor between stable
quasicategories is exact if and only if it carries zero objects to zero objects
and the canonical map from the suspension of `F(X)` to `F(Σ X)` is an equivalence
for every `X`. As in 1.1.4.1, exactness means preservation of zero objects and
fiber sequences. We use the shared stability predicate by 1.1.3.4.

A suspension square for `X` is a pushout with `X` at 00 and zeros at 10 and 01.
After applying `F`, a colimit of the image span represents the suspension of
`F(X)`. The comparison is the projection of an edge from this colimit to the
image cocone over that same span. We include existence of the squares, colimits
and comparison edges and test all choices. -/
@[expose] public def HASpec.exactIffSuspensionComparison : Prop :=
  let vertex {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) (i j : Fin 2) :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
    IsZero A (vertex σ 0 1) ∧ IsPullbackSquare σ
  let PreservesZero {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    PreservesZero F ∧ ∀ σ, FiberSequence σ → FiberSequence (σ ≫ F)
  let ZeroCorners {A : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) : Prop :=
    IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsStableQuasicategory C → IsStableQuasicategory D → ∀ F : C ⟶ D,
      Exact F ↔ PreservesZero F ∧ ∀ X : C _⦋0⦌,
        let Susp (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
          vertex τ 0 0 = X ∧ ZeroCorners τ ∧ IsPushoutSquare τ
        (∃ τ, Susp τ) ∧ ∀ τ, Susp τ →
          let q := horn20RightConeIsoSquare.hom ≫ τ ≫ F
          let p := simplicialJoinInl _ Δ[0] ≫ q
          let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
          let π := simplicialUndercategoryProjection p
          ZeroCorners (τ ≫ F) ∧ π.app (op ⦋0⦌) c = F.app (op ⦋0⦌) (vertex τ 1 1) ∧
          (∃ l, IsInfinityColimit p l) ∧ ∀ l, IsInfinityColimit p l →
            Nonempty (Edge l c) ∧ ∀ e : Edge l c, IsIso (homMk (e.map π))
