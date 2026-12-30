module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.4.2.15 (pp. 144–145), proposed reading of clause (2).
Write P for pullback over the cospan of a square. For a pushout τ with vertices
W, X, Y, Z at 00, 10, 01, 11, the map θ goes from P(Fτ) to ΩF(ΣW).
Its composite with the comparison for Fτ represents the comparison at W.

With F fixed, the printed comparison for Στ starts at F(ΣW), whereas θ ends
at ΩF(ΣW). Here the next comparison κ is taken on R = ΩF(Στ). Thus κ after θ
goes from P(Fτ) to P(R). It is the 00 vertex of a pullback in the arrow
category with the comparisons at X, Y, Z at the other vertices.

The families s and r choose suspensions and loops coherently over τ. The loop
squares have the very same cospans as the images of the suspension squares.
A comparison is projected from a map of cones to a limit over the given cospan.
The two triangles exhibit the required compositions up to homotopy. -/
@[expose] public def HASpec.loopedExcisionComparison : Prop :=
  let I := (Δ[1] : SSet.{u})
  let Q := I ⊗ I
  let base := simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.{u}.hom
  let FiniteLimits (A : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ A), ∃ q : simplicialLeftCone K ⟶ A,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q
  let vertex {A : SSet.{u}} (σ : Q ⟶ A) (i j : Fin 2) :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let ZeroCorners {A : SSet.{u}} (σ : Q ⟶ A) : Prop :=
    IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
  let square {A : SSet.{u}} (s : Q ⟶ (ihom Q).obj A) (i j : Fin 2) :=
    (functionSpaceVertexEquiv Q A).symm (vertex s i j)
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C → IsPointed D → FiniteLimits D →
    ∀ F : C ⟶ D, IsReduced F → ∀ τ : Q ⟶ C, IsPushoutSquare τ →
      let Comparison (σ ρ : Q ⟶ D) (a : I ⟶ D) : Prop :=
        let q := horn22LeftConeIsoSquare.hom ≫ σ
        let p := simplicialJoinInr Δ[0] _ ≫ q
        let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
        ∃ l, IsInfinityLimit p l ∧
          horn22LeftConeIsoSquare.hom ≫ ρ = (simplicialOvercategoryVertexEquiv p l).val ∧
          ∃ e : Edge c l, SSet.yonedaEquiv a = (e.map (simplicialOvercategoryProjection p)).edge
      let Composite (f g h : I ⟶ D) : Prop :=
        ∃ δ : (Δ[2] : SSet.{u}) ⟶ D, stdSimplex.δ 2 ≫ δ = f ∧
          stdSimplex.δ 0 ≫ δ = g ∧ stdSimplex.δ 1 ≫ δ = h
      ∃ (s : Q ⟶ (ihom Q).obj C) (r : Q ⟶ (ihom Q).obj D)
        (A : Q ⟶ (ihom I).obj D) (η θ ηW κ : I ⟶ D),
        let R := r ≫ evalAtVertex (squareShapeVertex 0 0) D
        let arrow (i j : Fin 2) := (functionSpaceVertexEquiv I D).symm (vertex A i j)
        let At (i j : Fin 2) (a : I ⟶ D) := Comparison (square s i j ≫ F) (square r i j) a
        s ≫ evalAtVertex (squareShapeVertex 0 0) C = τ ∧
        (∀ i j, ZeroCorners (square s i j) ∧ IsPushoutSquare (square s i j)) ∧
        base ▷ Q ≫ uncurry r = base ▷ Q ≫ uncurry s ≫ F ∧
        (∀ i j, ZeroCorners (square r i j) ∧ IsPullbackSquare (square r i j)) ∧
        Comparison (τ ≫ F) (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) η ∧
        At 0 0 ηW ∧ Composite η θ ηW ∧
        Comparison R (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) κ ∧
        Composite θ κ (arrow 0 0) ∧
        At 1 0 (arrow 1 0) ∧ At 0 1 (arrow 0 1) ∧ At 1 1 (arrow 1 1) ∧
        IsPullbackSquare A
