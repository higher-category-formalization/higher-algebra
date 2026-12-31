module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe w u

namespace HASpec

/-- Higher Algebra, Definition 1.3.5.20 (p. 129). Let `C` be a stable ∞-category which admits small
filtered colimits. A t-structure `(C≥0, C≤0)` on `C` is compatible with filtered colimits if `C≤0`
is closed under small filtered colimits in `C`.

Smallness is measured in an arbitrary universe `w` (`FunctorToTypes.Small.{w} K`), independent of
the universe `u` of `C`. Filteredness of the indexing simplicial set `K` is `IsFiltered K`
(HTT Definition 5.3.1.7).

The defining predicate `Compatible` states that whenever a colimit cone `q : K▷ ⟶ C` over a
`w`-small filtered diagram `K` has its base diagram landing in `fullSubcategory C Q`, the entire
colimit cone `q` lands in `fullSubcategory C Q`. The statement compares this with two equivalent
formulations:
1. Closure of the colimit cone vertex (`SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)`)
   in `Q` whenever every vertex of the base diagram lies in `Q`.
2. `fullSubcategory C Q` itself admits all `w`-small filtered colimits and its inclusion into `C`
   preserves all `w`-small filtered colimits. -/
def tStructureCompatibleWithFilteredColimits : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X =>
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  let AdmitsSmallFilteredColimits (X : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], IsFiltered K → ∀ d : K ⟶ X,
      ∃ q : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q
  ∀ (C : SSet.{u}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory),
    Stable C → IsTStructure P Q → AdmitsSmallFilteredColimits C →
      let CLeZero : C.Subcomplex := fullSubcategory C Q
      let Compatible : Prop :=
        ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], IsFiltered K →
          ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q →
            SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ CLeZero →
              SSet.Subcomplex.range q ≤ CLeZero
      (Compatible ↔
        ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], IsFiltered K →
          ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q →
            (∀ k : K _⦋0⦌,
              Q (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
            Q (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)))) ∧
      (Compatible ↔
        AdmitsSmallFilteredColimits (CLeZero : SSet.{u}) ∧
        ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], IsFiltered K →
          ∀ q : simplicialRightCone K ⟶ (CLeZero : SSet.{u}),
            IsColimitDiagram q → IsColimitDiagram (q ≫ CLeZero.ι))

end HASpec
