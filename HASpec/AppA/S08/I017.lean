module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal IsPointed IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition A.8.17 (p. 1454). Let `C` be a recollement of `C₀` and `C₁`, and let
`L₀ : C ⟶ C₀` be a left adjoint of the inclusion. Then the following are equivalent:
(1) `C` is stable;
(2) `C₀` and `C₁` are stable, and the restriction of `L₀` to `C₁` is exact.

The source writes `C₀, C₁ ⊆ X` for the two subcategories, a slip for `C₀, C₁ ⊆ C`. It also names a
left adjoint `L₁ : C ⟶ C₁`, which does not occur in the two conditions. It exists by A.8.1.
The exactness in (2) follows from the stability of `C₀` and `C₁`, because `L₀` and the inclusion of
`C₁` are left exact. It is stated here because the source states it.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. `Stable` lists the conditions of 1.1.1.9.
`Exact` is the definition in the text before 1.1.4.1: zero objects go to zero objects and fiber
sequences go to fiber sequences. -/
@[expose] public def HASpec.stableRecollement : Prop :=
  let LeftExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F)
  let Reflection {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
      (L : C ⟶ (fullSubcategory C P : SSet.{u})) : Prop :=
    IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι
  let Recollement (C : SSet.{u}) (P₀ P₁ : ObjectProperty C.HomotopyCategory) : Prop :=
    AdmitsFiniteLimits C ∧
    (P₀.IsClosedUnderIsomorphisms ∧ P₁.IsClosedUnderIsomorphisms) ∧
    ∃ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
      (Reflection P₀ L₀ ∧ Reflection P₁ L₁) ∧ (LeftExact L₀ ∧ LeftExact L₁) ∧
      (∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x)) ∧
      ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
        IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f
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
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ P₁ : ObjectProperty C.HomotopyCategory),
    Recollement C P₀ P₁ →
    ∀ L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u}), Reflection P₀ L₀ →
      (Stable C ↔ (Stable (fullSubcategory C P₀ : SSet.{u}) ∧
        Stable (fullSubcategory C P₁ : SSet.{u})) ∧ Exact ((fullSubcategory C P₁).ι ≫ L₀))
