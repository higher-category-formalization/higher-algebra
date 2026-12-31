module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex homotopyEnrichmentEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal IsPointed IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark A.8.19 (p. 1455). Let `C` be a stable quasicategory which is a
recollement of `C₀` and `C₁`. The inclusions `i₀ = i_*` and `i₁ = j_*` have left adjoints `L₀
= i^*` and `L₁ = j^*`. 1. `i₀` has a right adjoint `R = i^!`. 2. `L₁` has a left adjoint `J =
j_!`, and every left adjoint of `L₁` is fully faithful. These are the six functors of the
printed diagram. The diagram has two misprints. The arrow `j_!` is drawn from `C` to `C₁`, but the
functor goes from `C₁` to `C`. The lowest arrow from `C` to `C₁` has the label `j_*` instead of
`j^*`. The text before the diagram is correct, and the statement follows it.

The other clauses are additions. They determine the two new functors by their counits. Let
`u : x ⟶ i₀ (L₀ x)` and `v : x ⟶ i₁ (L₁ x)` be the units of the first two adjunctions.
3. There are `R` as in 1 and a transformation `ε : i₀ (R x) ⟶ x` with a fiber sequence
   `i₀ (R x) ⟶ x ⟶ i₁ (L₁ x)` for every `x`, whose maps are `ε` and `v`. Composition with `ε` is an
   equivalence from `Map(y, i₀ (R x))` to `Map(y, x)` for all `y` in `C₀`.
4. There are `J` as in 2 and a transformation `δ : J (L₁ x) ⟶ x` with a fiber sequence
   `J (L₁ x) ⟶ x ⟶ i₀ (L₀ x)` for every `x`, whose maps are `δ` and `u`. Composition with `δ` is an
   equivalence from `Map(J y, J (L₁ x))` to `Map(J y, x)` for all `y` in `C₁`.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. `Stable` lists the conditions of 1.1.1.9. -/
@[expose] public def HASpec.stableRecollementAdjoints : Prop :=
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
  let component {A C : SSet.{u}} {F G : A ⟶ C} (H : SSet.Homotopy F G) (x : A _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ C := intervalEdge x ≫ H.h
  let Postcomposes {C : SSet.{u}} (y : C _⦋0⦌) (k : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
    IsIso (homotopyHomPostcompose (homotopyEnrichmentVertex C y)
      (homotopyEnrichmentEdge (SSet.Edge.mk' (SSet.yonedaEquiv k))))
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ P₁ : ObjectProperty C.HomotopyCategory), Stable C →
    Recollement C P₀ P₁ →
    ∀ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
      Reflection P₀ L₀ → Reflection P₁ L₁ →
      let i₀ := (fullSubcategory C P₀).ι
      let i₁ := (fullSubcategory C P₁).ι
      (∃ R : C ⟶ (fullSubcategory C P₀ : SSet.{u}), IsQuasicategoryLeftAdjoint i₀ R) ∧
      ((∃ J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint J L₁) ∧
        ∀ J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint J L₁ →
          SimplicialMap.IsFullyFaithful J) ∧
      (∀ v : AdjunctionUnitTransformation L₁ i₁, v.IsUnit →
        ∃ (R : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (ε : SSet.Homotopy (R ≫ i₀) (𝟙 C)),
          IsQuasicategoryLeftAdjoint i₀ R ∧
          ∀ x : C _⦋0⦌, (∀ y, Postcomposes (i₀.app (op ⦋0⦌) y) (component ε x)) ∧
            ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
              squareTopEdge σ = component ε x ∧ squareRightEdge σ = component v x) ∧
      ∀ u : AdjunctionUnitTransformation L₀ i₀, u.IsUnit →
        ∃ (J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C) (δ : SSet.Homotopy (L₁ ≫ J) (𝟙 C)),
          IsQuasicategoryLeftAdjoint J L₁ ∧
          ∀ x : C _⦋0⦌, (∀ y, Postcomposes (J.app (op ⦋0⦌) y) (component δ x)) ∧
            ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
              squareTopEdge σ = component δ x ∧ squareRightEdge σ = component u x
