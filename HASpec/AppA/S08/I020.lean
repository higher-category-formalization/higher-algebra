module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.ZeroEdges

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories
  (IsFinal IsPointed IsZero)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition A.8.20 (p. 1455). Let `C` be a stable quasicategory, and let `C₀`
be a full subcategory which is closed under equivalence. The following are equivalent: (1) the
inclusion of `C₀` in `C` has a left adjoint and a right adjoint; (2) there is a full
subcategory `C₁` such that `C` is a recollement of `C₀` and `C₁`.

If they hold, then `C₁` is the full subcategory on the objects `y` such that `Map(x, y)` is
contractible for all `x` in `C₀`. The statement says this for every `C₁` as in (2). It is an
equality of classes of objects, since both classes are closed under equivalence.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. `Stable` lists the conditions of 1.1.1.9. -/
@[expose] public def HASpec.stableRecollementCriterion : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ : ObjectProperty C.HomotopyCategory), Stable C →
    P₀.IsClosedUnderIsomorphisms →
    let i₀ := (fullSubcategory C P₀).ι
    let orthogonal : ObjectProperty C.HomotopyCategory := fun Y ↦
      ∀ x : C _⦋0⦌, P₀ (mk x) →
        IsWeaklyContractible
          (LeanFormalizations.Quasicategories.rightMappingSpace x (objEquiv Y))
    ((∃ L, IsQuasicategoryLeftAdjoint L i₀) ∧ (∃ R, IsQuasicategoryLeftAdjoint i₀ R) ↔
      ∃ P₁, Recollement C P₀ P₁) ∧
    ∀ P₁, Recollement C P₀ P₁ → P₁ = orthogonal
