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

/-- Higher Algebra, Remark A.8.5 (p. 1445). Let `C` be a recollement of `C₀` and `C₁`, with left
adjoints `L₀` and `L₁` of the inclusions.

1. An object `x` lies in `C₀` if and only if `L₁ x` is a final object of `C`.
2. Let `u : x ⟶ L₀ x` be the unit. Then `L₀ u` is an equivalence. If `L₁ x` is final, then `L₁ u`
   and `u` are equivalences.

Now let `C` be pointed, and let `v : x ⟶ L₁ x` be the unit.
3. The edge `L₁ v` is an equivalence. For every fiber sequence `a ⟶ x ⟶ L₁ x` with second map `v`,
   the object `L₁ a` is final and `a` lies in `C₀`.
4. The inclusion of `C₀` has a right adjoint `R`, given by the fibers of `v`. The clause gives `R`
   with a transformation `ε` from `R` to the identity of `C`. For every `x` there is a fiber
   sequence `R x ⟶ x ⟶ L₁ x` whose maps are `ε x` and `v`. Composition with `ε x` is an equivalence
   from `Map(y, R x)` to `Map(y, x)` for all `y` in `C₀`, so `ε` is the counit.

The units `u` and `v` are arbitrary units of the two adjunctions, in the sense of HTT, Definition
5.2.2.7. As in 1.1.1.4, a fiber sequence is a pullback square with a zero object at the vertex 01.
`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. -/
@[expose] public def HASpec.recollementSubcategories : Prop :=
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
  let component {A C : SSet.{u}} {F G : A ⟶ C} (H : SSet.Homotopy F G) (x : A _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ C := intervalEdge x ≫ H.h
  let Postcomposes {C : SSet.{u}} (y : C _⦋0⦌) (k : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
    IsIso (homotopyHomPostcompose (homotopyEnrichmentVertex C y)
      (homotopyEnrichmentEdge (SSet.Edge.mk' (SSet.yonedaEquiv k))))
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ P₁ : ObjectProperty C.HomotopyCategory),
    Recollement C P₀ P₁ →
    ∀ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
      Reflection P₀ L₀ → Reflection P₁ L₁ →
      let ι₀ := (fullSubcategory C P₀).ι
      let ι₁ := (fullSubcategory C P₁).ι
      (∀ x : C _⦋0⦌, P₀ (mk x) ↔ IsFinal C ((L₁ ≫ ι₁).app (op ⦋0⦌) x)) ∧
      (∀ u : AdjunctionUnitTransformation L₀ ι₀, u.IsUnit → ∀ x : C _⦋0⦌,
        IsEquivalenceEdge (component u x ≫ L₀) ∧
        (IsFinal C ((L₁ ≫ ι₁).app (op ⦋0⦌) x) →
          IsEquivalenceEdge (component u x ≫ L₁) ∧ IsEquivalenceEdge (component u x))) ∧
      (IsPointed C → ∀ v : AdjunctionUnitTransformation L₁ ι₁, v.IsUnit →
        (∀ x : C _⦋0⦌, IsEquivalenceEdge (component v x ≫ L₁) ∧
          ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
            squareRightEdge σ = component v x →
              IsFinal C ((L₁ ≫ ι₁).app (op ⦋0⦌) (vertex σ 0 0)) ∧ P₀ (mk (vertex σ 0 0))) ∧
        ∃ (R : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (ε : SSet.Homotopy (R ≫ ι₀) (𝟙 C)),
          IsQuasicategoryLeftAdjoint ι₀ R ∧
          ∀ x : C _⦋0⦌, (∀ y : C _⦋0⦌, P₀ (mk y) → Postcomposes y (component ε x)) ∧
            ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
              squareTopEdge σ = component ε x ∧ squareRightEdge σ = component v x)
