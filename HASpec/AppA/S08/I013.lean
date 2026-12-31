module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary A.8.13 (p. 1450). Let `C` be a recollement of `C₀` and `C₁`, and let
`L₁ : C ⟶ C₁` be a left adjoint of the inclusion, written `j^*` in the source. Suppose that
`C₀` has an initial object. Then `L₁` has a left adjoint `j : C₁ ⟶ C`, written `j_!`, and it
is fully faithful. A left adjoint is unique up to equivalence, and the statement says that
every choice is fully faithful.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. -/
@[expose] public def HASpec.recollementExtensionByZero : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ P₁ : ObjectProperty C.HomotopyCategory),
    Recollement C P₀ P₁ →
    (∃ z : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌, IsInitial (fullSubcategory C P₀ : SSet.{u}) z) →
    ∀ L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u}), Reflection P₁ L₁ →
      (∃ j : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint j L₁) ∧
      ∀ j : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint j L₁ →
        SimplicialMap.IsFullyFaithful j
