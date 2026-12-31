module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition A.8.1 (p. 1444). Let `C` be a quasicategory with finite limits, and
let `P₀`, `P₁` be classes of objects of `C`, with full subcategories `C₀`, `C₁`. The local
predicate `Recollement C P₀ P₁` lists the printed conditions. (a) The classes `P₀` and `P₁`
are closed under equivalence. (b) The inclusions of `C₀` and `C₁` have left adjoints `L₀ : C ⟶
C₀` and `L₁ : C ⟶ C₁`. (c) `L₀` and `L₁` are left exact, so they carry limit cones over finite
simplicial sets to limit cones. (d) `L₁` carries every object of `C₀` to a final object of
`C`. (e) An edge of `C` is an equivalence if `L₀` and `L₁` carry it to equivalences. The roles
of `P₀` and `P₁` are not symmetric in (d).

The first two clauses are the other claims of the source.
1. A class with (a) and (b) is closed under all limits that exist in `C`, and its full subcategory
   has finite limits. So (c) makes sense. This needs `(a)` and `(b)` for one class only.
2. The last sentence calls the localization functor `L₀` complementary to `L₁`. Here `L₀` and `L₁`
   are regarded as functors `C ⟶ C`, as in HTT, §5.2.7, and `C₀`, `C₁` are their essential images.
   The clause says what this means for two localization functors `C ⟶ C`: both are left exact,
   every `L₁ (L₀ x)` is final, and together they detect equivalences.

The other clauses are additions that check the definition.
3. The conditions do not depend on the choice of the left adjoints.
4. For a functor out of a quasicategory with finite limits, left exactness in (c) agrees with the
   notion of HTT, §5.3.2, which is defined with left fibrations. -/
@[expose] public def HASpec.recollement : Prop :=
  let LeftExact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F)
  let Reflection {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
      (L : C ⟶ (fullSubcategory C P : SSet.{u})) : Prop :=
    IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι
  let Conditions {C : SSet.{u}} (P₀ P₁ : ObjectProperty C.HomotopyCategory)
      (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})) :
      Prop :=
    (LeftExact L₀ ∧ LeftExact L₁) ∧
    (∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x)) ∧
    ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f
  let Recollement (C : SSet.{u}) (P₀ P₁ : ObjectProperty C.HomotopyCategory) : Prop :=
    AdmitsFiniteLimits C ∧
    (P₀.IsClosedUnderIsomorphisms ∧ P₁.IsClosedUnderIsomorphisms) ∧
    ∃ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
      (Reflection P₀ L₀ ∧ Reflection P₁ L₁) ∧ Conditions P₀ P₁ L₀ L₁
  ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteLimits C →
    (∀ P : ObjectProperty C.HomotopyCategory, P.IsClosedUnderIsomorphisms →
      (∃ L, Reflection P L) →
      (∀ (K : SSet.{u}) (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C), IsLimitDiagram c →
        SSet.Subcomplex.range (simplicialJoinInr Δ[0] K ≫ c) ≤ fullSubcategory C P →
          SSet.Subcomplex.range c ≤ fullSubcategory C P) ∧
      AdmitsFiniteLimits (fullSubcategory C P : SSet.{u})) ∧
    (∀ L₀ L₁ : C ⟶ C, IsLocalizationEndofunctor L₀ → IsLocalizationEndofunctor L₁ →
      (Recollement C (essentialImageProperty L₀) (essentialImageProperty L₁) ↔
        (LeftExact L₀ ∧ LeftExact L₁) ∧
        (∀ x : C _⦋0⦌, IsFinal C ((L₀ ≫ L₁).app (op ⦋0⦌) x)) ∧
        ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
          IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f)) ∧
    (∀ P₀ P₁ : ObjectProperty C.HomotopyCategory, Recollement C P₀ P₁ →
      ∀ L₀ L₁, Reflection P₀ L₀ → Reflection P₁ L₁ → Conditions P₀ P₁ L₀ L₁) ∧
    ∀ (D : SSet.{u}) [D.Quasicategory] (F : C ⟶ D), LeftExact F ↔ IsLeftExact F
