module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition A.8.14 (pp. 1450–1451). Let `F : C ⟶ C'` be a functor with the
following properties. (1) `C` is a recollement of `C₀` and `C₁`, and `C'` is a recollement of
`C₀'` and `C₁'`. (2) `F` restricts to equivalences `F₀ : C₀ ⟶ C₀'` and `F₁ : C₁ ⟶ C₁'`. (3)
`F` is left exact. (4) If an edge `α : x ⟶ y` with `x` in `C₁` exhibits `y` as a
`C₀`-localization of `x`, then `F α` exhibits `F y` as a `C₀'`-localization of `F x`. Then `F`
is an equivalence. The edges in (4) are those of HTT, Definition 5.2.7.6.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. It contains the assumptions of the source on finite limits and
on left adjoints of the inclusions. -/
@[expose] public def HASpec.recollementEquivalence : Prop :=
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
  ∀ (C C' : SSet.{u}) [C.Quasicategory] [C'.Quasicategory]
    (P₀ P₁ : ObjectProperty C.HomotopyCategory) (P₀' P₁' : ObjectProperty C'.HomotopyCategory)
    (F : C ⟶ C'),
    Recollement C P₀ P₁ → Recollement C' P₀' P₁' →
    (∃ F₀ : (fullSubcategory C P₀ : SSet.{u}) ⟶ (fullSubcategory C' P₀' : SSet.{u}),
      F₀ ≫ (fullSubcategory C' P₀').ι = (fullSubcategory C P₀).ι ≫ F ∧
        SSet.categoricalEquivalences F₀) →
    (∃ F₁ : (fullSubcategory C P₁ : SSet.{u}) ⟶ (fullSubcategory C' P₁' : SSet.{u}),
      F₁ ≫ (fullSubcategory C' P₁').ι = (fullSubcategory C P₁).ι ≫ F ∧
        SSet.categoricalEquivalences F₁) →
    LeftExact F →
    (∀ α : (Δ[1] : SSet.{u}) ⟶ C, P₁ (mk (edgeSource α)) → IsLocalizationMorphism P₀ α →
      IsLocalizationMorphism P₀' (α ≫ F)) →
    SSet.categoricalEquivalences F
