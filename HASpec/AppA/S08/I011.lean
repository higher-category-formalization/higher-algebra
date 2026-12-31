module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.IntervalCorrespondence (intervalEdge intervalFace)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open LeanFormalizations.Quasicategories (IsFinal functionSpaceDiagramPoint)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition A.8.11 (p. 1447). Let `C` be a recollement of `C₀` and `C₁`. Then
there are a left exact correspondence `p : M ⟶ Δ[1]` and an equivalence `ψ` from `C` to the
quasicategory of sections of `p`, such that the following holds for `i = 0, 1`. The composite `C ⟶
Mᵢ` of `ψ` with the evaluation at `i` is a localization functor, and `Cᵢ` is the essential image
of its adjoint.

The source says that `C₀` and `C₁` are the essential images of *left* adjoints to `C ⟶ M₀` and `C
⟶ M₁`. This is a slip for *right* adjoints. A localization functor is a functor with a fully
faithful right adjoint, and in A.8.7 the subcategories are the images of the right adjoints. The
printed version fails if `C` has a final object but no initial object, `C₀` consists of the final
objects and `C₁` is `C`. An example is the ordered set of the integers `n ≤ 0`. Suppose that `C ⟶
M₀` has a left adjoint with essential image `C₀`. The functor `C ⟶ M₀` has a fully faithful right
adjoint, so its left adjoint is fully faithful too. Then `M₀` is equivalent to `C₀`, which is
contractible. The left adjoint carries the object of `M₀` to an initial object of `C`, a
contradiction. The statement here uses right adjoints.

The last clause is the form that the source proves. The subcategories `C₀` and `C₁` are the inverse
images under `ψ` of the two subcategories of sections of A.8.7.

`LeftExactCorrespondence p` lists the conditions of Definition A.8.6 for a map `p : M ⟶ Δ[1]` from
a quasicategory with fibers `M₀` and `M₁`. (i) `M₀` and `M₁` have finite limits. (ii) `p` is a
Cartesian fibration. (iii) The functor `g : M₁ ⟶ M₀` determined by `p` is left exact. `Associated
p g` says that `p` determines `g`. There is a map `M₁ × Δ[1] ⟶ M` over `Δ[1]` which is `g` over 0
and the inclusion over 1, and whose edges `g y ⟶ y` are `p`-Cartesian. This is HTT, Definition
5.2.1.1. Such a `g` exists and is unique up to equivalence, so (iii) asks for one left exact `g`.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`. -/
@[expose] public def HASpec.correspondenceOfRecollement : Prop :=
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
  let Associated {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u}))
      (g : correspondenceFiber p 1 ⟶ correspondenceFiber p 0) : Prop :=
    ∃ G : correspondenceFiber p 1 ⊗ (Δ[1] : SSet.{u}) ⟶ M, G ≫ p = snd _ _ ∧
      intervalFace _ 0 ≫ G = g ≫ pullback.fst _ _ ∧ intervalFace _ 1 ≫ G = pullback.fst _ _ ∧
      ∀ y : (correspondenceFiber p 1) _⦋0⦌, IsCartesianEdge p (intervalEdge y ≫ G)
  let LeftExactCorrespondence {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u})) : Prop :=
    (AdmitsFiniteLimits (correspondenceFiber p 0) ∧ AdmitsFiniteLimits (correspondenceFiber p 1)) ∧
    IsCartesianFibration p ∧ ∃ g, Associated p g ∧ LeftExact g
  let edge {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u})) (s : (correspondenceSections p) _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ M :=
    (SSet.functionSpaceVertexEquiv _ M).symm ((pullback.fst ((ihom (Δ[1] : SSet.{u})).map p)
      (functionSpaceDiagramPoint (𝟙 (Δ[1] : SSet.{u})))).app (op ⦋0⦌) s)
  let FinalAtOne {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u})) :
      ObjectProperty (correspondenceSections p).HomotopyCategory := fun X ↦
    IsFinal (correspondenceFiber p 1) ((correspondenceEvaluation p 1).app (op ⦋0⦌) (objEquiv X))
  let CartesianSection {M : SSet.{u}} (p : M ⟶ (Δ[1] : SSet.{u})) :
      ObjectProperty (correspondenceSections p).HomotopyCategory := fun X ↦
    IsCartesianEdge p (edge p (objEquiv X))
  ∀ (C : SSet.{u}) [C.Quasicategory] (P₀ P₁ : ObjectProperty C.HomotopyCategory),
    Recollement C P₀ P₁ →
    ∃ (M : SSet.{u}) (_ : M.Quasicategory) (p : M ⟶ (Δ[1] : SSet.{u}))
      (ψ : C ⟶ correspondenceSections p),
      LeftExactCorrespondence p ∧ SSet.categoricalEquivalences ψ ∧
      (∃ j : correspondenceFiber p 0 ⟶ C,
        IsQuasicategoryLeftAdjoint (ψ ≫ correspondenceEvaluation p 0) j ∧
        SimplicialMap.IsFullyFaithful j ∧ P₀ = essentialImageProperty j) ∧
      (∃ j : correspondenceFiber p 1 ⟶ C,
        IsQuasicategoryLeftAdjoint (ψ ≫ correspondenceEvaluation p 1) j ∧
        SimplicialMap.IsFullyFaithful j ∧ P₁ = essentialImageProperty j) ∧
      ∀ x : C _⦋0⦌, (P₀ (mk x) ↔ FinalAtOne p (mk (ψ.app (op ⦋0⦌) x))) ∧
        (P₁ (mk x) ↔ CartesianSection p (mk (ψ.app (op ⦋0⦌) x)))
