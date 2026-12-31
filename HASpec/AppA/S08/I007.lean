module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter5.FactorizationHelpers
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

/-- Higher Algebra, Proposition A.8.7 (p. 1445), with Definition A.8.6. Let `p : M ⟶ Δ[1]` be a left
exact correspondence, and let `C` be the quasicategory of sections of `p`. Let `C₀` consist of the
sections `s` such that `s 1` is a final object of `M₁`. Let `C₁` consist of the sections which are
`p`-Cartesian edges of `M`. Then `C` is a recollement of `C₀` and `C₁`.

`LeftExactCorrespondence p` lists the conditions of Definition A.8.6 for a map `p : M ⟶ Δ[1]` from
a quasicategory with fibers `M₀` and `M₁`. (i) `M₀` and `M₁` have finite limits. (ii) `p` is a
Cartesian fibration. (iii) The functor `g : M₁ ⟶ M₀` determined by `p` is left exact. `Associated
p g` says that `p` determines `g`. There is a map `M₁ × Δ[1] ⟶ M` over `Δ[1]` which is `g` over 0
and the inclusion over 1, and whose edges `g y ⟶ y` are `p`-Cartesian. This is HTT, Definition
5.2.1.1. Such a `g` exists and is unique up to equivalence, so (iii) asks for one left exact `g`.

`Recollement C P₀ P₁` lists the conditions of A.8.1 for the full subcategories `C₀`, `C₁` on the
classes `P₀`, `P₁` of objects of `C`.
In particular `C` has finite limits. -/
@[expose] public def HASpec.recollementOfCorrespondence : Prop :=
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
  ∀ (M : SSet.{u}) [M.Quasicategory] (p : M ⟶ (Δ[1] : SSet.{u})), LeftExactCorrespondence p →
    (correspondenceSections p).Quasicategory ∧
      Recollement (correspondenceSections p) (FinalAtOne p) (CartesianSection p)
