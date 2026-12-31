module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory HigherToposTheory MonoidalClosed
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 1.3.4.1. Let `C` be an ∞-category and let `W` be a collection of
morphisms in `C`, written as maps `Δ[1] ⟶ C`. A morphism `f : C ⟶ D` of ∞-categories exhibits `D`
as the ∞-category obtained from `C` by inverting `W` (`Inverts W f`) if, for every ∞-category `E`,
precomposition with `f` from `Fun(D, E)` to `Fun(C, E)` is fully faithful and its essential image
consists of the functors `F : C ⟶ E` that send every morphism in `W` to an equivalence in `E`.

Here `Fun(C, E)` is the internal hom `(ihom C).obj E`, precomposition is `(pre f).app E`, fully
faithful is `SimplicialMap.IsFullyFaithful`, an equivalence in `E` is `IsEquivalenceEdge`, and
homotopic functors are `AreHomotopic`.

The claim asserts the uniqueness stated in the definition: if `f₁ : C ⟶ D₁` and `f₂ : C ⟶ D₂` both
exhibit their targets as obtained from `C` by inverting `W`, then there is a functor `g : D₁ ⟶ D₂`
with `f₁ ≫ g` homotopic to `f₂`, every such functor is an equivalence of ∞-categories, and any two
such functors are homotopic.

The second paragraph of the definition is the notation `C[W⁻¹] = N(C)[W⁻¹]` when `C` is an
ordinary category; its nerve is an ∞-category and is covered by the same predicate. -/
def invertingMorphisms : Prop :=
  let Inverts {C D : SSet.{u}} (W : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : C ⟶ D) : Prop :=
    ∀ (E : SSet.{u}) [E.Quasicategory],
      SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
      ∀ F : C ⟶ E,
        (SSet.mapHomotopyCategory ((pre f).app E)).essImage
          (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C E F)) ↔
        ∀ w ∈ W, IsEquivalenceEdge (w ≫ F)
  ∀ (C : SSet.{u}) [C.Quasicategory] (W : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (D₁ D₂ : SSet.{u}) [D₁.Quasicategory] [D₂.Quasicategory]
    (f₁ : C ⟶ D₁) (f₂ : C ⟶ D₂),
    Inverts W f₁ → Inverts W f₂ →
      (∃ g : D₁ ⟶ D₂, AreHomotopic (f₁ ≫ g) f₂) ∧
      (∀ g : D₁ ⟶ D₂, AreHomotopic (f₁ ≫ g) f₂ → SSet.categoricalEquivalences g) ∧
      ∀ g g' : D₁ ⟶ D₂, AreHomotopic (f₁ ≫ g) f₂ → AreHomotopic (f₁ ≫ g') f₂ →
        AreHomotopic g g'

end HASpec
