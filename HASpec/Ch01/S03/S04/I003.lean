module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory HigherToposTheory MonoidalClosed
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Example 1.3.4.3. Let `C` be an ∞-category and let `C₀ = fullSubcategory C P` be
a full subcategory whose inclusion into `C` admits a left adjoint `L` (`IsQuasicategoryLeftAdjoint`,
HTT Definition 5.2.2.1). Let `W` be the collection of morphisms `α` in `C` such that `L(α)` is an
equivalence in `C₀`.
* The left adjoint `L` exhibits `C₀` as the ∞-category obtained from `C` by inverting `W` in the
  sense of Definition 1.3.4.1 (`Inverts`).
* For every ∞-category `D` and functor `f : C ⟶ D` exhibiting `D` as obtained from `C` by
  inverting `W`, the composite `C₀ ↪ C ⟶ D` is an equivalence of ∞-categories. -/
def localizationInvertsMorphisms : Prop :=
  let Inverts {C D : SSet.{u}} (W : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : C ⟶ D) : Prop :=
    ∀ (E : SSet.{u}) [E.Quasicategory],
      SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
      ∀ F : C ⟶ E,
        (SSet.mapHomotopyCategory ((pre f).app E)).essImage
          (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C E F)) ↔
        ∀ w ∈ W, IsEquivalenceEdge (w ≫ F)
  ∀ (C : SSet.{u}) [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (L : C ⟶ (fullSubcategory C P : SSet.{u})),
    IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι →
      let W : Set ((Δ[1] : SSet.{u}) ⟶ C) := {α | IsEquivalenceEdge (α ≫ L)}
      Inverts W L ∧
      ∀ (D : SSet.{u}) [D.Quasicategory] (f : C ⟶ D), Inverts W f →
        SSet.categoricalEquivalences ((fullSubcategory C P).ι ≫ f)

end HASpec
