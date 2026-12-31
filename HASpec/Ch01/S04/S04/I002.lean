module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsStableQuasicategory IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.4.2 (p. 155). A stable quasicategory `C` is
presentable if and only if:
(1) `C` admits small coproducts;
(2) the homotopy category `hC` is locally small;
(3) there exists a small regular cardinal `κ` and a `κ`-compact generator
    `X ∈ C`.

Following the definition on p. 155, an object `X ∈ C` generates `C` if
`Hom_{hC}(X, Y) ≃ *` (equivalently `π₀ Map_C(X, Y) ≃ *`) implies that `Y` is
a zero object of `C`. -/
@[expose] public def HASpec.presentableStableCriterion : Prop :=
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsStableQuasicategory C →
    let AdmitsSmallCoproducts : Prop :=
      ∀ (I : Type u) (p : nerve (Discrete (ULift.{u + 1} I)) ⟶ C),
        ∃ c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ C,
          simplicialRightConeDiagram.app _ ≫ c = p ∧ IsColimitDiagram c
    let LocallySmallHomotopyCategory : Prop :=
      ∀ x y : C.HomotopyCategory, Small.{u} (x ⟶ y)
    let Generates (X : C _⦋0⦌) : Prop :=
      ∀ Y : C _⦋0⦌, Nonempty (Unique (HomotopyCategory.mk X ⟶ HomotopyCategory.mk Y)) →
        IsZero C Y
    IsPresentableQuasicategory.{u, u + 1} C ↔
      AdmitsSmallCoproducts ∧
      LocallySmallHomotopyCategory ∧
      ∃ (κ : Cardinal.{u}), κ.IsRegular ∧
        ∃ X : C _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ X ∧ Generates X
