module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.AdjunctionUnit

@[expose] public section

open CategoryTheory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 7.3.2.2 (September 2017, pp. 1289–1290).
For a functor `G` over `E` between categorical fibrations, use condition (2) of
Proposition 7.3.2.1 to express admission of a left adjoint relative to `E`:
the left adjoint lies over `E` and its unit projects to the identity transformation
of `q`. Equivalently, as in condition (1), some adjunction has unit components
that project to equivalences in `E`. The two witnesses may differ. -/
def RelativeLeftAdjointCriterion : Prop :=
  ∀ (C D E : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) (G : D ⟶ C),
    IsCategoricalFibration q → IsCategoricalFibration p → G ≫ q = p →
    let admitsRelativeLeftAdjoint :=
      ∃ (F : C ⟶ D) (η : AdjunctionUnitTransformation F G),
        η.IsUnit ∧ η.h ≫ q = fst C Δ[1] ≫ q ∧ F ≫ p = q
    admitsRelativeLeftAdjoint ↔
      ∃ (F : C ⟶ D) (η : AdjunctionUnitTransformation F G),
        η.IsUnit ∧ ∀ c : C _⦋0⦌, IsIso (HomotopyCategory.homMk ((η.component c).map q))

end HASpec
