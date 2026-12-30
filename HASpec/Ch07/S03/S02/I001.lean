module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.AdjunctionUnit

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.3.2.1 (September 2017, p. 1287). Given a commutative diagram
`G : D ⟶ C` over `E` where `q : C ⟶ E` and `p : D ⟶ E` are categorical fibrations between
∞-categories, the following are equivalent:
(1) `G` admits a left adjoint `F` whose unit transformation `u : 𝟙 C ⟶ F ≫ G` carries every
    object `c ∈ C` to an equivalence `q(u_c)` in `E`;
(2) there exist `F : C ⟶ D` and a unit transformation `u : 𝟙 C ⟶ F ≫ G` exhibiting `F` as a
    left adjoint to `G` such that `q(u)` is the identity natural transformation on `q`
    (in particular, `F ≫ p = q`).

A unit transformation exhibiting `F ⊣ G` is an `AdjunctionUnitTransformation F G` satisfying
`u.IsUnit` (HTT Proposition 5.2.2.8). -/
def relativeAdjointEquivalence : Prop :=
  ∀ (C D E : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) (G : D ⟶ C),
    IsCategoricalFibration q → IsCategoricalFibration p → G ≫ q = p →
    ((∃ (F : C ⟶ D) (u : AdjunctionUnitTransformation F G),
        u.IsUnit ∧ ∀ c : C _⦋0⦌, IsIso (HomotopyCategory.homMk ((u.component c).map q))) ↔
      ∃ (F : C ⟶ D) (u : AdjunctionUnitTransformation F G),
        u.IsUnit ∧ u.h ≫ q = fst C Δ[1] ≫ q ∧ F ≫ p = q)

end HASpec
