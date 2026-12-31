module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter5.AdjunctionUnit

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.3.2.6 (September 2017, p. 1291). Given a commutative diagram
`G : D ⟶ C` over `E` where `q : C ⟶ E` and `p : D ⟶ E` are locally Cartesian categorical
fibrations between ∞-categories, `G` admits a left adjoint relative to `E` (Definition 7.3.2.2)
if and only if:
(1) for every object `e ∈ E`, the induced functor of fibers `G_e : D_e ⟶ C_e` admits a left
    adjoint;
(2) `G` carries locally `p`-Cartesian morphisms in `D` to locally `q`-Cartesian morphisms in `C`. -/
def relativeLeftAdjointCriterion : Prop :=
  ∀ (C D E : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) (G : D ⟶ C),
    IsLocallyCartesianFibration q → IsCategoricalFibration q →
    IsLocallyCartesianFibration p → IsCategoricalFibration p →
    (hGq : G ≫ q = p) →
    ((∃ (F : C ⟶ D) (u : AdjunctionUnitTransformation F G),
        u.IsUnit ∧ u.h ≫ q = fst C Δ[1] ≫ q ∧ F ≫ p = q) ↔
      (∀ e : E _⦋0⦌,
        let DE : SSet.{u} := pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
        let CE : SSet.{u} := pullback q (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
        let Ge : DE ⟶ CE :=
          pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
            (by rw [Category.assoc, hGq, pullback.condition])
        ∃ Fe : CE ⟶ DE, IsQuasicategoryLeftAdjoint Fe Ge) ∧
      ∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsLocallyCartesianEdge p f → IsLocallyCartesianEdge q (f ≫ G))

end HASpec
