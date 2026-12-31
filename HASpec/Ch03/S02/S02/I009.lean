module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.2.2.9 (pp. 362–363). Let `p : C ⟶ D` be a categorical
fibration of ∞-categories and `E`, `K` arbitrary simplicial sets. Fix a diagram
`f : K × E ⟶ C` and an extension `b : K◁ × E ⟶ D` of its projection, where
`K◁` denotes the left cone on `K`. Suppose that at each vertex of `E` the
restricted diagram admits a `p`-limit cone over the prescribed base cone.

1. There is a compatible extension of `f` whose restrictions at all vertices
   of `E` are `p`-limit cones.
2. For every compatible extension, this pointwise limit property is equivalent to
   its adjoint cone in `Fun(E,C)` being a limit relative to postcomposition with `p`.

The symmetry exchanges the two factors before currying because the internal hom
adjunction in Lean tensors its argument on the left. -/
def relativeLimitsInFunctorCategories : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D),
    IsCategoricalFibration p →
    ∀ (E K : SSet.{u}) (f : K ⊗ E ⟶ C) (b : simplicialLeftCone K ⊗ E ⟶ D),
      let i := simplicialLeftConeDiagram.app K
      let atVertex (X : SSet.{u}) (e : E _⦋0⦌) : X ⟶ X ⊗ E := lift (𝟙 X) (SSet.const e)
      let compatible (g : simplicialLeftCone K ⊗ E ⟶ C) : Prop :=
        (i ▷ E) ≫ g = f ∧ g ≫ p = b
      let pointwise (g : simplicialLeftCone K ⊗ E ⟶ C) : Prop :=
        ∀ e : E _⦋0⦌, IsRelativeLimitDiagram p (atVertex (simplicialLeftCone K) e ≫ g)
      f ≫ p = (i ▷ E) ≫ b →
      (∀ e : E _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
        i ≫ c = atVertex K e ≫ f ∧ c ≫ p = atVertex (simplicialLeftCone K) e ≫ b ∧
          IsRelativeLimitDiagram p c) →
      (∃ g : simplicialLeftCone K ⊗ E ⟶ C, compatible g ∧ pointwise g) ∧
        ∀ g : simplicialLeftCone K ⊗ E ⟶ C, compatible g →
          (pointwise g ↔ IsRelativeLimitDiagram ((ihom E).map p)
            (curry ((β_ E (simplicialLeftCone K)).hom ≫ g)))

end HASpec
