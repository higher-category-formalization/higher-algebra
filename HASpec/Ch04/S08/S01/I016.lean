module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter6.SlicePresentability

open HigherToposTheory (IsPresentableQuasicategory)
open HigherToposTheory.AdjointFunctorCategories (FunRight)

universe u

/-- [Higher Algebra, Lemma 4.8.1.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=713).
For presentable ∞-categories `C` and `D`, the ∞-category of right adjoints from
`Cᵒᵖ` to `D` is presentable. Following the notation on p. 13, `FunRight` is the
full subcategory of functors admitting left adjoints. -/
@[expose] public def HASpec.presentableRightAdjointsFromOpposite : Prop :=
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory],
    IsPresentableQuasicategory.{u, u + 1} C →
    IsPresentableQuasicategory.{u, u + 1} D →
      IsPresentableQuasicategory.{u, u + 1} (FunRight C.op D : SSet.{u + 1})
