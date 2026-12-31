module

public import HASpec.Ch04.S07.S03.I005

@[expose] public section

open CategoryTheory SSet
open HigherToposTheory (IsColimitDiagram IsEquivalenceEdge IsQuasicategoryLeftAdjoint
  simplexCategoryNerve simplicialJoinInl simplicialRightCone)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 4.7.3.7 (p. 685). In the setting of Theorem 4.7.3.5, let
`G : D ⟶ C` have left adjoint `F`. The following conditions are equivalent.

* `G` is conservative, and every `G`-split simplicial object of `D` has a colimit
  which `G` preserves.
* Every `G`-split simplicial object of `D` has a colimit. For every cocone on such
  an object, the cocone is colimiting if and only if its image under `G` is colimiting.

As in `barrBeckLurie`, `V` is `G`-split when `V ≫ G` extends along the inclusion
of `N(Δ)ᵒᵖ` into `N(Δ₋∞)ᵒᵖ`. An arbitrary augmentation of `V` is a right cone
restricting to `V`, with no splitting requirement on that cone. -/
def barrBeckSplitColimitCriterion : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (F : C ⟶ D),
    IsQuasicategoryLeftAdjoint F G →
      let K := (simplexCategoryNerve.{u}).op
      let incl := simplicialJoinInl K (Δ[0] : SSet.{u})
      let IsSplitByG (V : K ⟶ D) : Prop :=
        ∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl.{u} ≫ W = V ≫ G
      let HasColimit (V : K ⟶ D) : Prop :=
        ∃ q : simplicialRightCone K ⟶ D, incl ≫ q = V ∧ IsColimitDiagram q
      ((∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ G)) ∧
        ∀ V : K ⟶ D, IsSplitByG V → HasColimit V ∧
          ∀ q : simplicialRightCone K ⟶ D, incl ≫ q = V →
            IsColimitDiagram q → IsColimitDiagram (q ≫ G)) ↔
      ∀ V : K ⟶ D, IsSplitByG V → HasColimit V ∧
        ∀ q : simplicialRightCone K ⟶ D, incl ≫ q = V →
          (IsColimitDiagram q ↔ IsColimitDiagram (q ≫ G))

end HASpec
