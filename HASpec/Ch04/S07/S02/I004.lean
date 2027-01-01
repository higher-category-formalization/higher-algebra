module

public import HASpec.Ch04.S07.S03.I005

open CategoryTheory SSet HigherToposTheory HASpec.BarrBeck
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 4.7.2.4 (September 2017, p. 678).
A functor takes a split simplicial object to a split one. The original
diagram admits a colimit, and every colimit diagram extending it is
preserved. The splitting uses the least endpoint as in 4.7.2.1–2. -/
@[expose] public def HASpec.splitSimplicialRealizations : Prop :=
  let K := (simplexCategoryNerve.{u}).op
  let split {X : SSet.{u}} (V : K ⟶ X) : Prop :=
    ∃ W : negInfIndex.{u} ⟶ X, negInfOrdinaryIncl ≫ W = V
  let incl := simplicialJoinInl K (Δ[0] : SSet.{u})
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (V : K ⟶ C),
    split V →
      split (V ≫ F) ∧
      (∃ q : simplicialRightCone K ⟶ C, incl ≫ q = V ∧ IsColimitDiagram q) ∧
      ∀ q : simplicialRightCone K ⟶ C, incl ≫ q = V →
        IsColimitDiagram q → IsColimitDiagram (q ≫ F)
