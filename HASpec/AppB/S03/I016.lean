module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary B.3.16 (p. 1500). The composite of two flat categorical
fibrations between ∞-categories is a flat categorical fibration. Definitions B.3.1 and
B.3.8 test flatness by pulling back the middle horn inclusion over every 2-simplex. -/
def FlatCategoricalFibrationComp : Prop :=
  let isFlatFibration {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    IsCategoricalFibration f ∧
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      categoricalEquivalences
        (pullback.map ((horn 2 1).ι ≫ σ) f σ f (horn 2 1).ι (𝟙 X) (𝟙 S)
          (by simp) (by simp))
  ∀ (C D E : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (f : C ⟶ D) (g : D ⟶ E),
    isFlatFibration f → isFlatFibration g → isFlatFibration (f ≫ g)

end HASpec
