module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary B.3.15 (p. 1499). Pullback along a flat categorical
fibration between ∞-categories preserves categorical equivalences over the base.

Flatness tests the inner horn inclusion of Definition B.3.1 over each 2-simplex
as in Definition B.3.8. The proof on p. 1500 treats the induced map as a
categorical equivalence for arbitrary simplicial sets `A` and `B`. -/
def PullbackEquivalenceAlongFlatCategoricalFibration : Prop :=
  let isFlatFibration {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    IsCategoricalFibration f ∧
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      categoricalEquivalences
        (pullback.map ((horn 2 1).ι ≫ σ) f σ f (horn 2 1).ι (𝟙 X) (𝟙 S)
          (by simp) (by simp))
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D),
    isFlatFibration p →
    ∀ (A B : SSet.{u}) (g : A ⟶ B), categoricalEquivalences g →
      ∀ f : B ⟶ D, categoricalEquivalences
        (pullback.map (g ≫ f) p f p g (𝟙 C) (𝟙 D) (by simp) (by simp))

end HASpec
