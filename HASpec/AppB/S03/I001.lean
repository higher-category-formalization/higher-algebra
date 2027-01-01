module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition B.3.1 (p. 1494). For a functor to the 2-simplex,
the flatness test used in 3.4.1.4 at the identity simplex agrees with the printed
criterion that the inclusion of the inverse image of the middle horn into `X`
is a categorical equivalence. -/
def FlatOverTwoSimplexCriterion : Prop :=
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ Δ[2]),
    let σ := 𝟙 (Δ[2] : SSet.{u})
    let isFlat : Prop :=
      categoricalEquivalences
        (pullback.map ((horn 2 1).ι ≫ σ) p σ p (horn 2 1).ι (𝟙 X) (𝟙 _)
          (by simp) (by simp))
    isFlat ↔ categoricalEquivalences (pullback.fst p (horn 2 1).ι)

end HASpec
