module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.CocartesianEdges

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.1.2.4 (pp. 330–331). Let `p : C ⟶ Λ³₂` be an inner
fibration such that every vertex `X` in the fiber over `1` admits a
`p`-coCartesian morphism `X → Y` with `Y` in the fiber over `2`. Then there
exists a pullback square `C ↪ C'` over `Λ³₂ ↪ Δ³` where `C'` is a
quasicategory and `C ↪ C'` is a categorical equivalence. -/
def horn32Extension : Prop :=
  ∀ (C : SSet.{u}) (p : C ⟶ (horn 3 (2 : Fin 4) : SSet.{u})) [InnerFibration p],
    (∀ X : C _⦋0⦌,
      (p ≫ (horn 3 (2 : Fin 4)).ι).app (op ⦋0⦌) X = stdSimplex.obj₀Equiv.symm 1 →
      ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = X ∧
        (f ≫ p ≫ (horn 3 (2 : Fin 4)).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          stdSimplex.obj₀Equiv.symm 2 ∧
        IsCocartesianEdge p f) →
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (i : C ⟶ C') (p' : C' ⟶ (Δ[3] : SSet.{u})),
      IsPullback i p p' (horn 3 (2 : Fin 4)).ι ∧ IsCategoricalEquivalence i

end HASpec
