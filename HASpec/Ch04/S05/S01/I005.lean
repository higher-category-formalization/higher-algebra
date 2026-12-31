module

public import HASpec.Ch04.S05.S01.I003
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.5.1.5 (Sept 2017, p. 593). Let `p : C⊗ ⟶ N(Fin∗)` be an
∞-operad and let `A ∈ CAlg(C)`, identified with its image under the forgetful functor
`CAlg(C) ⟶ Alg(C) ⟶ Alg^{A∞}(C)`. Then the functor `Θ` of Construction 4.5.1.3 induces a
categorical equivalence of ∞-categories `Mod_A(C) ⟶ LMod^{A∞}_A(C)`. -/
def commModulesFiberEquivAInfLeftModules : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    Ch04S05S01.isInfinityOperad C p →
      ∀ A : (Ch04S05S01.commAlgebras p : SSet.{u}) _⦋0⦌,
        IsCategoricalEquivalence (Ch04S05S01.commModToLModAInfOver p A)

end HASpec
