module

public import HASpec.Ch04.S02.S04.I001

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.FreeLeftModules
open scoped Simplicial

universe u

namespace HASpec

namespace FreeLeftModules

noncomputable section

/-- An algebra `A ∈ Alg(C)` in a coCartesian fibration of ∞-operads `q : O ⟶ LM⊗` has its unit
map `1_C → A` an equivalence in `C = O_a` if and only if the edge `A(unitMorAssoc)` in `O` over
the unique active morphism `⟨0⟩ → ⟨1⟩` is `q`-coCartesian. -/
def IsUnitEquivalenceAlgebra {O : SSet.{u}} (q : O ⟶ LM.{u})
    (A : (AlgC q : SSet.{u}) _⦋0⦌) : Prop :=
  IsCocartesianEdge q (nerveEdge unitMorAssoc ≫ overMap ((AlgC q).ι.app (op ⦋0⦌) A))

end

end FreeLeftModules

/-- Higher Algebra, Proposition 4.2.4.9 (p. 532). Let `C⊗` be a monoidal ∞-category and `M` an
∞-category left-tensored over `C⊗`, encoded by a coCartesian fibration of ∞-operads
`q : O ⟶ LM⊗`. Let `A ∈ Alg(C)` be an algebra object whose unit map `1_C → A` is an equivalence
in `C` (equivalently, `A(⟨0⟩ → ⟨1⟩)` is a `q`-coCartesian edge in `O`). Then the forgetful
functor `G : LMod_A(M) ⟶ M` is an equivalence of ∞-categories. -/
def modulesOverTrivialAlgebra : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LM.{u}),
    isOperadCocartesianFibration lmMap q →
    ∀ (A : (AlgC q : SSet.{u}) _⦋0⦌),
      IsUnitEquivalenceAlgebra q A →
      IsCategoricalEquivalence (forgetToFiberMA q A)

end HASpec
