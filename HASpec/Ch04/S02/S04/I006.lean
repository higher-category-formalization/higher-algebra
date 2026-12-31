module

public import HASpec.Ch04.S02.S04.I001
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (opEdge quasicategory_op)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpaceMap rightMappingSpacePostcompose)
open HASpec.FreeLeftModules
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.2.4.6 (p. 531). Fix an algebra A and an edge λ from M₀
to the underlying object of M exhibiting M as the free left A-module on M₀. For every
left A-module N, forgetting the action and composing with λ induces a homotopy
equivalence from the space of A-linear maps M → N to the space of maps M₀ → N.

As in Proposition 4.2.4.2, we use right mapping spaces in the opposite categories,
so precomposition with λ is postcomposition with its opposite. Here both modules
lie in the same fiber over A. -/
def freeLeftModuleMappingSpace : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LM.{u})
    (hq : isOperadCocartesianFibration lmMap q)
    (A : (AlgC q : SSet.{u}) _⦋0⦌) (M : (LModOfAlg q A) _⦋0⦌)
    (M₀ : (fiberM q) _⦋0⦌)
    (lam : (fiberM q).Edge M₀ ((forgetToFiberMA q A).app (op ⦋0⦌) M)),
    letI : (fiberM q).Quasicategory := quasicategory_fiberM hq.1
    letI : (fiberM q).op.Quasicategory := quasicategory_op
    IsFreeLeftModuleOfAlg q A M M₀ lam →
    ∀ N : (LModOfAlg q A) _⦋0⦌,
      HasSimplicialHomotopyInverse
        (rightMappingSpaceMap (opFunctor.map (forgetToFiberMA q A))
            (opObjEquiv.symm N) (opObjEquiv.symm M) ≫
          rightMappingSpacePostcompose
            (opObjEquiv.symm ((forgetToFiberMA q A).app (op ⦋0⦌) N)) (opEdge lam))

end HASpec
