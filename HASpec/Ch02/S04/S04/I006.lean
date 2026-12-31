module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.4.4.6, p. 307. For a map of quasicategories to the n-simplex,
assume that each object over i − 1 has a cocartesian edge to an object over i. For 0 < i < n,
the inclusion of the inverse image of the i-th horn is a categorical equivalence. The hypothesis
requires lifts over this one edge only. The pullback is the strict inverse image. -/
def innerHornPreimageEquivalence : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i.val → i.val < n →
    ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ Δ[n]),
      let over (x : C _⦋0⦌) := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)
      (∀ x, (over x).val = i.val - 1 →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge p e ∧
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
          over (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = i) →
      categoricalEquivalences (pullback.fst p (horn n i).ι)

end HASpec
