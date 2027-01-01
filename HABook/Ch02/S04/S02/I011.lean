module

public import HASpec.Ch02.S04.S02.I011
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherAlgebra.Operad.ApproximationMonoidComparison
-- Identify the specified cone legs by unfolding the alias for the join isomorphism.
import all HigherToposTheory.Chapter1.SimplicialJoin

open CategoryTheory MonoidalClosed SSet HigherAlgebra HigherAlgebra.Operad
open HigherToposTheory (fullSubcategory)

universe u

/-- Higher Algebra, Proposition 2.4.2.11 (September 2017, p. 295).
Transfer the conditions of a weak approximation to the given factorization
and restrict monoid objects along its two maps. -/
public theorem HABook.monoidsOfWeakApproximation :
    HASpec.monoidsOfWeakApproximation.{u} := by
  unfold HASpec.monoidsOfWeakApproximation
  rintro one leg O E _ _ p f hp ⟨Y, _, j, k, w', hj, hk, h⟩ f₁ hu E' _ i g w hi hg C _ hC
    products span A B
  have hop : IsInfinityOperad p := hp
  obtain ⟨h₁, h₂⟩ :=
    (approximationConditions_iff_of_factorizations p hop.1 w' w hj hi hk hg).2.mp h
  have hi' := hi.categoricalEquivalences
  have he := (FinitePointed.categoricalEquivalences_nerveFiberMap_one_comp_iff p w hi').mp
    hu.categoricalEquivalences
  have hA : A = operadMonoidSubcomplex p C := by
    apply congrArg (fullSubcategory _)
    exact funext fun _ ↦ propext isOperadMonoid_iff_projections.symm
  have hB : B = approximationMonoidSubcomplex i (g ≫ p) C := by
    unfold B
    rw [← w, Category.assoc]
    rfl
  rw [hA, hB, ← w]
  exact ⟨approximationMonoidRestriction i hg h₁ C, approximationMonoidRestriction_ι i hg h₁ C,
    (HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_approximationMonoidRestriction hop hg h₁ h₂ he hi' hC)⟩
