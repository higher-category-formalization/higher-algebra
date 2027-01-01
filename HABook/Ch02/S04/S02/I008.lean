module

public import HASpec.Ch02.S04.S02.I008
import HigherAlgebra.Quasicategory.DiscreteCone
-- Identify the specified legs with the library legs through the HTT join alias.
import all HigherToposTheory.Chapter1.SimplicialJoin

open CategoryTheory Opposite SSet HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 2.4.2.8. For a fixed replacement, projection
families and discrete cones give the same test. Keeping the cone point in
the comparison also handles the empty family. -/
public theorem HABook.approximationMonoidCriterion :
    HASpec.approximationMonoidCriterion.{u} := by
  unfold HASpec.approximationMonoidCriterion
  intro leg O E _ _ p f _ _ Y _ i g _ _ _ C _ byLegs byCones span
  have test (M : E ⟶ C) : byLegs M ↔ byCones M := by
    constructor
    · intro h N s hs c hc hl hp
      have src (j : ULift.{u} (Fin N.arity)) :
          stdSimplex.δ 1 ≫ discreteConeLeg j ≫ c = SSet.const s := by
        rw [← Category.assoc, δ_one_discreteConeLeg, hc]
      obtain ⟨d, hd, he, hlim⟩ := h N s hs (fun j ↦ discreteConeLeg j ≫ c)
        fun j ↦ ⟨src j, (Category.assoc _ _ _).trans (hp j), hl j⟩
      have eq : d = c ≫ M := by
        apply (existsUnique_discreteCone (M.app (op ⦋0⦌) s)
          (fun j : ULift.{u} (Fin N.arity) ↦ (discreteConeLeg j ≫ c) ≫ M)
          (fun j ↦ by rw [← Category.assoc, src, SSet.const_comp])).unique
        · exact ⟨hd, he⟩
        · exact ⟨by rw [← Category.assoc, hc, SSet.const_comp], fun j ↦
            (Category.assoc _ _ _).symm⟩
      subst d
      exact hlim
    · intro h N s hs e he
      obtain ⟨c, hc, hl⟩ := (existsUnique_discreteCone s e fun j ↦ (he j).1).exists
      refine ⟨c ≫ M, by rw [← Category.assoc, hc, SSet.const_comp], fun j ↦
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) (hl j)), h N s hs c hc ?_ ?_⟩
      · intro j
        have hj : leg j ≫ c = e j := hl j
        rw [hj]
        exact (he j).2.2
      · intro j
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ f ≫ p) (hl j)).trans (he j).2.1)
  exact ⟨test, congrArg span (funext fun M ↦ propext (test M))⟩
