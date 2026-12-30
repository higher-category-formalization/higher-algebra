module

public import HASpec.Ch02.S03.S01.I003
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.NerveMappingSpaceContractible

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (atMostOnePreimage inert)

universe u

namespace HABook

/-- Higher Algebra, Example 2.3.1.3. The nullary arrow lifts for Comm and E₀. For the
trivial ∞-operad it would need a preimage of the ordinary element of ⟨1⟩. -/
theorem unitalOperadExamples : HASpec.unitalOperadExamples.{u} := by
  let f : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1 :=
    ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  refine ⟨?_, ⟨inferInstanceAs atMostOnePreimage.{u}.IsMultiplicative, ?_⟩,
    ⟨inferInstanceAs inert.{u}.IsMultiplicative, ?_⟩⟩
  · intro x y hx hy
    obtain rfl : x = nerveEquiv.symm (FinitePointed.obj 0) := hx
    obtain rfl : y = nerveEquiv.symm (FinitePointed.obj 1) := hy
    exact (isWeaklyContractible_mappingSpaceOver_nerveMap_iff (𝟭 FinitePointed.{u})
      (FinitePointed.obj 0) (FinitePointed.obj 1) f).2 ⟨f, rfl⟩
  · intro x y hx hy
    let V := (nerveEquiv (C := WideSubcategory atMostOnePreimage.{u})).symm
    obtain ⟨⟨a⟩, rfl⟩ := V.surjective x
    obtain ⟨⟨b⟩, rfl⟩ := V.surjective y
    obtain rfl : a = FinitePointed.obj 0 := congrArg (nerveEquiv (C := FinitePointed.{u})) hx
    obtain rfl : b = FinitePointed.obj 1 := congrArg (nerveEquiv (C := FinitePointed.{u})) hy
    have hf : atMostOnePreimage f := fun _ s t _ _ ↦ Subsingleton.elim s t
    exact (isWeaklyContractible_mappingSpaceOver_nerveMap_iff
      (wideSubcategoryInclusion atMostOnePreimage) ⟨FinitePointed.obj 0⟩
      ⟨FinitePointed.obj 1⟩ f).2 ⟨⟨f, hf⟩, rfl⟩
  · intro h
    let a : WideSubcategory inert.{u} := ⟨FinitePointed.obj 0⟩
    let b : WideSubcategory inert.{u} := ⟨FinitePointed.obj 1⟩
    obtain ⟨g, _⟩ := (isWeaklyContractible_mappingSpaceOver_nerveMap_iff
      (wideSubcategoryInclusion inert) a b f).1
      (h ((nerveEquiv (C := WideSubcategory inert.{u})).symm a)
        ((nerveEquiv (C := WideSubcategory inert.{u})).symm b)
        (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
    obtain ⟨x, hx, -⟩ := g.property ⟨0⟩
    rw [show x = none from Subsingleton.elim _ _, g.hom.map_point] at hx
    contradiction

end HABook
