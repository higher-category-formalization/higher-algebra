module

public import HigherToposTheory.Chapter5.KanEnrichedProducts

/-!
# Maps of simplicial sets that are bijective in each degree

A map of simplicial sets that is bijective in each degree is an isomorphism (`isIso_of_bijective`),
so it can be used to compare weak equivalences (`weakEquivalence_of_bijective`).
-/

public section

open CategoryTheory HigherToposTheory

universe v

namespace HigherAlgebra

/-- A map of simplicial sets that is bijective in each degree is an isomorphism. -/
theorem isIso_of_bijective {A B : SSet.{v}} (f : A ⟶ B)
    (h : ∀ n, Function.Bijective (f.app n)) : IsIso f :=
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) := (isIso_iff_bijective _).2 (h n)
  NatIso.isIso_of_isIso_app f

/-- A map is a weak equivalence if it is related to one by maps that are bijective in each
degree. -/
theorem weakEquivalence_of_bijective {A B A' B' : SSet.{v}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf' : simplicialGeometricWeakEquivalences f') (a : A ⟶ A') (b : B ⟶ B')
    (ha : ∀ n, Function.Bijective (a.app n)) (hb : ∀ n, Function.Bijective (b.app n))
    (w : a ≫ f' = f ≫ b) : simplicialGeometricWeakEquivalences f :=
  have := isIso_of_bijective a ha
  have := isIso_of_bijective b hb
  (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso a) (asIso b) w)).2 hf'

end HigherAlgebra
