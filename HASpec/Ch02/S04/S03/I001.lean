module

public import HigherAlgebra.Operad.CoproductDiagrams

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra
open HigherAlgebra.Operad.CoproductDiagrams

universe u

namespace HASpec

/-- Higher Algebra, Construction 2.4.3.1 (p. 297). The projection from Γ∗ forgets
a chosen non-basepoint, which morphisms must preserve. For any simplicial set
of values, the canonical bijection is natural in the parameter over the base
and in the values. -/
def coproductDiagramConstruction : Prop :=
  ∃ e : ∀ (C : SSet.{u}) (K : Over FinitePointed.nerve.{u}),
      (K ⟶ family C) ≃ (pullback K.hom (nerveMap FinitePointed.ChosenInput.projection) ⟶ C),
    (∀ C K, e C K = classify K.hom C) ∧
    (∀ (C : SSet.{u}) {K L : Over FinitePointed.nerve.{u}} (i : K ⟶ L) (F : L ⟶ family C),
      e C K (i ≫ F) = restrict (k := K.hom) (l := L.hom) i ≫ e C L F) ∧
    (∀ {C D : SSet.{u}} (K : Over FinitePointed.nerve.{u}) (F : K ⟶ family C) (q : C ⟶ D),
      e D K (F ≫ Operad.CoproductDiagrams.map q) = e C K F ≫ q)

end HASpec
