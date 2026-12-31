module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.Localizations
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsLocalizationMorphism IsReflectiveSubcategory)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.2.4.13 (p. 215). Let `p : C ⟶ D` be an inner fibration of
∞-categories, let `Q` be a collection of objects of `D` defining the full subcategory
`D' = fullSubcategory D Q ⊆ D`, and let `P` be the inverse image of `Q` under `p`, defining the
full subcategory `C' = fullSubcategory C P = D' ×_D C ⊆ C`.

Assume:
* (i) The inclusion `D' ⊆ D` admits a left adjoint (`IsReflectiveSubcategory Q`).
* (ii) For every vertex `c` of `C` and every edge `g : Δ¹ ⟶ D` with source `p c` that exhibits its
  target as a `D'`-localization of `p c` (`IsLocalizationMorphism Q g`), there exists a
  `p`-coCartesian lift `f : Δ¹ ⟶ C` of `g` with source `c`.

Then:
* (1) An edge `f : Δ¹ ⟶ C` exhibits its target as a `C'`-localization of its source
  (`IsLocalizationMorphism P f`) if and only if `f ≫ p` exhibits its target as a `D'`-localization
  of its source (`IsLocalizationMorphism Q (f ≫ p)`) and `f` is `p`-coCartesian.
* (2) The inclusion `C' ⊆ C` admits a left adjoint (`IsReflectiveSubcategory P`). -/
def innerFibrationReflectivePullback : Prop :=
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (Q : ObjectProperty D.HomotopyCategory),
    let P : ObjectProperty C.HomotopyCategory :=
      fun c ↦ Q (HomotopyCategory.mk (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv c)))
    IsReflectiveSubcategory Q →
    (∀ (c : C _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ D),
      g.app (op ⦋0⦌) (vertex 0) = p.app (op ⦋0⦌) c →
      IsLocalizationMorphism Q g →
        ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
          f.app (op ⦋0⦌) (vertex 0) = c ∧ f ≫ p = g ∧ IsCocartesianEdge p f) →
    (∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsLocalizationMorphism P f ↔ IsLocalizationMorphism Q (f ≫ p) ∧ IsCocartesianEdge p f) ∧
    IsReflectiveSubcategory P

end HASpec
