module

public import HASpec.AppB.S02.I011
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

@[expose] public section

open CategoryTheory
open HigherToposTheory (simplicialLeftCone)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u w

namespace HASpec

open PatternFibrations

/-- Higher Algebra, Lemma B.2.3 (September 2017, p. 1482). In a pushout square
over a categorical pattern, if both vertical maps are cofibrations and the
top map is a pattern equivalence, then so is the bottom map.

Cofibrations are underlying monomorphisms as in B.0.20 (C). Definition B.2.1
tests precomposition on sharp mapping spaces into every pattern-fibered object.
These mapping spaces are Kan complexes by Proposition B.1.14. -/
def PatternEquivalencePushout : Prop :=
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (A : Type w) (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    IsPattern S MS T K p →
    let equiv {X Y : (OverPattern MS).FullSubcategory} (g : X ⟶ Y) : Prop :=
      ∀ Z : (OverPattern MS).FullSubcategory, IsFibered MS T p Z.obj →
        HasSimplicialHomotopyInverse (sharpMapOverPrecomp g.hom Z.obj)
    ∀ (X Y X' Y' : (OverPattern MS).FullSubcategory)
      (f : X ⟶ Y) (i : X ⟶ X') (j : Y ⟶ Y') (f' : X' ⟶ Y'),
      IsPushout f i j f' → Mono i.hom.left.hom → Mono j.hom.left.hom →
      equiv f → equiv f'

end HASpec
