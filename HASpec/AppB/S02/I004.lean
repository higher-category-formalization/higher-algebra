module

public import HASpec.AppB.S02.I011
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open HigherToposTheory (MarkedSSetOver baseChangeMap simplicialLeftCone)
open HigherToposTheory.MarkedSSet (sharp sharpMapOverPrecomp)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u w

namespace HASpec

open PatternFibrations

/-- Higher Algebra, Lemma B.2.4 (September 2017, p. 1483). Between two P-fibered
objects, a P-equivalence admits a marked homotopy inverse over S and conversely.
The two homotopies run from the composites at vertex 0 to the identities at
vertex 1 of the sharply marked interval.

The mapping-space test of Definition B.2.1 uses precomposition into every
P-fibered object. It is equivalent to categorical equivalence after pullback
along every edge of S. If all edges are marked, testing vertex fibers suffices. -/
def PatternEquivalenceHomotopyInverse : Prop :=
  let contracts {S : SSet.{u}} {Z : MarkedSSetOver S} (a : Z ⟶ Z) : Prop :=
    ∃ h : sharp.obj (Δ[1] : SSet.{u}) ⊗ Z.left ⟶ Z.left,
      h ≫ Z.hom = snd _ _ ≫ Z.hom ∧
      sharp.map (stdSimplex.δ (1 : Fin 2)) ▷ Z.left ≫ h = snd _ _ ≫ a.left ∧
      sharp.map (stdSimplex.δ (0 : Fin 2)) ▷ Z.left ≫ h = snd _ _
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (A : Type w) (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S), IsPattern S MS T K p →
    ∀ (X Y : (OverPattern MS).FullSubcategory) (f : X ⟶ Y),
      IsFibered MS T p X.obj → IsFibered MS T p Y.obj →
      let equiv := ∀ Z : (OverPattern MS).FullSubcategory, IsFibered MS T p Z.obj →
        HasSimplicialHomotopyInverse (sharpMapOverPrecomp f.hom Z.obj)
      let overBase := congrArg (fun k ↦ k.hom) (Over.w f.hom)
      let test {B : SSet.{u}} (b : B ⟶ S) :=
        IsCategoricalEquivalence (baseChangeMap (r := f.hom.left.hom)
          (q := Y.obj.hom.hom) (p := X.obj.hom.hom) overBase b)
      (equiv ↔ ∃ g : Y ⟶ X, contracts (f ≫ g).hom ∧ contracts (g ≫ f).hom) ∧
      (equiv ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ S, test e) ∧
      ((∀ e, e ∈ MS) → (equiv ↔ ∀ s : S _⦋0⦌, test (SSet.const s : Δ[0] ⟶ S)))

end HASpec
