module

public import HASpec.AppB.S02.I011
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.Data.List.TFAE

@[expose] public section

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory (IsEquivalenceEdge MarkedSSetOver simplicialLeftCone)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u w

namespace HASpec

open PatternFibrations

/-- Higher Algebra, Proposition B.2.7 (September 2017, p. 1488). The base marking
contains every equivalence, and the distinguished triangles include those with an
equivalence as edge 01. For a map to a fibered object the following are equivalent.

* The map is a fibration in the model structure characterized by (C) and (F) of B.0.20.
* The source is fibered and the underlying simplicial map is a categorical fibration.
* The source, regarded over the target, is fibered for the induced pattern of B.0.27.

The map called p in (a) and (c) is the given morphism f. For the induced pattern
the base edges are the marked edges of Y, the triangles are the inverse image
under π of the distinguished triangles, and the diagrams are all marked lifts of
the specified cones. The family of lifts may live in a larger universe. -/
def categoricalPatternFibrationCriterion : Prop :=
  ∀ (S : SSet.{u}) [S.Quasicategory] (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (A : Type w) (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    IsPattern S MS T K p →
    (∀ e, IsEquivalenceEdge e → e ∈ MS) →
    (∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) →
    ∀ [ModelCategory (OverPattern MS).FullSubcategory],
      (∀ ⦃X Y : (OverPattern MS).FullSubcategory⦄ (g : X ⟶ Y),
        Cofibration g ↔ Mono g.hom.left.hom) →
      (∀ X : (OverPattern MS).FullSubcategory, IsFibrant X ↔ IsFibered MS T p X.obj) →
      ∀ Y : (OverPattern MS).FullSubcategory, IsFibered MS T p Y.obj →
      ∀ (X : (OverPattern MS).FullSubcategory) (f : X ⟶ Y),
        let π := Y.obj.hom.hom
        let M := Y.obj.left.marked
        let T' : Set ((Δ[2] : SSet.{u}) ⟶ Y.obj.left.obj) := {σ | σ ≫ π ∈ T}
        let B : Type (max u w) :=
          Σ α, {q : simplicialLeftCone (K α) ⟶ Y.obj.left.obj //
            (∀ e, e ≫ q ∈ M) ∧ q ≫ π = p α}
        let lifted : ∀ β : B, simplicialLeftCone (K β.1) ⟶ Y.obj.left.obj := fun β ↦ β.2.1
        [Fibration f,
         IsFibered MS T p X.obj ∧ IsCategoricalFibration f.hom.left.hom,
         IsFibered M T' lifted (MarkedSSetOver.mk X.obj.left f.hom.left.hom)].TFAE

end HASpec
