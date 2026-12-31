module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge IsLimitDiagram MarkedSSetOver simplicialLeftCone
  uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u w

namespace HASpec

namespace PatternFibrations

/-- The data of a categorical pattern in B.0.19. The edges and triangles include the
degenerate ones, and the cone diagrams carry every edge and triangle into these sets. -/
def IsPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    {A : Type w} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
  (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
  (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
  ∀ α, (∀ e, e ≫ p α ∈ MS) ∧ ∀ σ, σ ≫ p α ∈ T

/-- A marked simplicial set over the base belongs to the pattern slice when
its marked edges project to marked edges. -/
def OverPattern {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) :
    ObjectProperty (MarkedSSetOver S) :=
  fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS

/-- The six conditions of B.0.19, with the same predicates as in the numbered
specification. The first four concern the inner fibration, its restrictions to
marked edges, the marking and the distinguished triangles. The last two test
the classifying diagram and the relative limit property of coCartesian sections. -/
def IsFibered {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    {A : Type w} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (X : MarkedSSetOver S) : Prop :=
  let cocartesian {X S B : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
      (k : (Δ[1] : SSet.{u}) ⟶ B) : Prop :=
    ∃ w : e ≫ f = k ≫ b, IsCocartesianEdge (pullback.snd f b) (pullback.lift e k w)
  let limitClassified {K E : SSet.{u}} (q : E ⟶ simplicialLeftCone K) : Prop :=
    ∃ χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u},
      ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ) ∧
        IsLimitDiagram χ
  let oneToFour {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      (X : MarkedSSetOver S) : Prop :=
    let f := X.hom.hom
    InnerFibration f ∧
    (∀ e ∈ MS, IsCocartesianFibration (pullback.snd f e)) ∧
    (∀ e, e ∈ X.left.marked ↔ e ≫ f ∈ MS ∧ cocartesian f (e ≫ f) e (𝟙 _)) ∧
    ∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ σ →
      cocartesian f σ e (stdSimplex.δ (2 : Fin 3))
  let limitSections {X S K : SSet.{u}} (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S) : Prop :=
    ∀ s : simplicialLeftCone K ⟶ X, s ≫ f = p → (∀ e, cocartesian f p (e ≫ s) e) →
      IsRelativeLimitDiagram f s
  oneToFour MS T X ∧ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
    ∀ α, limitSections X.hom.hom (p α)

end PatternFibrations

open PatternFibrations

/-- Higher Algebra, Lemma B.2.11 (September 2017, p. 1489). Suppose a pattern on an
∞-category marks precisely the equivalences and includes every triangle whose
first edge is an equivalence. Then the marking of any fibered object consists
precisely of the equivalences of its underlying ∞-category. The first edge is 01,
the face opposite vertex 2. The total space is a quasicategory by inner fibrancy. -/
def patternFiberedEquivalenceMarking : Prop :=
  ∀ (S : SSet.{u}) [S.Quasicategory] (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (A : Type w) (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    IsPattern S MS T K p →
    (∀ e, e ∈ MS ↔ IsEquivalenceEdge e) →
    (∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) →
    ∀ X : (OverPattern MS).FullSubcategory, IsFibered MS T p X.obj →
      ∀ e, e ∈ X.obj.left.marked ↔ IsEquivalenceEdge e

end HASpec
