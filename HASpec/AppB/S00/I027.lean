module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsLimitDiagram IsLocallyCocartesianEdge MarkedSSetOver simplicialLeftCone
  uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u w

namespace HASpec

/-- Higher Algebra, Remark B.0.27. Let `P` be a categorical pattern on `S` and let `X` be a
`P`-fibered object with map `π : X ⟶ S`. The statement writes out the three parts of the induced
pattern on `X` and says that they form a categorical pattern.

* (1) `M` is the set of marked edges of `X`. It is equal to the set of locally `π`-coCartesian edges
  `e` with `π(e)` in `MS`.
* (2) `T'` is the set of 2-simplices of `X` with image in `T`.
* (3) `B` is the set of pairs of an index `α` and a map `q : (K α)◁ ⟶ X` that carries every edge
  into `M` and satisfies `π ∘ q = p α`.

The library notion `IsLocallyCocartesianEdge` is the dual of Definition HTT.2.4.1.11. If the family
`p` contains a diagram twice, then `B` also contains its lifts twice. This does not change the
conditions of a pattern. The index sets lie in a universe that contains `u`, because `B` contains
maps of simplicial sets.

A pattern is given by a set `MS` of edges, a set `T` of 2-simplices and diagrams `p α : (K α)◁ ⟶ S`.
`isPattern` says that `MS` and `T` contain the degenerate simplices and that every `p α` carries
edges into `MS` and 2-simplices into `T`. Edges and 2-simplices are maps from `Δ[1]` and `Δ[2]`.
`isFibered` says that an object is `P`-fibered. It consists of the printed conditions (1) to (4),
which are `oneToFour`, condition (5), which is `limitClassified`, and condition (6), which is
`limitSections`. See Definition B.0.19. `cocartesian f b e k` says that the edge `(e, k)` of `X ×_S
B` is coCartesian for the projection to `B`. Here `b : B ⟶ S`, and `e` and `k` are edges of `X` and
`B` with the same image in `S`.

`limitClassified q` says that `q` is classified by a limit diagram `χ`. The library predicate
`ClassifiesCocartesianFibration` is Definition HTT.3.3.2.2 for coCartesian fibrations, with values
in the ∞-category `catInfinity` of small ∞-categories. Its source is `K◁` lifted by one universe,
which `uliftLeftConeIso` identifies with the cone on the lift of `K`. A section of `X ×_S K◁` over
`K◁` is written as a map `s : K◁ ⟶ X` over `S`. It is coCartesian if every edge of `K◁` gives a
coCartesian edge of `X ×_S K◁`. -/
def inducedCategoricalPattern : Prop :=
  let isPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type (max u w)} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
    (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
    (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
    ∀ α, (∀ e, e ≫ p α ∈ MS) ∧ ∀ σ, σ ≫ p α ∈ T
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
  let isFibered {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type (max u w)} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
      (X : MarkedSSetOver S) : Prop :=
    oneToFour MS T X ∧ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
      ∀ α, limitSections X.hom.hom (p α)
  let over {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type (max u w)) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    isPattern S MS T K p → ∀ X : MarkedSSetOver S, over MS X → isFibered MS T p X →
    let π := X.hom.hom
    let M := X.left.marked
    let T' : Set ((Δ[2] : SSet.{u}) ⟶ X.left.obj) := {σ | σ ≫ π ∈ T}
    let B : Type (max u w) :=
      Σ α, {q : simplicialLeftCone (K α) ⟶ X.left.obj // (∀ e, e ≫ q ∈ M) ∧ q ≫ π = p α}
    M = {e | IsLocallyCocartesianEdge π e ∧ e ≫ π ∈ MS} ∧
      isPattern X.left.obj M T' (fun β : B ↦ K β.1) fun β ↦ β.2.1

end HASpec
