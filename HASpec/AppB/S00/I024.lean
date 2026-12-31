module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsLimitDiagram IsWeaklyContractible MarkedSSetOver simplicialLeftCone
  uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark B.0.24. Let `X` be an object over `P` with map `f : X ⟶ S`, let `K` be
weakly contractible and let `p : K◁ ⟶ S` be a constant diagram of the pattern.

The source claims that conditions (5) and (6) of Definition B.0.19 then hold automatically. This is
true for (5). For (6) the printed claim is false if `S` is an arbitrary simplicial set. In the
example that proves this, `S` has one vertex and an edge `a` that is not degenerate, and there is a
2-simplex whose edge from 0 to 1 is `a` and whose other edges are degenerate. The object is `X = Δ⁰`
over this vertex, `K` is `Δ⁰`, and the pattern has only the degenerate edges and 2-simplices. The
edge `a` has no lift to `X`, so the constant section is not an `f`-limit diagram. The correction is
made in this formalization, and the statement is the following.

* If `f` is an inner fibration, then `X ×_S K◁ ⟶ K◁` is a coCartesian fibration classified by a
  limit diagram. This is (5).
* If in addition `S` is an ∞-category or `f` is a coCartesian fibration, then every coCartesian
  section is an `f`-limit diagram in `X`. This is the corrected claim for (6).
* There are a pattern with one diagram `p`, as above, and an object over it that satisfies (1) to
  (4) and does not satisfy (6).

The second case of the correction covers the patterns of Remark B.0.28, where every fibered object
is a coCartesian fibration over `S`.

A pattern is given by a set `MS` of edges, a set `T` of 2-simplices and diagrams `p α : (K α)◁ ⟶ S`.
`isPattern` says that `MS` and `T` contain the degenerate simplices and that every `p α` carries
edges into `MS` and 2-simplices into `T`. Edges and 2-simplices are maps from `Δ[1]` and `Δ[2]`.
`over MS X` says that `X` is a marked simplicial set over `P`, and `oneToFour` consists of the
conditions (1) to (4) of Definition B.0.19. `cocartesian f b e k` says that the edge `(e, k)` of `X
×_S B` is coCartesian for the projection to `B`. Here `b : B ⟶ S`, and `e` and `k` are edges of `X`
and `B` with the same image in `S`.

`limitClassified q` says that `q` is classified by a limit diagram `χ`. The library predicate
`ClassifiesCocartesianFibration` is Definition HTT.3.3.2.2 for coCartesian fibrations, with values
in the ∞-category `catInfinity` of small ∞-categories. Its source is `K◁` lifted by one universe,
which `uliftLeftConeIso` identifies with the cone on the lift of `K`. A section of `X ×_S K◁` over
`K◁` is written as a map `s : K◁ ⟶ X` over `S`. It is coCartesian if every edge of `K◁` gives a
coCartesian edge of `X ×_S K◁`. -/
def constantWeaklyContractibleDiagrams : Prop :=
  let isPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type u} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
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
  let over {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
  (∀ (X S K : SSet.{u}) (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S), InnerFibration f →
    IsWeaklyContractible K → (∃ s : S _⦋0⦌, p = SSet.const s) →
    IsCocartesianFibration (pullback.snd f p) ∧ limitClassified (pullback.snd f p) ∧
      (S.Quasicategory ∨ IsCocartesianFibration f → limitSections f p)) ∧
  ∃ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (K : SSet.{u}) (p : simplicialLeftCone K ⟶ S) (X : MarkedSSetOver S),
    isPattern S MS T (fun _ : PUnit.{u + 1} ↦ K) (fun _ ↦ p) ∧ IsWeaklyContractible K ∧
      (∃ s : S _⦋0⦌, p = SSet.const s) ∧ over MS X ∧ oneToFour MS T X ∧
      ¬ limitSections X.hom.hom p

end HASpec
