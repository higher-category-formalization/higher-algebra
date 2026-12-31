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
  IsCocartesianFibration IsLimitDiagram IsLocallyCocartesianEdge MarkedSSet MarkedSSetOver
  simplicialLeftCone uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u w

namespace HASpec

/-- Higher Algebra, Definition B.0.19. The statement writes out categorical patterns `P` on `S`,
marked simplicial sets over `P` and `P`-fibered objects, and compares them with library notions.

A pattern is given by a set `MS` of edges, a set `T` of 2-simplices and diagrams `p α : (K α)◁ ⟶ S`.
`isPattern` says that `MS` and `T` contain the degenerate simplices and that every `p α` carries
edges into `MS` and 2-simplices into `T`. Edges and 2-simplices are maps from `Δ[1]` and `Δ[2]`. The
source prints `S′` for the target of `p α` in one place. It is read as `S`.

The conditions for an object `X` with map `f : X ⟶ S` are as follows. `cocartesian f b e k` says
that the edge `(e, k)` of `X ×_S B` is coCartesian for the projection to `B`. Here `b : B ⟶ S`, and
`e` and `k` are edges of `X` and `B` with the same image in `S`.
* (1) `f` is an inner fibration.
* (2) For every `e` in `MS` the projection `X ×_S Δ[1] ⟶ Δ[1]` is a coCartesian fibration.
* (3) An edge `e` is marked if and only if `f(e)` is in `MS` and `e` is coCartesian in `X ×_S Δ[1]`.
* (4) If `e` is marked and `f(e)` is the edge from 0 to 1 of a simplex `σ` in `T`, then `e` is
  coCartesian in `X ×_S Δ[2]`.
* (5) Every `X ×_S (K α)◁ ⟶ (K α)◁` is classified by a limit diagram. This is `limitClassified`.
* (6) Every coCartesian section of this map is an `f`-limit diagram in `X`. This is `limitSections`.

`limitClassified q` says that `q` is classified by a limit diagram `χ`. The library predicate
`ClassifiesCocartesianFibration` is Definition HTT.3.3.2.2 for coCartesian fibrations, with values
in the ∞-category `catInfinity` of small ∞-categories. Its source is `K◁` lifted by one universe,
which `uliftLeftConeIso` identifies with the cone on the lift of `K`. A section of `X ×_S K◁` over
`K◁` is written as a map `s : K◁ ⟶ X` over `S`. It is coCartesian if every edge of `K◁` gives a
coCartesian edge of `X ×_S K◁`.

The claims are as follows.
* Let `Obj` be the category of triples `(X, M, f)` with `M` a set of edges that contains the
  degenerate ones and `f(M) ⊆ MS`. Its maps are the maps over `S` that preserve the marked edges.
  The functor `Φ` to the full subcategory `over MS` of `MarkedSSetOver S` is an isomorphism of
  categories.
* `X` is `P`-fibered if and only if `f` is an inner fibration with enough locally coCartesian lifts
  of the edges in `MS`, the marked edges are the locally coCartesian edges over `MS`, and (4), (5),
  (6) hold. Locally coCartesian edges are those of the library.
* If (1) to (4) hold, then the map in (5) is a coCartesian fibration, it has a classifying functor,
  and condition (5) does not depend on the choice of this functor.

The simplicial sets lie in one universe `u`. The index set of the diagrams may lie in any
universe. -/
def categoricalPatterns : Prop :=
  let isPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type w} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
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
      {A : Type w} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
      (X : MarkedSSetOver S) : Prop :=
    oneToFour MS T X ∧ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
      ∀ α, limitSections X.hom.hom (p α)
  let over {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
  let generated {X S : SSet.{u}} (f : X ⟶ S) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : Prop :=
    InnerFibration f ∧ ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X), e ∈ MS →
      x ≫ f = stdSimplex.δ (1 : Fin 2) ≫ e →
      ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e' = x ∧ e' ≫ f = e ∧
        IsLocallyCocartesianEdge f e'
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type w) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    isPattern S MS T K p →
    let Obj : Type (u + 1) :=
      {P : Σ X : SSet.{u}, Set (X _⦋1⦌) × (X ⟶ S) //
        P.1.degenerate 1 ⊆ P.2.1 ∧ ∀ e ∈ P.2.1, SSet.yonedaEquiv.symm e ≫ P.2.2 ∈ MS}
    let Mor (P Q : Obj) : Type u :=
      {g : P.1.1 ⟶ Q.1.1 // (∀ e ∈ P.1.2.1, g.app (op ⦋1⦌) e ∈ Q.1.2.1) ∧ g ≫ Q.1.2.2 = P.1.2.2}
    letI : Category.{u} Obj :=
      { Hom := Mor
        id := fun P ↦ ⟨𝟙 P.1.1, fun _ h ↦ h, Category.id_comp _⟩
        comp := fun g h ↦ ⟨g.1 ≫ h.1, fun e he ↦ h.2.1 _ (g.2.1 e he),
          by rw [Category.assoc, h.2.2, g.2.2]⟩ }
    let marked (P : Obj) : MarkedSSet.{u} :=
      { obj := P.1.1
        marked := {e | SSet.yonedaEquiv e ∈ P.1.2.1}
        const_mem := fun x ↦ P.2.1 ⟨0, by lia, SimplexCategory.const _ _ 0, x, rfl⟩ }
    let Φ : Obj ⥤ (over MS).FullSubcategory :=
      { obj := fun P ↦ ⟨MarkedSSetOver.mk (marked P) P.1.2.2, fun e he ↦ by
          have h := P.2.2 _ he
          rwa [Equiv.symm_apply_apply] at h⟩
        map := fun {P Q} g ↦ ObjectProperty.homMk (Over.homMk
          (⟨g.1, fun he ↦
            (congrArg (· ∈ Q.1.2.1) (SSet.yonedaEquiv_comp _ _)).mpr (g.2.1 _ he)⟩ :
              marked P ⟶ marked Q) (MarkedSSet.hom_ext g.2.2)) }
    (Φ.IsEquivalence ∧ Function.Bijective Φ.obj) ∧
    ∀ X : MarkedSSetOver S, over MS X →
      let f := X.hom.hom
      let q (α : A) := pullback.snd f (p α)
      (isFibered MS T p X ↔ generated f MS ∧
        X.left.marked = {e | e ≫ f ∈ MS ∧ IsLocallyCocartesianEdge f e} ∧
        (∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ σ →
          cocartesian f σ e (stdSimplex.δ (2 : Fin 3))) ∧
        (∀ α, limitClassified (q α)) ∧ ∀ α, limitSections f (p α)) ∧
      (oneToFour MS T X → ∀ α, IsCocartesianFibration (q α) ∧
        (∃ χ, ClassifiesCocartesianFibration (q α) χ) ∧
        ∀ χ, ClassifiesCocartesianFibration (q α) ((uliftLeftConeIso.{u, u + 1} (K α)).hom ≫ χ) →
          (limitClassified (q α) ↔ IsLimitDiagram χ))

end HASpec
