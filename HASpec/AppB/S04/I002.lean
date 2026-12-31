module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsLimitDiagram MarkedSSetOver
  uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory (IsCartesianFibration IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsLocallyCartesianEdge IsQuillenAdjunction MarkedSSet simplicialLeftCone
  simplicialLeftConeFunctor)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem B.4.2 (pp. 1508–1509). Let `π : K ⟶ C` and `π' : K ⟶ C'` be maps
of marked simplicial sets, with categorical patterns on the underlying ∞-categories of `C` and
`C'`. Under the eight conditions below, marked pullback along `π` followed by postcomposition
with `π'` is left Quillen.

The condition `flat` uses the inner horn test on each 2-simplex of `C` from Definitions B.3.1 and
B.3.8. Closure of a marking under composition means that a triangle whose edges 01 and 12 are
marked has marked edge 02. In (6), a target diagram is identified with the composite of the
section by an isomorphism of the indexing simplicial sets inducing the identification of cones.
In (7), taking the first edge of the triangle to be an identity gives the stated consequence
for locally Cartesian edges, since `π` preserves marked edges.

The model structures are supplied with the cofibration and fibrant-object characterizations of
Theorem B.0.20. The local predicates for patterns, fibered objects and the full subcategory
`over` are those of B.0.20. The functors `toOver` and `fromOver` express the same objects and maps
in the two presentations of the marked slice. The source and
target diagrams and their index sets are taken in the universe of the simplicial sets, as in
B.0.20. -/
def markedCorrespondenceLeftQuillen : Prop :=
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
  let isFibered {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type u} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
      (X : MarkedSSetOver S) : Prop :=
    oneToFour MS T X ∧ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
      ∀ α, limitSections X.hom.hom (p α)
  let over {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
  let toOver (B : MarkedSSet.{u}) : (over B.marked).FullSubcategory ⥤ Over B :=
    { obj := fun X ↦ Over.mk (⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩ : X.obj.left ⟶ B)
      map := fun g ↦ Over.homMk g.hom.left
        (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g.hom))) }
  let fromOver (B : MarkedSSet.{u}) : Over B ⥤ (over B.marked).FullSubcategory :=
    { obj := fun X ↦ ⟨MarkedSSetOver.mk X.left X.hom.hom, fun _ he ↦ X.hom.map_mem he⟩
      map := fun g ↦ ObjectProperty.homMk (Over.homMk g.left
        (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g)))) }
  let compositionClosed (B : MarkedSSet.{u}) : Prop :=
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ B.obj,
      stdSimplex.δ (2 : Fin 3) ≫ σ ∈ B.marked →
      stdSimplex.δ (0 : Fin 3) ≫ σ ∈ B.marked →
      stdSimplex.δ (1 : Fin 3) ≫ σ ∈ B.marked
  let flat {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
      SSet.categoricalEquivalences (pullback.lift (f := f) (g := σ) (pullback.fst f (i ≫ σ))
        (pullback.snd f (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition]))
  let characterized {B : MarkedSSet.{u}} (T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj))
      {A : Type u} {D : A → SSet.{u}} (d : ∀ a, simplicialLeftCone (D a) ⟶ B.obj)
      (model : ModelCategory ((over B.marked).FullSubcategory)) : Prop :=
    letI := model
    (∀ ⦃X Y : (over B.marked).FullSubcategory⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom) ∧
      ∀ X : (over B.marked).FullSubcategory, IsFibrant X ↔ isFibered B.marked T d X.obj
  ∀ (C C' K : MarkedSSet.{u}) (_ : C.obj.Quasicategory) (_ : C'.obj.Quasicategory)
    (T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)) (T' : Set ((Δ[2] : SSet.{u}) ⟶ C'.obj))
    (A A' : Type u) (D : A → SSet.{u}) (D' : A' → SSet.{u})
    (d : ∀ a, simplicialLeftCone (D a) ⟶ C.obj)
    (d' : ∀ b, simplicialLeftCone (D' b) ⟶ C'.obj),
    isPattern C.obj C.marked T D d →
    isPattern C'.obj C'.marked T' D' d' →
    ∀ (π : K ⟶ C) (π' : K ⟶ C'),
    -- (1) Flat categorical fibration.
    IsCategoricalFibration π.hom → flat π.hom →
    -- (2) Equivalence and composition closure of the source and middle markings.
    (∀ e, IsEquivalenceEdge e → e ∈ C.marked) → compositionClosed C →
    (∀ e, IsEquivalenceEdge e → e ∈ K.marked) → compositionClosed K →
    -- (3) Transport of the chosen triangles and the condition on the first edge.
    (∀ σ, σ ≫ π.hom ∈ T → σ ≫ π'.hom ∈ T') →
    (∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) →
    -- (4) Cartesian fibrations over the source marked edges.
    (∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e)) →
    -- (5) The source diagram shapes and their pullback projections.
    (∀ a, (D a).Quasicategory ∧ IsCocartesianFibration (pullback.snd π.hom (d a))) →
    -- (6) Images of coCartesian sections are target diagrams.
    (∀ a (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
      s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
      ∃ (b : A') (i : D a ≅ D' b),
        s ≫ pullback.fst π.hom (d a) ≫ π'.hom = (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b) →
    -- (7) Marking in a triangle with locally Cartesian edge 12.
    (∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      let f := stdSimplex.δ (2 : Fin 3) ≫ σ
      let g := stdSimplex.δ (0 : Fin 3) ≫ σ
      let h := stdSimplex.δ (1 : Fin 3) ≫ σ
      IsLocallyCartesianEdge π.hom g → g ≫ π.hom ∈ C.marked → IsEquivalenceEdge (f ≫ π.hom) →
        (f ∈ K.marked ↔ h ∈ K.marked)) →
    -- (8) Marking in a triangle with coCartesian edge 01 over a source diagram.
    (∀ a (σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom (d a)),
      let f := stdSimplex.δ (2 : Fin 3) ≫ σ
      let g := stdSimplex.δ (0 : Fin 3) ≫ σ
      let h := stdSimplex.δ (1 : Fin 3) ≫ σ
      IsCocartesianEdge (pullback.snd π.hom (d a)) f →
      IsEquivalenceEdge (g ≫ pullback.snd π.hom (d a)) →
        (g ≫ pullback.fst π.hom (d a) ∈ K.marked ↔ h ≫ pullback.fst π.hom (d a) ∈ K.marked)) →
    ∀ (sourceModel : ModelCategory ((over C.marked).FullSubcategory))
      (targetModel : ModelCategory ((over C'.marked).FullSubcategory)),
      characterized T d sourceModel → characterized T' d' targetModel →
    letI := sourceModel
    letI := targetModel
    let F := toOver C ⋙ Over.pullback π ⋙ Over.map π' ⋙ fromOver C'
    ∃ (G : (over C'.marked).FullSubcategory ⥤ (over C.marked).FullSubcategory)
      (adj : F ⊣ G), IsQuillenAdjunction adj

end HASpec
