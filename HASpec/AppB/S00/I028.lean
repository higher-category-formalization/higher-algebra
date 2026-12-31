module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedModelTransport
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsCombinatorialModelCategory IsLeftProper IsLimitDiagram
  IsSimplicialModelCategory IsWeaklyContractible MarkedSSetOver simplicialLeftCone uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.MarkedSSet (cocartesianEquivalences sharpMapOver sharpMapOverComp
  sharpMapOverId sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark B.0.28. Let `P` be a categorical pattern on `S` with all edges, all
2-simplices, weakly contractible `K α` and constant diagrams `p α`. Then the model structure of
Theorem B.0.20 for `P` is the coCartesian model structure of Example B.0.21.

The statement has these parts. The family `p₀` is the empty family of the canonical pattern.
* An object is `P`-fibered if and only if it is fibered for the canonical pattern.
* There is a left proper combinatorial simplicial model structure `M` that is the only one with the
  properties (C) and (F) for `P`, and also the only one with these properties for the canonical
  pattern.
* The weak equivalences of `M` are the coCartesian equivalences `cocartesianEquivalences S`.

The first part uses Remark B.0.24 in its corrected form. The correction does no harm here, because
every object that satisfies (1) to (4) for this pattern is a coCartesian fibration over `S`.

`over MS` is the category of marked simplicial sets over `P`, as a full subcategory of the marked
simplicial sets with a map to `S`. Its simplicial structure is the one of Remark B.0.25, with
mapping spaces `sharpMapOver`. `characterized` says that a model structure has the properties (C)
and (F). `good` says that it is left proper, combinatorial and simplicial.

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
def patternOfConstantDiagrams : Prop :=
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
  letI : ∀ {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)),
      EnrichedOrdinaryCategory SSet.{u} (over MS).FullSubcategory := fun {_} MS ↦
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        (over MS).fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  let characterized {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) {A : Type u} {K : A → SSet.{u}}
      (p : ∀ α, simplicialLeftCone (K α) ⟶ S) (M : ModelCategory (over MS).FullSubcategory) :
      Prop :=
    letI := M
    (∀ ⦃X Y : (over MS).FullSubcategory⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
    ∀ X : (over MS).FullSubcategory, IsFibrant X ↔ isFibered MS T p X.obj
  let good {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (M : ModelCategory (over MS).FullSubcategory) : Prop :=
    letI := M
    IsLeftProper (over MS).FullSubcategory ∧
      IsCombinatorialModelCategory.{u} (over MS).FullSubcategory ∧
      IsSimplicialModelCategory.{u} (over MS).FullSubcategory
  ∀ (S : SSet.{u}) (A : Type u) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    isPattern S Set.univ Set.univ K p → (∀ α, IsWeaklyContractible (K α)) →
    (∀ α, ∃ s : S _⦋0⦌, p α = SSet.const s) →
    let p₀ (α : PEmpty.{u + 1}) : simplicialLeftCone (α.elim : SSet.{u}) ⟶ S := α.elim
    (∀ X : MarkedSSetOver S, isFibered Set.univ Set.univ p X ↔
      isFibered Set.univ Set.univ p₀ X) ∧
    ∃ M : ModelCategory (over (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).FullSubcategory,
      good Set.univ M ∧
      (∀ M', characterized Set.univ Set.univ p M' ↔ M' = M) ∧
      (∀ M', characterized Set.univ Set.univ p₀ M' ↔ M' = M) ∧
      letI := M
      ∀ ⦃X Y : (over (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).FullSubcategory⦄ (g : X ⟶ Y),
        WeakEquivalence g ↔ cocartesianEquivalences S g.hom

end HASpec
