module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (catInfinity ClassifiesCocartesianFibration fullSubcategory IsCocartesianEdge
  IsCocartesianFibration IsLimitDiagram MarkedSSetOver simplicialLeftCone simplicialLeftConeDiagram
  uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram
  strictSectionVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration IsEssentiallySurjective
  IsFullyFaithful)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap
  sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u w

namespace HASpec

/-- Higher Algebra, Remark B.0.26. Let `P` be a categorical pattern on `S` and let `X` satisfy
conditions (1) to (4) of Definition B.0.19. For an index `α`, `q α : X ×_S (K α)◁ ⟶ (K α)◁` is the
projection, `Z α` is the ∞-category of coCartesian sections of `q α`, and `Z₀ α` is the ∞-category
of coCartesian sections of the restriction to `K α`.

The claims for every `α` are as follows.
* `q α` is a coCartesian fibration and has a classifying functor. `Z α` and `Z₀ α` are ∞-categories.
* Restriction of sections gives a functor `r : Z α ⟶ Z₀ α`, and `r` is a categorical fibration.
* A functor `χ` that classifies `q α` is a limit diagram if and only if `r` is an equivalence.
* Assume condition (6) for `α`. Then every coCartesian section of `q α` is a `q α`-limit diagram.
  The map from `Map(s', s)` to the mapping space of the restrictions is a homotopy equivalence for
  all `s'` and `s` in `Z α`. The same holds in the ∞-category of all sections if only `s` is
  coCartesian. The functor `r` is fully faithful. It is an equivalence if and only if it is
  essentially surjective, and this holds if and only if it is surjective on vertices.

Assume (6) for all `α`. Then (5) is equivalent to (5′), and `X` is `P`-fibered if and only if (5′)
holds. Condition (5′) is `extend`: every coCartesian section over `K α` extends to a coCartesian
section over `(K α)◁`.

The source prints that `X` is an object of the category of marked simplicial sets. It is read as a
marked simplicial set over `P`. The analogous statement for any section of `q` is read as a
statement about the source `s'` of the mapping space, because only coCartesian sections are known to
be limit diagrams.

A section of `X ×_S K◁` over `K◁` is written as a map `s : K◁ ⟶ X` over `S`. It is coCartesian if
every edge of `K◁` gives a coCartesian edge of `X ×_S K◁`. So sections over `b : B ⟶ S` are the
vertices of `sectionSpace f b`, the simplicial set of maps `B ⟶ X` over `S`, and `sections f b` is
the full subcategory on the coCartesian ones. Mapping spaces are the right mapping spaces, and
homotopy equivalences have an inverse up to simplicial homotopy.

A pattern is given by a set `MS` of edges, a set `T` of 2-simplices and diagrams `p α : (K α)◁ ⟶ S`.
`isPattern` says that `MS` and `T` contain the degenerate simplices and that every `p α` carries
edges into `MS` and 2-simplices into `T`. Edges and 2-simplices are maps from `Δ[1]` and `Δ[2]`.
`isFibered` says that an object is `P`-fibered. It consists of the printed conditions (1) to (4),
which are `oneToFour`, condition (5), which is `limitClassified`, and condition (6), which is
`limitSections`. `cocartesian f b e k` says that the edge `(e, k)` of `X ×_S B` is coCartesian for
the projection to `B`. Here `b : B ⟶ S`, and `e` and `k` are edges of `X` and `B` with the same
image in `S`. `limitClassified q` says that `q` is classified by a limit diagram `χ`. The library
predicate `ClassifiesCocartesianFibration` is Definition HTT.3.3.2.2 for coCartesian fibrations,
with values in the ∞-category `catInfinity` of small ∞-categories. Its source is `K◁` lifted by one
universe, which `uliftLeftConeIso` identifies with the cone on the lift of `K`. -/
def fiberedObjectsByLimits : Prop :=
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
  let sections {X S B : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S) : (sectionSpace f b).Subcomplex :=
    fullSubcategory (sectionSpace f b) fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
      cocartesian f b (e ≫ (strictSectionVertexEquiv f b (HomotopyCategory.objEquiv x)).val) e
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type w) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    isPattern S MS T K p → ∀ X : MarkedSSetOver S, over MS X → oneToFour MS T X →
    let f := X.hom.hom
    let i (α : A) : K α ⟶ simplicialLeftCone (K α) := simplicialLeftConeDiagram.app (K α)
    let q (α : A) := pullback.snd f (p α)
    let Z (α : A) : SSet.{u} := sections f (p α)
    let Z₀ (α : A) : SSet.{u} := sections f (i α ≫ p α)
    let R (α : A) := sectionSpaceRestriction (i α) f (p α)
    let extend (α : A) : Prop := ∀ s₀ : K α ⟶ X.left.obj, s₀ ≫ f = i α ≫ p α →
      (∀ e, cocartesian f (i α ≫ p α) (e ≫ s₀) e) →
      ∃ s : simplicialLeftCone (K α) ⟶ X.left.obj, s ≫ f = p α ∧
        (∀ e, cocartesian f (p α) (e ≫ s) e) ∧ i α ≫ s = s₀
    (∀ α, IsCocartesianFibration (q α) ∧ (∃ χ, ClassifiesCocartesianFibration (q α) χ) ∧
      (Z α).Quasicategory ∧ (Z₀ α).Quasicategory ∧
      ∃ r : Z α ⟶ Z₀ α, r ≫ (sections f (i α ≫ p α)).ι = (sections f (p α)).ι ≫ R α ∧
        IsCategoricalFibration r ∧
        (∀ χ, ClassifiesCocartesianFibration (q α)
            ((uliftLeftConeIso.{u, u + 1} (K α)).hom ≫ χ) →
          (IsLimitDiagram χ ↔ categoricalEquivalences r)) ∧
        (limitSections f (p α) →
          (∀ s : simplicialLeftCone (K α) ⟶ pullback f (p α), s ≫ q α = 𝟙 _ →
            (∀ e, IsCocartesianEdge (q α) (e ≫ s)) → IsRelativeLimitDiagram (q α) s) ∧
          (∀ s' s : Z α _⦋0⦌, HasSimplicialHomotopyInverse (rightMappingSpaceMap r s' s)) ∧
          (∀ s' s : (sectionSpace f (p α)) _⦋0⦌, s ∈ (sections f (p α)).obj (op ⦋0⦌) →
            HasSimplicialHomotopyInverse (rightMappingSpaceMap (R α) s' s)) ∧
          IsFullyFaithful r ∧
          (categoricalEquivalences r ↔ IsEssentiallySurjective r) ∧
          (IsEssentiallySurjective r ↔ Function.Surjective (r.app (op ⦋0⦌))))) ∧
    ((∀ α, limitSections f (p α)) →
      ((∀ α, limitClassified (q α)) ↔ ∀ α, extend α) ∧
        (isFibered MS T p X ↔ ∀ α, extend α))

end HASpec
