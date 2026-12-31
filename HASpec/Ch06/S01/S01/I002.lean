module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.Idempotents
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 6.1.1.2 (p. 1015). Let `S` be a finite set and `C` an ∞-category. An
`S`-cube in `C` is a map `X : cube ⟶ C`, where `cube` is the nerve of the set of all subsets of `S`,
ordered by inclusion as in Notation 6.1.1.1. The ∞-category of `S`-cubes is the simplicial set of
maps from `cube` to `C`. The first clause says that it is an ∞-category.

*Cartesian cubes.* The source calls `X` a limit diagram without saying how the cube is a cone.
`IsCone c` says that `c` is the inclusion on the nerve of the nonempty subsets and sends the cone
point to the empty set. There is exactly one such `c`, and it is an isomorphism. So `X` is Cartesian
if `c ≫ X` is a limit diagram. The next clause compares this with the second printed form. Let `p`
be the restriction of `X` to the nonempty subsets. Then `X` is Cartesian if and only if `p` has a
limit `l` for which the comparison map from `X(∅)` to `l` is an equivalence. For every limit `l`
there is a comparison map, and any one of them can be used for the test. A comparison map is the
image in `C` of an edge of the ∞-category of cones over `p`.

*Strongly coCartesian cubes.* The left Kan extension along the inclusion of a full subcategory is
the one of Higher Topos Theory, Definition 4.3.2.2. The full subcategory is the nerve of the set of
subsets with at most one element. The last clause writes the condition out. For every subset `T`,
the value `X(T)` is the colimit of the values of `X` at the subsets of `T` with at most one element.
`IsCocone T c` describes the cocone, which is again unique. -/
@[expose] public def HASpec.cartesianCubes : Prop :=
  ∀ (S : Type u) [Finite S] (C : SSet.{u}) [C.Quasicategory],
    let cube : SSet.{u} := nerve (Set S)
    let incl (Q : Set S → Prop) : nerve {T : Set S // Q T} ⟶ cube :=
      nerveMap (Subtype.mono_coe Q).functor
    let IsCone (c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ cube) :
        Prop :=
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex (∅ : Set S)) ∧
        simplicialJoinInr _ _ ≫ c = incl _
    let IsCocone (T : Set S)
        (c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1}) (Δ[0] : SSet.{u}) ⟶
          cube) : Prop :=
      simplicialJoinInl _ _ ≫ c = incl _ ∧ simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T)
    let Small : ObjectProperty cube.HomotopyCategory := fun x ↦
      (nerveEquiv (SSet.HomotopyCategory.objEquiv x) : Set S).encard ≤ 1
    ((ihom cube).obj C).Quasicategory ∧
    (∃! c, IsCone c) ∧ (∀ c, IsCone c → IsIso c) ∧
    (∀ (X : cube ⟶ C) (c) (_ : IsCone c) (p : nerve {T : Set S // T.Nonempty} ⟶ C)
        (hp : simplicialJoinInr _ _ ≫ c ≫ X = p),
      let x := (simplicialOvercategoryVertexEquiv p).symm ⟨c ≫ X, hp⟩
      let Comparison (l) (e : SSet.Edge x l) : Prop :=
        IsIso (homMk (e.map (simplicialOvercategoryProjection p)))
      (IsLimitDiagram (c ≫ X) ↔ ∃ l, IsInfinityLimit p l ∧ ∃ e : SSet.Edge x l, Comparison l e) ∧
      ∀ l, IsInfinityLimit p l → Nonempty (SSet.Edge x l) ∧
        ∀ e : SSet.Edge x l, IsLimitDiagram (c ≫ X) ↔ Comparison l e) ∧
    Subcomplex.range (incl fun T ↦ T.encard ≤ 1) = fullSubcategory cube Small ∧
    (∀ T, ∃! c, IsCocone T c) ∧
    ∀ X : cube ⟶ C, FullInclusionKanExtension.IsPointwiseLeftKan Small X ↔
      ∀ T c, IsCocone T c → IsColimitDiagram (c ≫ X)
