module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianFibrantNaturalMarking
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter5.FactorizationHelpers

@[expose] public section

open CategoryTheory HigherToposTheory MonoidalClosed
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 1.3.4.2. For any ∞-category `C` and any collection `W` of morphisms of
`C`, the ∞-category `C[W⁻¹]` exists: there is an ∞-category `D` and a functor `f : C ⟶ D` that
exhibits `D` as obtained from `C` by inverting `W` in the sense of Definition 1.3.4.1 (`Inverts`).

Moreover, adjoining all degenerate edges of `C` to `W` gives the marked simplicial set
`MarkedSSet.ofEdges C W`, viewed over `Δ[0]` via `MarkedSSet.overPointFunctor`. In the Cartesian
model structure on marked simplicial sets over `Δ[0]` (HTT §3.1), this marked simplicial set admits
a fibrant replacement `i` into a Cartesian fibrant object `X`, and for every such fibrant
replacement, the underlying simplicial set `X.left.obj` is an ∞-category and `i.left.hom` exhibits
it as obtained from `C` by inverting `W`. -/
def existsInvertingMorphisms : Prop :=
  let Inverts {C D : SSet.{u}} (W : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : C ⟶ D) : Prop :=
    ∀ (E : SSet.{u}) [E.Quasicategory],
      SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
      ∀ F : C ⟶ E,
        (SSet.mapHomotopyCategory ((pre f).app E)).essImage
          (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C E F)) ↔
        ∀ w ∈ W, IsEquivalenceEdge (w ≫ F)
  ∀ (C : SSet.{u}) [C.Quasicategory] (W : Set ((Δ[1] : SSet.{u}) ⟶ C)),
    (∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : C ⟶ D), Inverts W f) ∧
    (∃ (X : MarkedSSetOver (Δ[0] : SSet.{u}))
      (i : MarkedSSet.overPointFunctor.obj (MarkedSSet.ofEdges C W) ⟶ X),
      MarkedSSet.IsCartesianFibrant X ∧ MarkedSSet.IsCartesianEquivalence i) ∧
    ∀ (X : MarkedSSetOver (Δ[0] : SSet.{u})), MarkedSSet.IsCartesianFibrant X →
      ∀ (i : MarkedSSet.overPointFunctor.obj (MarkedSSet.ofEdges C W) ⟶ X),
        MarkedSSet.IsCartesianEquivalence i →
          X.left.obj.Quasicategory ∧ Inverts W i.left.hom

end HASpec
