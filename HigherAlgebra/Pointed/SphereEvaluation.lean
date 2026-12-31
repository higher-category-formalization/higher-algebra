module

public import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp

/-!
# Sphere evaluation for a diagram of pointed spaces

For a diagram of pointed spaces with underlying diagram `g`, the evaluation
`g ^ Sⁿ⁺² ⟶ g` is a commutative group object in the homotopy category of the slice over `g`.
Pulling it back along the base points gives a commutative group object in the homotopy
category of diagrams. Its underlying diagram is equivalent to the iterated loop diagram.
The group law comes from the sphere evaluation group of HTT, before taking components.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {Z : SSet.{u+1}}

/-- A pullback along the family of base points and a pointwise sphere cotensor. The slice
products are used to express the group law on the evaluation at the last vertex. -/
public structure SphereFibreData (G : Z ⟶ (pointedObjects spaces.{u} : SSet.{u+1})) (n : ℕ) where
  /-- Pullback along the base points. -/
  P : SlicePullback
    (SSet.const (functionSpaceVertexEquiv Z spaces.{u}
      (G ≫ (pointedObjects spaces.{u}).ι ≫ arrowEndpoint spaces.{u} 0)))
    (SSet.const (functionSpaceVertexEquiv Z spaces.{u} (G ≫ pointedObjectsTarget spaces.{u})))
    (SSet.yonedaEquiv.symm (basePointEdge G).edge)
  /-- Pullback to the final object preserves finite products. -/
  preserves : PreservesFiniteProducts P.fibreFunctor
  /-- The cone defining the cotensor by the sphere of dimension `n + 2`. -/
  q : simplicialJoin (Δ[0] : SSet.{u+1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u+1}) ⟶
    (ihom Z).obj spaces.{u}
  /-- The diagram is constant at the underlying diagram of spaces. -/
  hq : simplicialJoinInr _ _ ≫ q =
    SSet.const (functionSpaceVertexEquiv Z spaces.{u} (G ≫ pointedObjectsTarget spaces.{u}))
  /-- The cone is a limit. -/
  hlim : IsLimitDiagram q
  /-- Evaluating at any vertex gives a limit cone of spaces. -/
  pointwise (z : Z _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex z spaces.{u})
  /-- Chosen finite products on the homotopy category of the slice. -/
  cartSlice : CartesianMonoidalCategory (simplicialOvercategory
    (SSet.const (functionSpaceVertexEquiv Z spaces.{u} (G ≫ pointedObjectsTarget spaces.{u})) :
      (Δ[0] : SSet.{u+1}) ⟶ (ihom Z).obj spaces.{u})).HomotopyCategory

namespace SphereFibreData

private theorem diagramLimits (Z : SSet.{u+1}) :
    AdmitsFiniteColimits ((ihom Z).obj spaces.{u}).op :=
  FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom Z spaces.{u}
    isInfinityTopos_spaces.connectivityAmbient.admitsFiniteColimits_op

/-- Finite products can be chosen in the homotopy category of diagrams of spaces. -/
public theorem nonempty_cartesianMonoidalCategory (Z : SSet.{u+1}) :
    Nonempty (CartesianMonoidalCategory ((ihom Z).obj spaces.{u}).HomotopyCategory) := by
  let := functorSimplicialSet_quasicategory Z spaces.{u}
  have := (hasFiniteProductDiagrams_of_admits (diagramLimits Z)).hasFiniteProducts
  exact ⟨.ofHasFiniteProducts⟩

/-- The sphere cotensor and the pullback along the family of base points exist. -/
public theorem nonempty (G : Z ⟶ (pointedObjects spaces.{u} : SSet.{u+1})) (n : ℕ) :
    Nonempty (SphereFibreData G n) := by
  let D := (ihom Z).obj spaces.{u}
  let g := functionSpaceVertexEquiv Z spaces.{u} (G ≫ pointedObjectsTarget spaces.{u})
  let : D.Quasicategory := functorSimplicialSet_quasicategory Z spaces.{u}
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u+1}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hC := isInfinityTopos_spaces.{u}.connectivityAmbient
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor hC.isCartesianFibration Z)
    (basePointEdge G)
  obtain ⟨q, hq, hlim, hw⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[n + 1 + 1 + 1] : SSet.{u+1}) ⟶ D) fun z ↦
      hC.exists_isLimitDiagram (∂Δ[n + 1 + 1 + 1] : SSet.{u+1})
        (SSet.const g ≫ evalAtVertex z _)
  have := (hasFiniteProductDiagrams_overcategory (diagramLimits Z) g).hasFiniteProducts
  have hs : IsFinal ((ihom Z).obj spaces.{u}) (functionSpaceVertexEquiv Z spaces.{u}
      (G ≫ (pointedObjects spaces.{u}).ι ≫ arrowEndpoint spaces.{u} 0)) :=
    SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
  exact ⟨⟨P, P.preservesFiniteProducts_fibreFunctor (diagramLimits Z) hs, q, hq, hlim, hw,
    .ofHasFiniteProducts⟩⟩

variable {G : Z ⟶ (pointedObjects spaces.{u} : SSet.{u+1})} {n : ℕ}

variable [CartesianMonoidalCategory ((ihom Z).obj spaces.{u}).HomotopyCategory]
  [BraidedCategory ((ihom Z).obj spaces.{u}).HomotopyCategory]

/-- Pull back the sphere evaluation group along the base points. Its multiplication is
the image of the multiplication characterized by `sphereEvaluationHom_mul`. -/
@[expose] public noncomputable def commGrp (d : SphereFibreData G n) :
    CommGrp ((ihom Z).obj spaces.{u}).HomotopyCategory :=
  let := functorSimplicialSet_quasicategory Z spaces.{u}
  let := d.cartSlice
  let : BraidedCategory (simplicialOvercategory
    (SSet.const (functionSpaceVertexEquiv Z spaces.{u} (G ≫ pointedObjectsTarget spaces.{u})) :
      (Δ[0] : SSet.{u+1}) ⟶ (ihom Z).obj spaces.{u})).HomotopyCategory :=
    .ofCartesianMonoidalCategory
  let := d.preserves
  let : d.P.fibreFunctor.Braided := .ofChosenFiniteProducts _
  let := sphereEvaluationGrpObj d.hq d.hlim
  let := isCommMonObj_sphereEvaluation d.hq d.hlim
  d.P.fibreFunctor.mapCommGrp.obj
    ⟨HomotopyCategory.mk (cotensorEvaluation d.q d.hq (boundaryLastVertex (n + 1 + 1)))⟩

/-- The underlying diagram of the sphere evaluation group is the iterated loop diagram. -/
public theorem nonempty_iso_iteratedLoopObject (d : SphereFibreData G n)
    (hL : GroupoidResolution.HasZeroTruncationLimits spaces.{u}) :
    Nonempty (d.commGrp.X ≅ HomotopyCategory.mk (functionSpaceVertexEquiv Z spaces.{u}
      ((G ≫ iteratedLoopObject spaces.{u} hL (n + 2)) ≫ pointedObjectsTarget spaces.{u}))) := by
  let := functorSimplicialSet_quasicategory Z spaces.{u}
  obtain ⟨κ, h⟩ := d.hlim.exists_isConstantConeMorphism d.hq
  obtain ⟨-, j, -⟩ := isEquivalentArrow_constantPoint_iteratedLoopObject (hL := hL)
    isInfinityTopos_spaces.connectivityAmbient.admitsFiniteColimits_op (n + 2) G
    (boundaryLastVertex (n + 1 + 1)) h d.hlim d.P
  exact ⟨j⟩

end SphereFibreData

end HigherAlgebra.Pointed
