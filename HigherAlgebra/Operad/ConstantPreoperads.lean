module

public import HigherAlgebra.Operad.UnderlyingCategory
public import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import HigherAlgebra.Operad.UnderlyingMarked

/-!
# The model structures for ∞-operads and for marked simplicial sets

Consider the model structure for ∞-operads on `MarkedOver inertEdges` and the marked model structure
on marked simplicial sets. A map of marked simplicial sets is a cofibration or a weak equivalence if
and only if the map of constant objects over `⟨1⟩` is one (`cofibration_const_map_iff`,
`weakEquivalence_const_map_iff`). So the results of
`HigherAlgebra.MarkedSimplicialSet.ConstantModel` apply.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory HomotopicalAlgebra
open HigherAlgebra.Operad.SmallInfinityOperad (vertexOne)
open HigherToposTheory (MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedCartesianExcellentModel
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The constant edge at `⟨1⟩` is an inert edge of `N(Fin∗)`. -/
theorem const_vertexOne_mem : SSet.const vertexOne ∈ inertEdges.{u} := const_mem_inertEdges _

variable [ModelCategory (MarkedOver inertEdges.{u})]

attribute [local instance] absoluteCartesianModelCategory

/-- A map of marked simplicial sets is a cofibration if and only if the map of constant objects over
`⟨1⟩` is a cofibration. -/
theorem cofibration_const_map_iff
    (hC : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    ⦃X Y : MarkedSSet.{u}⦄ (α : X ⟶ Y) :
    Cofibration ((const const_vertexOne_mem).map α) ↔ Cofibration α := by
  rw [hC, cofibration_iff α, absoluteCartesianModelCategory_cofibrations]
  exact (MarkedSSet.cofibrations_iff α).symm

/-- A map of marked simplicial sets is a weak equivalence if and only if the map of constant objects
over `⟨1⟩` is a weak equivalence. -/
theorem weakEquivalence_const_map_iff
    (hW : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    ⦃X Y : MarkedSSet.{u}⦄ (α : X ⟶ Y) :
    WeakEquivalence ((const const_vertexOne_mem).map α) ↔ WeakEquivalence α := by
  rw [hW, weakEquivalence_iff α, absoluteCartesianModelCategory_weakEquivalences]
  exact forall_isMarkedOperad_precomp_const_iff α

end HigherAlgebra.Operad
