module

public import HigherAlgebra.Pointed.ComponentGroups
public import HigherAlgebra.Pointed.SphereEvaluation
import HigherAlgebra.Nerve.HomotopyCategoryFunctors

/-!
# Abelian homotopy groups of pointed spaces

For a diagram of pointed spaces form the sphere cotensor and pull back its evaluation
along the base points. Taking components gives a diagram of abelian groups in degrees
at least two. Its underlying sets are naturally the components of the iterated loops.

This implements the pointed-space functor in HA 1.4.3.8 using the sphere construction
of HTT 6.5.1.1 and 6.5.1.6. Apply it to the identity diagram for the functor on all
pointed spaces. The group comparison at each vertex lies over the same underlying
bijection as the natural comparison.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

/-- The abelian group valued homotopy functor of a diagram of pointed spaces in
degree `n + 2`. It has a unique realization in the nerve with the specified edge
maps. At each vertex its group structure comes from the sphere evaluation group. -/
public theorem exists_abelianHomotopyGroups {Z : SSet.{u+1}} [Z.Quasicategory]
    (G : Z ⟶ (pointedObjects spaces.{u} : SSet.{u+1}))
    (hL : GroupoidResolution.HasZeroTruncationLimits spaces.{u}) (n : ℕ) :
    let m := (G ≫ iteratedLoopObject spaces.{u} hL (n + 2)) ≫ pointedObjectsTarget spaces.{u}
    ∃ (F : Z.HomotopyCategory ⥤ AddCommGrpCat.{u})
      (e : F ⋙ forget AddCommGrpCat ≅ mapHomotopyCategory m ⋙ spacesπ₀),
      (∃! Φ : Z ⟶ nerve AddCommGrpCat.{u}, ∀ s : Z _⦋1⦌,
        Φ.app (op ⦋1⦌) s = ComposableArrows.mk₁ (F.map (homMk (Edge.mk' s)))) ∧
      ∃ (d : SphereFibreData G n)
        (c : CartesianMonoidalCategory ((ihom Z).obj spaces.{u}).HomotopyCategory),
        letI := c
        letI : BraidedCategory ((ihom Z).obj spaces.{u}).HomotopyCategory :=
          .ofCartesianMonoidalCategory
        ∃ j : d.commGrp.X ≅ mk (functionSpaceVertexEquiv Z spaces.{u} m),
          ∀ z : Z _⦋0⦌, ∃ i : F.obj (mk z) ≅ evaluatedComponentGroup d.commGrp z,
            (forget AddCommGrpCat).mapIso i ≪≫ evalComponentIso d.commGrp m j z =
              e.app (mk z) := by
  intro m
  obtain ⟨d⟩ := SphereFibreData.nonempty G n
  obtain ⟨c⟩ := SphereFibreData.nonempty_cartesianMonoidalCategory Z
  let : BraidedCategory ((ihom Z).obj spaces.{u}).HomotopyCategory :=
    .ofCartesianMonoidalCategory
  obtain ⟨j⟩ := d.nonempty_iso_iteratedLoopObject hL
  obtain ⟨F, e, h⟩ := exists_componentGroups d.commGrp m j
  exact ⟨F, e, existsUnique_hom_nerve F, d, c, j, h⟩

end HigherAlgebra.Pointed
