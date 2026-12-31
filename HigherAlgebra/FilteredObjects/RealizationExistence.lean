module

public import HigherAlgebra.FilteredObjects.SkeletonColimits
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LeftCompleteRealizations

/-!
# Existence of geometric realizations

A geometric realization of a simplicial object `X` is a functor on the ordinals `[m]` with
`-1 ≤ m` which extends `X` and is a left Kan extension of it (`IsRealization`). It exists if there
is a colimit cone on `X`, because the arrows from the ordinals `[m]` with `0 ≤ m` to the cone point
`[-1]` form the category of these ordinals.

Let `C` be a stable quasicategory with a left complete t-structure. Then the connective objects of
`C` have colimits of simplicial objects, and these are colimits in `C`. So every simplicial object
with connective terms has a geometric realization.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Stable
open SSet (Subcomplex)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory]

/-- The arrows from the nonempty ordinals to the empty ordinal. -/
private abbrev arrowsToStar : AsSmall.{u} SimplexCategoryᵒᵖ ⥤
    CostructuredArrow (smallFunctor.{u} simplexInclusion)
      (AsSmall.up.obj (op WithInitial.star)) where
  obj a := .mk (Y := a) (AsSmall.up.map (WithInitial.starInitial.to _).op)
  map f := CostructuredArrow.homMk f
    (ULift.ext (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)))

/-- A simplicial object with a colimit cone has a geometric realization. -/
theorem exists_isRealization_of_isColimitDiagram {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    {c : simplicialRightCone (smallNerve.{u} SimplexCategoryᵒᵖ) ⟶ C}
    (hX : simplicialRightConeDiagram.app _ ≫ c = X) (hc : IsColimitDiagram c) :
    ∃ V, IsRealization V X := by
  refine isFullInclusion_simplexInclusion.exists_isPointwiseLeftKan X fun ⟨⟨a⟩⟩ ha ↦ ?_
  cases a with
  | of a => exact absurd (Int.natCast_nonneg _) ha
  | star =>
    refine ⟨_, _, arrowsToStar, ?_, c, hX, hc⟩
    rintro ⟨⟨a⟩⟩ ha f
    cases a with
    | star => exact absurd (show (0 : ℤ) ≤ -1 from ha) (by lia)
    | of a =>
      refine ⟨⟨op a⟩, 𝟙 _, ULift.ext (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)),
        fun t g _ ↦ ?_⟩
      exact ⟨AsSmall.up.map (simplexInclusion.preimage (ULift.down g)),
        (Category.id_comp _).trans (ULift.ext (simplexInclusion.map_preimage _)), fun k hk ↦
          ULift.ext (simplexInclusion.map_injective ((congrArg ULift.down
            ((Category.id_comp _).symm.trans hk)).trans (simplexInclusion.map_preimage _).symm))⟩

/-- A simplicial object of `C≥0` has a geometric realization if the t-structure is left complete. -/
theorem exists_isRealization_of_isLeftComplete (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    (hX : ∀ n : ℕ, P (mk (X.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op ⦋n⦌)))))) :
    ∃ V, IsRealization V X := by
  have hX' : Subcomplex.range X ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨⟨a⟩, rfl⟩ := nerveVertex_surjective x
      exact hX a.unop.len
  obtain ⟨c, hc, hc'⟩ :=
    h.hasColimitsOfShape_simplicialObjectShape_left hC hQ (Subcomplex.lift X hX')
  exact exists_isRealization_of_isColimitDiagram (c := c ≫ (fullSubcategory C P).ι)
    (congrArg (· ≫ (fullSubcategory C P).ι) hc)
    (((h.isTruncationPair_left hC).isColimitDiagram_comp_ι_iff hC c).2 hc')

end HigherAlgebra.FilteredObjects
