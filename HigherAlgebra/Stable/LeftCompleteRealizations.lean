module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LeftCompleteColimits
import HigherAlgebra.Stable.TruncatedRightExact
import HigherAlgebra.Stable.TruncationFunctors

/-!
# Geometric realizations in left complete stable quasicategories

Let `C` be a stable quasicategory with a left complete t-structure. Then `C≥0` has geometric
realizations. Let `D` be another one. A functor from `C≥0` to `D≥0` is right exact if and only if it
preserves finite coproducts and geometric realizations.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits
open SSet (Subcomplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.IsTStructure

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}

/-- If the t-structure is left complete, then `C≥0` has geometric realizations. -/
theorem hasColimitsOfShape_simplicialObjectShape_left (hC : IsStable C) (h : IsTStructure P Q)
    (hQ : IsLeftComplete Q) :
    HasColimitsOfShape simplicialObjectShape (fullSubcategory C P : SSet.{u}) := by
  have hp := h.isTruncationPair_left hC
  choose L hL using fun n ↦ (h.isTruncationPair_add_one hC n).isReflectiveSubcategory hC
  intro p
  obtain ⟨c, hc, hc'⟩ := h.exists_isColimitDiagram_of_isLeftComplete hC hQ hL
    (p ≫ (fullSubcategory C P).ι) fun n ↦
      h.exists_isColimitDiagram_simplicialObjectShape_comp_leftAdjoint hC (hL n) p
  have hr := hp.range_le_of_isColimitDiagram hC hc' (by
    change Subcomplex.range (simplicialRightConeDiagram.app _ ≫ c) ≤ _
    rw [hc]
    exact range_le_fullSubcategory_of_vertices _ _ fun k ↦
      (mem_fullSubcategory_obj_zero _ _).1 (p.app _ k).2)
  exact ⟨Subcomplex.lift c hr, (cancel_mono (fullSubcategory C P).ι).1 hc,
    (hp.isColimitDiagram_comp_ι_iff hC _).1 hc'⟩

/-- Let `F` be a right exact functor from `C≥0` to `D≥0`. If the t-structure on `D` is left
complete, then `F` preserves geometric realizations. -/
theorem preservesColimitsOfShape_simplicialObjectShape_of_isRightExact (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hQ' : IsLeftComplete Q')
    {F : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D P' : SSet.{u})}
    (hF : IsRightExact F) : PreservesColimitsOfShape simplicialObjectShape F := by
  choose L hL using fun n ↦ (h'.isTruncationPair_add_one hD n).isReflectiveSubcategory hD
  refine fun c hc ↦ ((h'.isTruncationPair_left hD).isColimitDiagram_comp_ι_iff hD _).1
    ((h'.isColimitDiagram_iff_of_isLeftComplete hD hQ' hL _).2 fun n ↦ ?_)
  have e : ((c ≫ F) ≫ (fullSubcategory D P').ι) ≫ L n = c ≫ F ≫ (fullSubcategory D P').ι ≫ L n := by
    rw [Category.assoc, Category.assoc]
  exact (congrArg IsColimitDiagram e).mpr
    (h.preservesColimitsOfShape_simplicialObjectShape_comp_leftAdjoint hC hD h' hF (hL n) c hc)

/-- Let `C` and `D` be stable quasicategories with left complete t-structures. A functor from `C≥0`
to `D≥0` is right exact if and only if it preserves finite coproducts and geometric
realizations. -/
theorem isRightExact_iff_of_isLeftComplete (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hQ : IsLeftComplete Q)
    (hQ' : IsLeftComplete Q')
    (F : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D P' : SSet.{u})) :
    IsRightExact F ↔
      (∀ (J : Type u) [Finite J], PreservesColimitsOfShape (nerve (Discrete J)) F) ∧
        PreservesColimitsOfShape simplicialObjectShape F := by
  have hp := h.isTruncationPair_left hC
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory D P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨fun hF ↦ ⟨fun J _ ↦ (hp.isRightExact_iff_preservesFiniteColimits hC F).1 hF _,
      h.preservesColimitsOfShape_simplicialObjectShape_of_isRightExact hC hD h' hQ' hF⟩,
    fun hF ↦ isRightExact_of_preserves F
      (fun _ _ ↦ hp.hasColimitsOfShape_fullSubcategory_left hC (hC.admitsFiniteColimits _))
      (h.hasColimitsOfShape_simplicialObjectShape_left hC hQ) hF.1 hF.2⟩

end HigherAlgebra.Stable.IsTStructure
