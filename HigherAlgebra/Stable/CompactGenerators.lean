module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LocalizedCofibers
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.AccessibleFunctorSmallData
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.PresentableRightLimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-!
# Detecting zero objects by compact objects

By HTT 5.3.4.15 the κ-compact objects are closed under finite colimits. Applying the
contractibility criterion in the opposite category upgrades uniqueness of maps from these
objects in the homotopy category to contractibility of the corresponding mapping spaces.
Writing the target as a colimit of κ-compact objects then gives contractibility of its
endomorphism space.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.AccessibleFunctorSmallData (kappaCompactProperty)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (leftMappingSpace IsKappaSmall)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- A finite limit in the opposite category gives a κ-small colimit in `C`. -/
private theorem isStableUnderFiniteLimits_opposite_kappaCompact {κ : Cardinal.{u}}
    (h : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsStableUnderFiniteLimits (oppositeObjectProperty
      (kappaCompactProperty.{u + 1, u, u} C κ)) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : C.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hop (x : C.op _⦋0⦌) :
      oppositeObjectProperty (kappaCompactProperty.{u + 1, u, u} C κ) (mk x) ↔
        IsKappaCompactObject.{u + 1, u, u} κ (SSet.opObjEquiv x) := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    exact oppositeObjectProperty_mk _ _
  intro K _ q hq hK
  let e : C.op.op ≅ C := SSet.opFunctorCompOpFunctorIso.app C
  let r := oppositeLimitConeDiagram q ≫ e.hom
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) _).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  have hs : IsKappaSmall K.op κ := (isKappaSmall_op_iff _ _).2
    (hasCardinalLT_of_finite _ κ h.isRegular.aleph0_le)
  have hv (k : K.op _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ
      ((simplicialRightConeDiagram.app K.op ≫ r).app (op ⦋0⦌) k) := by
    dsimp only [r]
    rw [← Category.assoc, oppositeLimitConeDiagram_diagram]
    exact (hop _).1 (hK (SSet.opObjEquiv k))
  have hc := hr.isKappaCompactObject_of_vertexwise h hs hv
  rw [SSet.yonedaEquiv_comp] at hc
  change IsKappaCompactObject.{u + 1, u, u} κ (e.hom.app (op ⦋0⦌)
    ((oppositeLimitConeDiagram q).app (op ⦋0⦌) (simplicialRightConeVertex K.op))) at hc
  rw [oppositeLimitConeDiagram_app_vertex] at hc
  exact (hop _).2 hc

/-- In a stable κ-compactly generated quasicategory, the κ-compact objects detect zero
objects in the homotopy category. -/
theorem IsStable.isZero_of_unique_from_kappaCompact (st : IsStable C) {κ : Cardinal.{u}}
    (h : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ) (y : C _⦋0⦌)
    (hy : ∀ x : C _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ x →
      Nonempty (Unique (mk x ⟶ mk y))) : CategoryTheory.Limits.IsZero (mk y) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have st' := isStable_op_iff.2 st
  have vanish (x : C _⦋0⦌) (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
      IsWeaklyContractible (leftMappingSpace x y) := by
    refine (isWeaklyContractible_leftMappingSpace_op_iff x y).1
      (isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits st'.exists_isInfinityLimit
        (isStableUnderFiniteLimits_opposite_kappaCompact h.2.1) (fun w hw ↦ ?_)
        ((oppositeObjectProperty_mk _ _).2 hx))
    obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective w
    rw [oppositeObjectProperty_mk] at hw
    let : Unique (mk w ⟶ mk y) := (hy w hw).some
    exact ⟨(ToposShape.opHomEquiv w y).symm.unique⟩
  obtain ⟨_, _, _, _, _, _, cp, gen⟩ := h.2
  obtain ⟨J, _, _, d, c, hd, hcol, ⟨i⟩⟩ := gen y
  have hm : IsWeaklyContractible
      (leftMappingSpace (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) y) := by
    rw [app_simplicialRightConeVertex, colimitConeApex_eq_app_coneApex]
    refine ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
      c hcol y ?_
    intro k
    rw [hd]
    exact vanish _ (cp (d.app _ k))
  obtain ⟨hu⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible hm
  exact isZero_homotopyCategory_mk
    (st.isZero_of_subsingleton (Iso.homCongr i.symm (Iso.refl (mk y))).subsingleton)

end HigherAlgebra.Stable
