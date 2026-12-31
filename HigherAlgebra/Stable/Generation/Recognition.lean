module

public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Stable.TStructureLocalization
import HigherAlgebra.Stable.TExactOpposite
import HigherAlgebra.Stable.TStructureOpposite
import HigherAlgebra.Stable.HeartFunctors
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.TruncationFiniteProducts

/-!
# Recognition of the nonnegative half of a t-structure

In HA 1.4.4.11(1) the inclusion is a left adjoint by presentability. Its opposite is
therefore a reflective inclusion. Apply HA 1.2.1.16 to this reflection and reverse
the resulting t-structure after shifting its truncation pair by −1. The local
objects become the nonnegative half, and the kernel consists of the objects
in degrees at most −1.
-/

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet (opFunctor opObjEquiv Edge)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Stable.Generation

variable {C : SSet.{v}} [C.Quasicategory]

private theorem recognitionOfReflection (st : IsStable C) (P : ObjectProperty C.HomotopyCategory)
    (hp : P.IsClosedUnderIsomorphisms)
    (ext : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    {F : C.op ⟶ (fullSubcategory C.op (oppositeObjectProperty P) : SSet.{v})}
    (adj : IsQuasicategoryLeftAdjoint F (fullSubcategory C.op (oppositeObjectProperty P)).ι) :
    ∃! Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hop : (oppositeObjectProperty P).IsClosedUnderIsomorphisms :=
    isClosedUnderIsomorphisms_oppositeObjectProperty_iff.mpr hp
  let L := F ≫ (fullSubcategory C.op (oppositeObjectProperty P)).ι
  have loc : IsLocalizationEndofunctor L := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory adj
  have image : essentialImageProperty L = oppositeObjectProperty P :=
    essentialImageProperty_of_leftAdjoint_fullSubcategory adj
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion L).out 1 3).mp loc
  have st' := isStable_op_iff.mpr st
  obtain ⟨τ, hτ⟩ := exists_isLoopSection st'.1 st'.hasFiber
  have key := (tfae_isTStructure_kernelProperty st' hη hτ).out 3 5
  rw [image] at key
  have closed : ∀ {a x b : C.op _⦋0⦌} {f : Edge a x} {g : Edge x b},
      HasFiberSequence f g → oppositeObjectProperty P (mk a) →
      oppositeObjectProperty P (mk b) → oppositeObjectProperty P (mk x) := by
    rintro a x b f g ⟨σ, z, p, q, hσ, hs⟩ ha hb
    obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
    obtain ⟨ρ, rfl⟩ := oppositeSquare_surjective σ
    have hρ := (st.isFiberSequence_iff_isCofiberSequence ρ).mpr
      ((isFiberSequence_oppositeSquare_iff ρ).mp hσ)
    exact (oppositeObjectProperty_mk P _).mpr (ext ρ hρ
      ((oppositeObjectProperty_mk P _).mp hb) ((oppositeObjectProperty_mk P _).mp ha))
  obtain ⟨Q, ⟨hQ, eq⟩, _⟩ := key.mp closed
  have pair := hQ.isTruncationPair_left st'
  rw [eq] at pair
  -- The local objects are the nonpositive half after shifting by −1.
  have dual := isTStructure_of_isTruncationPair st' (pair.shift st' (-1))
  rw [shift_shift st' hop, neg_add_cancel, shift_zero st' hop] at dual
  let R : ObjectProperty C.HomotopyCategory :=
    fun X ↦ shift (kernelProperty L) (-1) (mk (opObjEquiv.symm (objEquiv X)))
  have e : oppositeObjectProperty R = shift (kernelProperty L) (-1) := by
    ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    exact oppositeObjectProperty_mk R x
  rw [← e] at dual
  have t := (isTStructure_oppositeObjectProperty_iff st).mp dual
  refine ⟨_, t, fun Q' ht ↦ ?_⟩
  ext Y
  induction Y using SSet.HomotopyCategory.rec with
  | mk y => rw [(ht.isTruncationPair_right st).right_iff st, (t.isTruncationPair_right st).right_iff st]

/-- In a presentable stable quasicategory, a presentable full subcategory closed
under extensions and small colimits is the nonnegative half of a unique
t-structure (HA 1.4.4.11(1)). -/
public theorem recognition {C : SSet.{u + 1}} [C.Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u + 1} C) (st : IsStable C)
    (P : ObjectProperty C.HomotopyCategory)
    (pres : IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}))
    (col : IsStableUnderSmallColimits.{u, u + 1} P)
    (ext : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))) :
    ∃! Q : ObjectProperty C.HomotopyCategory, IsTStructure P Q := by
  have hp : P.IsClosedUnderIsomorphisms := by
    constructor
    intro X Y e h
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact col.mem_of_iso e h
  let E : SSet.{u + 1} := fullSubcategory C P
  let j : E ⟶ C := (fullSubcategory C P).ι
  let : E.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨R, a⟩ := ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable
    pres hc.1.1 (F := j) (col.preservesSmallColimits_ι hc.2)
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let e := fullSubcategoryOppositeIso P
  have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _ a.op (isQuasicategoryLeftAdjoint_of_iso e)
  rw [show opFunctor.map j = e.hom ≫ (fullSubcategory C.op (oppositeObjectProperty P)).ι
    from (fullSubcategoryOppositeIso_hom_ι P).symm, e.inv_hom_id_assoc] at adj
  exact recognitionOfReflection st P hp ext adj

end HigherAlgebra.Stable.Generation
