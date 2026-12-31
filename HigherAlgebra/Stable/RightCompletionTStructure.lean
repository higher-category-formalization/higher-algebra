module

public import HigherAlgebra.Stable.BoundedObjects
public import HigherAlgebra.Stable.RightCompletion
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Quasicategories.OppositeFullSubcategory
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherAlgebra.Stable.LeftCompletionComparison
import HigherAlgebra.Stable.LeftCompletionIdempotent
import HigherAlgebra.Stable.LeftCompletionMap
import HigherAlgebra.Stable.TExactOpposite
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.TStructureOpposite
import HigherToposTheory.Chapter5.HomotopicCones

/-!
# The t-structure on the right completion

Let `C` be a stable quasicategory with a t-structure. The right completion of `C` is stable, the
diagrams with values in `C≥0` and those with values in `C≤0` form a t-structure on it, and it is
right complete. The canonical functors from `C` to its right completion are equivalent to each
other. Each of them is t-exact, and it restricts to an equivalence on `C≥0` and to one on the full
subcategory of the right bounded objects.

All results follow from those for the left completion. The opposite of the right completion of `C`
is isomorphic to the left completion of the opposite of `C`, and this isomorphism respects the
t-structures and the canonical functors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (opFunctor)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory}

/-- For an exact functor between stable quasicategories, an object lies in some shift of the
preimage of a class `R` exactly when its image lies in some shift of `R`. -/
theorem IsExact.bounded_inverseImage {F : C ⟶ D} (hF : IsExact F) (hC : IsStable C)
    (hD : IsStable D) {R : ObjectProperty D.HomotopyCategory} (hR : R.IsClosedUnderIsomorphisms) :
    bounded (R.inverseImage (SSet.mapHomotopyCategory F)) =
      (bounded R).inverseImage (SSet.mapHomotopyCategory F) := by
  ext X
  simp only [bounded, shift_inverseImage hC hD hF hR]
  exact Iff.rfl

/-- The classes of diagrams with values in `R` correspond to each other under the isomorphism
`rightCompletionOpIso`. -/
private theorem inverseImage_leftCompletionClass (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) (R : ObjectProperty C.HomotopyCategory) :
    (leftCompletionClass (oppositeObjectProperty P) (oppositeObjectProperty R)).inverseImage
      (SSet.mapHomotopyCategory (rightCompletionOpIso hC hP).hom) =
        oppositeObjectProperty (rightCompletionClass P R) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  rw [oppositeObjectProperty_mk]
  exact leftCompletionClass_rightCompletionOpIso hC hP R x

/-- **The right completion is stable.** -/
theorem IsTStructure.isStable_rightCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsStable (rightCompletion P : SSet.{u}) := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [← isStable_op_iff, isStable_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (rightCompletionOpIso hC h.1).hom)]
  exact (h.op hC).isStable_leftCompletion (isStable_op_iff.2 hC)

/-- **The t-structure on the right completion.** The diagrams with values in `P` and those with
values in `Q` are the two classes of a t-structure on the right completion. -/
theorem IsTStructure.isTStructure_rightCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsTStructure (rightCompletionClass P P) (rightCompletionClass P Q) := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [← isTStructure_oppositeObjectProperty_iff (h.isStable_rightCompletion hC),
    ← inverseImage_leftCompletionClass hC h.1, ← inverseImage_leftCompletionClass hC h.1]
  exact ((h.op hC).isTStructure_leftCompletion (isStable_op_iff.2 hC)).inverseImage
    ((h.op hC).isStable_leftCompletion (isStable_op_iff.2 hC))
      (SSet.categoricalEquivalences.of_isIso _)

/-- The isomorphism `rightCompletionOpIso` is t-exact. -/
private theorem isTExact_rightCompletionOpIso (hC : IsStable C) (h : IsTStructure P Q) :
    IsTExact (oppositeObjectProperty (rightCompletionClass P Q))
      (oppositeObjectProperty (rightCompletionClass P P))
      (leftCompletionClass (oppositeObjectProperty P) (oppositeObjectProperty Q))
      (leftCompletionClass (oppositeObjectProperty P) (oppositeObjectProperty P))
      (rightCompletionOpIso hC h.1).hom := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [← inverseImage_leftCompletionClass hC h.1, ← inverseImage_leftCompletionClass hC h.1]
  exact ⟨.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _), fun _ ↦ ⟨id, id⟩⟩

/-- **The right completion is right complete.** -/
theorem IsTStructure.isRightComplete_rightCompletion (hC : IsStable C) (h : IsTStructure P Q) :
    IsRightComplete (rightCompletionClass P P) := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hC' := isStable_op_iff.2 hC
  have hK := h.isStable_rightCompletion hC
  have hT := h.isTStructure_rightCompletion hC
  rw [isRightComplete_iff_isLeftComplete_op hK hT.1,
    (isTExact_rightCompletionOpIso hC h).isLeftComplete_iff
      (SSet.categoricalEquivalences.of_isIso _) (isStable_op_iff.2 hK)
      ((h.op hC).isStable_leftCompletion hC') (hT.op hK)
      ((h.op hC).isTStructure_leftCompletion hC')]
  exact (h.op hC).isLeftComplete_leftCompletion hC'

/-- A stable quasicategory with a t-structure has a canonical functor to its right completion. -/
theorem IsTStructure.exists_isRightCompletionFunctor (hC : IsStable C) (h : IsTStructure P Q) :
    ∃ θ : C ⟶ rightCompletion P, IsRightCompletionFunctor P θ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨θ', hθ'⟩ := (h.op hC).exists_isLeftCompletionFunctor (isStable_op_iff.2 hC)
  obtain ⟨θ, rfl⟩ := exists_opFunctor_map_comp_rightCompletionOpIso hC h.1 θ'
  exact ⟨θ, (isRightCompletionFunctor_iff hC h.1 θ).2 hθ'⟩

namespace IsRightCompletionFunctor

variable {θ θ' : C ⟶ rightCompletion P}

/-- Any two canonical functors to the right completion are equivalent. -/
theorem areHomotopic (hC : IsStable C) (h : IsTStructure P Q) (hθ : IsRightCompletionFunctor P θ)
    (hθ' : IsRightCompletionFunctor P θ') : AreHomotopic θ θ' := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : C.op.Quasicategory := quasicategory_op
  have H := (((isRightCompletionFunctor_iff hC h.1 θ).1 hθ).areHomotopic (isStable_op_iff.2 hC)
    (h.op hC) ((isRightCompletionFunctor_iff hC h.1 θ').1 hθ')).comp_right
      (rightCompletionOpIso hC h.1).inv
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.comp_id] at H
  exact AreHomotopic.of_opFunctor_map H

/-- A canonical functor to the right completion is t-exact. -/
theorem isTExact (hC : IsStable C) (h : IsTStructure P Q) (hθ : IsRightCompletionFunctor P θ) :
    IsTExact P Q (rightCompletionClass P P) (rightCompletionClass P Q) θ := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have H := ((isRightCompletionFunctor_iff hC h.1 θ).1 hθ).isTExact (isStable_op_iff.2 hC)
    (h.op hC)
  refine .of_vertices ((isExact_op_iff hC (h.isStable_rightCompletion hC)).1 ?_) (fun x hx ↦
    (leftCompletionClass_rightCompletionOpIso hC h.1 P _).1
      (H.right ((oppositeObjectProperty_mk P x).2 hx))) fun x hx ↦
    (leftCompletionClass_rightCompletionOpIso hC h.1 Q _).1
      (H.left ((oppositeObjectProperty_mk Q x).2 hx))
  have := H.1.comp (.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (rightCompletionOpIso hC h.1).inv))
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- **The right completion does not change the class `P`.** A canonical functor to the right
completion restricts to an equivalence from the full subcategory on `P` to the full subcategory on
the diagrams with values in `P`. -/
theorem exists_categoricalEquivalences_left (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsRightCompletionFunctor P θ) :
    ∃ θ₀ : (fullSubcategory C P : SSet.{u}) ⟶
        (fullSubcategory (rightCompletion P : SSet.{u}) (rightCompletionClass P P) : SSet.{u}),
      θ₀ ≫ (fullSubcategory _ (rightCompletionClass P P)).ι = (fullSubcategory C P).ι ≫ θ ∧
        SSet.categoricalEquivalences θ₀ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨g, hg, hg'⟩ := ((isRightCompletionFunctor_iff hC h.1 θ).1
    hθ).exists_categoricalEquivalences_right (isStable_op_iff.2 hC) (h.op hC)
  exact exists_fullSubcategory_restriction_of_op (Iso.refl _) (rightCompletionOpIso hC h.1)
    (Category.id_comp _).symm (fun x ↦ (oppositeObjectProperty_mk P x).symm)
    (fun x ↦ (leftCompletionClass_rightCompletionOpIso hC h.1 P x).symm) hg hg'

/-- **The right completion does not change the right bounded objects.** A canonical functor from a
stable quasicategory with a t-structure to its right completion restricts to an equivalence between
the full subcategories of the right bounded objects. -/
theorem exists_categoricalEquivalences_bounded (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsRightCompletionFunctor P θ) :
    ∃ θ₁ : (fullSubcategory C (bounded P) : SSet.{u}) ⟶
        (fullSubcategory (rightCompletion P : SSet.{u}) (bounded (rightCompletionClass P P)) :
          SSet.{u}),
      θ₁ ≫ (fullSubcategory _ (bounded (rightCompletionClass P P))).ι =
        (fullSubcategory C (bounded P)).ι ≫ θ ∧ SSet.categoricalEquivalences θ₁ := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (rightCompletion P : SSet.{u}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (leftCompletion (oppositeObjectProperty P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hC' := isStable_op_iff.2 hC
  have hK := h.isStable_rightCompletion hC
  have hT := h.isTStructure_rightCompletion hC
  obtain ⟨g, hg, hg'⟩ := ((isRightCompletionFunctor_iff hC h.1 θ).1
    hθ).exists_categoricalEquivalences_bounded hC' (h.op hC)
  refine exists_fullSubcategory_restriction_of_op (Iso.refl _) (rightCompletionOpIso hC h.1)
    (Category.id_comp _).symm (fun x ↦ ?_) (fun x ↦ ?_) hg hg'
  · rw [bounded_oppositeObjectProperty hC h.1]
    exact (oppositeObjectProperty_mk (bounded P) x).symm
  · rw [← oppositeObjectProperty_mk (bounded (rightCompletionClass P P)),
      ← bounded_oppositeObjectProperty hK hT.1,
      ← inverseImage_leftCompletionClass hC h.1,
      (isTExact_rightCompletionOpIso hC h).1.bounded_inverseImage (isStable_op_iff.2 hK)
        ((h.op hC).isStable_leftCompletion hC') ((h.op hC).isTStructure_leftCompletion hC').2.1]
    exact Iff.rfl

/-- Let `x` be a right bounded object. If all values of the diagram `θ x` lie in a class `R` that is
closed under isomorphisms, then `x` lies in `R`. -/
theorem prop_of_rightCompletionClass (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsRightCompletionFunctor P θ) {R : ObjectProperty C.HomotopyCategory}
    (hR : R.IsClosedUnderIsomorphisms) {x : C _⦋0⦌} (hx : bounded P (mk x))
    (hx' : rightCompletionClass P R (mk (θ.app (op ⦋0⦌) x))) : R (mk x) := by
  have : C.op.Quasicategory := quasicategory_op
  refine (oppositeObjectProperty_mk R x).1 (((isRightCompletionFunctor_iff hC h.1 θ).1
    hθ).prop_of_leftCompletionClass (isClosedUnderIsomorphisms_oppositeObjectProperty_iff.2 hR) ?_
      ((leftCompletionClass_rightCompletionOpIso hC h.1 R _).2 hx'))
  rw [bounded_oppositeObjectProperty hC h.1]
  exact (oppositeObjectProperty_mk (bounded P) x).2 hx

/-- The restriction of a canonical functor to the right bounded objects preserves and detects both
classes of the t-structure. -/
theorem restrictClass_iff_of_comp_ι_eq (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsRightCompletionFunctor P θ) {θ₁ : (fullSubcategory C (bounded P) : SSet.{u}) ⟶
      (fullSubcategory (rightCompletion P : SSet.{u}) (bounded (rightCompletionClass P P)) :
        SSet.{u})}
    (e : θ₁ ≫ (fullSubcategory _ (bounded (rightCompletionClass P P))).ι =
      (fullSubcategory C (bounded P)).ι ≫ θ)
    (X : (fullSubcategory C (bounded P) : SSet.{u}).HomotopyCategory) :
    (restrictClass (bounded P) P X ↔
        restrictClass (bounded (rightCompletionClass P P)) (rightCompletionClass P P)
          ((SSet.mapHomotopyCategory θ₁).obj X)) ∧
      (restrictClass (bounded P) Q X ↔
        restrictClass (bounded (rightCompletionClass P P)) (rightCompletionClass P Q)
          ((SSet.mapHomotopyCategory θ₁).obj X)) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
  have e₁ : (θ₁.app (op ⦋0⦌) x).1 = θ.app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) x
    exact this
  have key {R : ObjectProperty C.HomotopyCategory} (hR : R.IsClosedUnderIsomorphisms)
      (hR' : R (mk x.1) → rightCompletionClass P R (mk (θ.app (op ⦋0⦌) x.1))) :
      R (mk x.1) ↔ rightCompletionClass P R (mk (θ₁.app (op ⦋0⦌) x).1) := by
    rw [e₁]
    exact ⟨hR', hθ.prop_of_rightCompletionClass hC h hR hx⟩
  exact ⟨key h.1 (hθ.isTExact hC h).left, key h.2.1 (hθ.isTExact hC h).right⟩

end IsRightCompletionFunctor

end HigherAlgebra.Stable
