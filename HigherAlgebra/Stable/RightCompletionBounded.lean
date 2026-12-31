module

public import HigherAlgebra.Stable.BoundedObjects
public import HigherAlgebra.Stable.RightCompletion
import HigherAlgebra.Quasicategories.DiagramsInFullSubcategory
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherAlgebra.Stable.LeftCompletionMap
import HigherAlgebra.Stable.TStructureOpposite

/-!
# The right completion and the right bounded objects

Let `C` be a stable quasicategory with a t-structure. The inclusion of the full subcategory `C⁻` of
the right bounded objects, the union of the classes `C≥n`, induces an isomorphism of the right
completions. Indeed the value at `n` of a diagram in the right completion lies in `C≥-n`, so that
each such diagram has values in `C⁻`.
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

omit [C.Quasicategory] [D.Quasicategory] in
private theorem inverseImage_oppositeObjectProperty (F : C ⟶ D)
    (R : ObjectProperty D.HomotopyCategory) :
    (oppositeObjectProperty R).inverseImage (SSet.mapHomotopyCategory (opFunctor.map F)) =
      oppositeObjectProperty (R.inverseImage (SSet.mapHomotopyCategory F)) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  exact (oppositeObjectProperty_mk R (F.app (op ⦋0⦌) x)).trans
    (oppositeObjectProperty_mk (R.inverseImage (SSet.mapHomotopyCategory F)) x).symm

/-- Let `F` be an exact functor, and suppose that the preimages of the classes `P'` and `Q'` form a
t-structure. Then a diagram satisfies the condition of the right completion exactly when its
composite with `F` does. -/
theorem IsExact.isCotower_comp_iff {P' Q' : ObjectProperty D.HomotopyCategory} {F : C ⟶ D}
    (hF : IsExact F) (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure (P'.inverseImage (SSet.mapHomotopyCategory F))
      (Q'.inverseImage (SSet.mapHomotopyCategory F))) (h' : IsTStructure P' Q')
    {G : intNerve.{u} ⟶ C} :
    IsCotower P' (G ≫ F) ↔ IsCotower (P'.inverseImage (SSet.mapHomotopyCategory F)) G := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have hC' := h.op hC
  rw [← inverseImage_oppositeObjectProperty, ← inverseImage_oppositeObjectProperty] at hC'
  rw [isCotower_iff_isTower hD h'.1, isCotower_iff_isTower hC h.1, Functor.map_comp,
    ← Category.assoc, ← inverseImage_oppositeObjectProperty]
  exact ((isExact_op_iff hC hD).2 hF).isTower_comp_iff (isStable_op_iff.2 hC)
    (isStable_op_iff.2 hD) hC' (h'.op hD)

section Values

omit [C.Quasicategory] [D.Quasicategory]

/-- Let `i` be the functor between right completions given by composition with `F`. It detects the
class of the diagrams with values in `R`, for the preimage of `R` under `F`. -/
theorem rightCompletionClass_inverseImage_iff {P : ObjectProperty C.HomotopyCategory}
    {P' : ObjectProperty D.HomotopyCategory} {F : C ⟶ D}
    {i : (rightCompletion P : SSet.{u}) ⟶ rightCompletion P'}
    (hi : i ≫ (rightCompletion P').ι = (rightCompletion P).ι ≫ (ihom intNerve).map F)
    (R : ObjectProperty D.HomotopyCategory)
    (X : (rightCompletion P : SSet.{u}).HomotopyCategory) :
    rightCompletionClass P (R.inverseImage (SSet.mapHomotopyCategory F)) X ↔
      rightCompletionClass P' R ((SSet.mapHomotopyCategory i).obj X) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  refine rightCompletionClass_iff.trans (Iff.trans (forall_congr' fun n ↦ ?_)
    (rightCompletionClass_iff (x := i.app (op ⦋0⦌) x)).symm)
  have h : (i.app (op ⦋0⦌) x).1 = ((ihom intNerve).map F).app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app hi (op ⦋0⦌)) x
    exact this
  rw [h, towerValue, towerValue, functionSpaceVertexEquiv_symm_ihom_map]
  exact Iff.rfl

end Values

/-- A diagram in the full subcategory of the right bounded objects satisfies the condition of the
right completion exactly when it does as a diagram in `C`. -/
private theorem isCotower_bounded_iff (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q)
    (y : ((ihom intNerve.{u}).obj (fullSubcategory C (bounded P) : SSet.{u})) _⦋0⦌) :
    IsCotower (restrictClass (bounded P) P)
        ((SSet.functionSpaceVertexEquiv intNerve _).symm y) ↔
      IsCotower P ((SSet.functionSpaceVertexEquiv intNerve C).symm
        (((ihom intNerve).map (fullSubcategory C (bounded P)).ι).app (op ⦋0⦌) y)) := by
  have hB := h.isClosedUnderFiberSequences_bounded_left hC
  have : (fullSubcategory C (bounded P) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  rw [functionSpaceVertexEquiv_symm_ihom_map]
  exact ((hB.isExact_ι hC).isCotower_comp_iff (hB.isStable_fullSubcategory hC) hC
    (h.isTStructure_bounded_left hC) h).symm

/-- **The right completion only depends on the right bounded objects.** The inclusion of the right
bounded objects into `C` induces an isomorphism of the right completions. -/
theorem IsTStructure.exists_isIso_rightCompletion_bounded (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) :
    ∃ i : (rightCompletion (restrictClass (bounded P) P) : SSet.{u}) ⟶ rightCompletion P,
      i ≫ (rightCompletion P).ι = (rightCompletion (restrictClass (bounded P) P)).ι ≫
        (ihom intNerve).map (fullSubcategory C (bounded P)).ι ∧ IsIso i := by
  have hr : SSet.Subcomplex.range ((rightCompletion (restrictClass (bounded P) P)).ι ≫
      (ihom intNerve).map (fullSubcategory C (bounded P)).ι) ≤ rightCompletion P :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (isCotower_bounded_iff hC h x.1).1 ((mem_fullSubcategory_obj_zero _ _).1 x.2)
  have hi := SSet.Subcomplex.lift_ι _ hr
  refine ⟨_, hi, isIso_diagrams_fullSubcategory (fun x hx k ↦ ⟨-level k, ?_⟩)
    (isCotower_bounded_iff hC h) hi⟩
  have := hx.1 (level k)
  rwa [intVertex_level] at this

end HigherAlgebra.Stable
