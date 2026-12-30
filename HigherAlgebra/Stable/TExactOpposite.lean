module

public import HigherAlgebra.Stable.BoundedObjects
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.TStructureOpposite

/-!
# Opposites of t-structures, bounded objects and t-exact functors

Let `C` be a stable quasicategory. The shifts of a class `R` of objects are, in the opposite order,
the shifts of `R` in the opposite of `C`. So `P` and `Q` are the classes `C≥0` and `C≤0` of a
t-structure on `C` exactly when `Q` and `P` are the classes `≥0` and `≤0` of a t-structure on the
opposite of `C` (`isTStructure_oppositeObjectProperty_iff`). The class `bounded R`, the union of all
shifts, is the same in `C` and in its opposite (`bounded_oppositeObjectProperty`). A functor is
t-exact exactly when its opposite is t-exact for the two classes in the reversed order
(`isTExact_op_iff`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open SSet (opFunctor)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- The classes `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on a stable
quasicategory `C` exactly when `Q` and `P` are the classes `≥0` and `≤0` of a t-structure on the
opposite of `C`. -/
theorem isTStructure_oppositeObjectProperty_iff (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} :
    IsTStructure (oppositeObjectProperty Q) (oppositeObjectProperty P) ↔ IsTStructure P Q := by
  refine ⟨fun h ↦ ?_, .op hC⟩
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  have hC' := isStable_op_iff.2 hC
  let F : C ⟶ C.op.op := (SSet.opFunctorCompOpFunctorIso.app C).inv
  have e (R : ObjectProperty C.HomotopyCategory) :
      (oppositeObjectProperty (oppositeObjectProperty R)).inverseImage
        (SSet.mapHomotopyCategory F) = R := by
    ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    exact (oppositeObjectProperty_mk _ _).trans (oppositeObjectProperty_mk R x)
  have := (h.op hC').inverseImage (isStable_op_iff.2 hC')
    (SSet.categoricalEquivalences.of_isIso F)
  rwa [e, e] at this

/-- The objects of the opposite quasicategory that lie in some shift of the class `R` are the
objects of `C` that lie in some shift of `R`. -/
theorem bounded_oppositeObjectProperty (hC : IsStable C) {R : ObjectProperty C.HomotopyCategory}
    (hR : R.IsClosedUnderIsomorphisms) :
    bounded (oppositeObjectProperty R) = oppositeObjectProperty (bounded R) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  simp only [bounded, oppositeObjectProperty_mk, shift_oppositeObjectProperty hC hR]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by rwa [neg_neg]⟩⟩

/-- A functor between stable quasicategories is t-exact exactly when its opposite is t-exact. The
two classes of a t-structure change places in the opposite quasicategory. -/
theorem isTExact_op_iff (hC : IsStable C) (hD : IsStable D)
    {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
    {F : C ⟶ D} :
    IsTExact (oppositeObjectProperty Q) (oppositeObjectProperty P) (oppositeObjectProperty Q')
      (oppositeObjectProperty P') (opFunctor.map F) ↔ IsTExact P Q P' Q' F := by
  refine ⟨fun h ↦ .of_vertices ((isExact_op_iff hC hD).1 h.1) (fun x hx ↦ ?_) fun x hx ↦ ?_,
    fun h ↦ .of_vertices ((isExact_op_iff hC hD).2 h.1) (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · exact (oppositeObjectProperty_mk P' _).1 (h.right ((oppositeObjectProperty_mk P x).2 hx))
  · exact (oppositeObjectProperty_mk Q' _).1 (h.left ((oppositeObjectProperty_mk Q x).2 hx))
  all_goals
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    rw [oppositeObjectProperty_mk] at hx
  · exact (oppositeObjectProperty_mk Q' _).2 (h.right hx)
  · exact (oppositeObjectProperty_mk P' _).2 (h.left hx)

end HigherAlgebra.Stable
