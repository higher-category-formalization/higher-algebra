module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LocalizedCofibers
import HigherAlgebra.Stable.TStructureLocalization
import HigherAlgebra.Stable.TruncationSequence

/-!
# Fiber sequences and mapping spaces

Let `A` be a class of objects of a stable quasicategory that contains the suspensions of its
objects, and let `w` be an object such that all maps from the objects of `A` to `w` in the homotopy
category are zero. Then the mapping spaces from the objects of `A` to `w` are contractible. Hence
for a fiber sequence `a ⟶ x ⟶ b` with `a` in `A` the maps from `b` to `w` and the maps from `x` to
`w` form equivalent mapping spaces.

The objects `w` with this property are closed under finite limits
(`isStableUnderFiniteLimits_of_subsingleton_hom`), so the first statement follows from the case of
the homotopy category.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (IsFinal IsZero exists_edge_of_homotopyCategory_hom
  leftMappingSpace)
open HigherToposTheory.LocalEquivalences (isIso_nativePrecomposition_iff_representedEdge
  nativePrecomposition)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {A : ObjectProperty C.HomotopyCategory}

/-- Let `A` be a class of objects that contains the suspensions of its objects. If an object `w`
receives at most one map from each object of `A` in the homotopy category, then the mapping spaces
from the objects of `A` to `w` are contractible. -/
theorem IsStable.isWeaklyContractible_leftMappingSpace (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) {a w : C _⦋0⦌}
    (ha : A (mk a)) (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ mk w)) :
    IsWeaklyContractible (leftMappingSpace a w) := by
  refine isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits
    hC.exists_isInfinityLimit (isStableUnderFiniteLimits_of_subsingleton_hom hC hA)
      (fun v hv ↦ ?_) hw
  have := hv a ha
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz a
  obtain ⟨e'⟩ := nonempty_edge_of_isZero_left hz v
  exact ⟨⟨⟨homMk e ≫ homMk e'⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Let `A` be a class of objects that contains the suspensions of its objects, and let `w` be an
object that receives at most one map from each object of `A` in the homotopy category. For a fiber
sequence `a ⟶ x ⟶ b` with `a` in `A`, composition with `x ⟶ b` gives an equivalence from the
mapping space from `b` to `w` to the mapping space from `x` to `w`. -/
theorem HasFiberSequence.isIso_nativePrecomposition (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y)) {a x b w : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a))
    (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ mk w)) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) :=
  (isIso_nativePrecomposition_iff_representedEdge ..).2
    (hfg.mem_arrowsInvertedBy hC (P := fun W ↦ ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk a ⟶ W))
      (fun _ hz ↦ hC.isWeaklyContractible_leftMappingSpace hA ha hz) w hw)

/-- Let `A` be a class of objects closed under suspensions and loop objects, and let `w` be an
object with at most one map to each object of `A` in the homotopy category. For a fiber sequence
`a ⟶ x ⟶ b` with `a` in `A`, composition with `x ⟶ b` gives an equivalence from the mapping space
from `w` to `x` to the mapping space from `w` to `b`. This is stated in the opposite
quasicategory. -/
theorem HasFiberSequence.isIso_nativePrecomposition_opEdge (hC : IsStable C)
    (hA : ∀ {x y : C _⦋0⦌}, IsSuspension x y → (A (mk x) ↔ A (mk y))) {a x b w : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a))
    (hw : ∀ a : C _⦋0⦌, A (mk a) → Subsingleton (mk w ⟶ mk a)) :
    letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    IsIso (nativePrecomposition (SSet.opObjEquiv.symm w)
      (SSet.yonedaEquiv.symm (opEdge g).edge)) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hC' := isStable_op_iff.2 hC
  obtain ⟨d, k, hk, hd⟩ := (hfg.op hC).exists_rotate_back hC'
  obtain ⟨d, rfl⟩ := SSet.opObjEquiv.symm.surjective d
  refine hk.isIso_nativePrecomposition hC' (A := oppositeObjectProperty A) (fun {x y} hs hx ↦ ?_)
    ((oppositeObjectProperty_mk _ _).2 ((hA ((isSuspension_op_iff hC).1 hd)).1 ha)) fun a ha ↦ ?_
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk] at hx ⊢
    exact (hA ((isSuspension_op_iff hC).1 hs)).2 hx
  · obtain ⟨a, rfl⟩ := SSet.opObjEquiv.symm.surjective a
    exact subsingleton_hom_op_iff.2 (hw a ((oppositeObjectProperty_mk _ _).1 ha))

end HigherAlgebra.Stable
