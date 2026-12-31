module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.HasLimits
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.NerveColimits
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter5.WellOrderedDiagrams

/-!
# Sequential colimits

A sequence in a quasicategory is a diagram on the nerve of the natural numbers (`sequenceShape`).

* A quasicategory has colimits of sequences exactly when it has colimits of diagrams on the nerve of
  the integers (`hasColimitsOfShape_sequenceShape_iff_int`). The inclusion of the natural numbers in
  the integers is cofinal and has a retraction.
* The nerve of an ordinary category `A` has colimits of sequences exactly when `A` has colimits of
  functors on the natural numbers (`hasColimitsOfShape_sequenceShape_nerve_iff`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Limits

/-- The shape of sequences, the nerve of the natural numbers. -/
abbrev sequenceShape : SSet.{u} := nerve (ULift.{u} ℕ)

/-! ### Diagrams on the integers -/

/-- The inclusion of the natural numbers in the integers, as a map of nerves. -/
@[expose] def natToInt : sequenceShape.{u} ⟶ nerve (ULift.{u} ℤ) :=
  nerveMap (Monotone.functor (f := fun n : ULift.{u} ℕ ↦ (⟨(n.down : ℤ)⟩ : ULift.{u} ℤ))
    fun _ _ h ↦ Int.ofNat_le.2 h)

/-- The inclusion of the natural numbers in the integers is cofinal. -/
theorem isCofinal_natToInt : IsCofinal natToInt.{u} :=
  isCofinal_nerveMap_of_isDirected
    (f := fun n : ULift.{u} ℕ ↦ (⟨(n.down : ℤ)⟩ : ULift.{u} ℤ)) (fun _ _ h ↦ Int.ofNat_le.2 h)
    fun b ↦ ⟨⟨b.down.toNat⟩, Int.self_le_toNat _⟩

/-- A quasicategory has colimits of sequences exactly when it has colimits of diagrams on the nerve
of the integers. -/
theorem hasColimitsOfShape_sequenceShape_iff_int {C : SSet.{u}} [C.Quasicategory] :
    HasColimitsOfShape sequenceShape C ↔ HasColimitsOfShape (nerve (ULift.{u} ℤ)) C := by
  refine ⟨.of_isCofinal isCofinal_natToInt, fun h p ↦ ?_⟩
  let r : nerve (ULift.{u} ℤ) ⟶ sequenceShape.{u} :=
    nerveMap (Monotone.functor (f := fun n : ULift.{u} ℤ ↦ (⟨n.down.toNat⟩ : ULift.{u} ℕ))
      fun _ _ h ↦ Int.toNat_le_toNat h)
  have hr : natToInt ≫ r = 𝟙 _ :=
    nerve_hom_ext_of_vertices fun _ ↦ congrArg ULift.up (Int.toNat_natCast _)
  obtain ⟨q, h₁, h₂⟩ := h (r ≫ p)
  refine ⟨simplicialRightConeFunctor.map natToInt ≫ q, ?_,
    (isCofinal_natToInt.isColimitDiagram_reindex_iff q).2 h₂⟩
  calc simplicialJoinInl _ _ ≫ simplicialRightConeFunctor.map natToInt ≫ q
      = (natToInt ≫ simplicialJoinInl _ Δ[0]) ≫ q :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (simplicialJoinInl_naturality _ _))
    _ = (natToInt ≫ r) ≫ p :=
        (Category.assoc _ _ _).trans
          ((congrArg (natToInt ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
    _ = p := (congrArg (· ≫ p) hr).trans (Category.id_comp p)

/-- The nerve of a category `A` has colimits of sequences exactly when `A` has colimits of functors
on the natural numbers. -/
theorem hasColimitsOfShape_sequenceShape_nerve_iff (A : Type w) [Category.{v} A] :
    HasColimitsOfShape sequenceShape (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape ℕ A := by
  let e : ULift.{max w v} ℕ ≌ ℕ := ULift.orderIso.equivalence
  rw [hasColimitsOfShape_nerve_iff]
  exact ⟨fun _ ↦ Limits.hasColimitsOfShape_of_equivalence e,
    fun _ ↦ Limits.hasColimitsOfShape_of_equivalence e.symm⟩

end HigherAlgebra.Limits
