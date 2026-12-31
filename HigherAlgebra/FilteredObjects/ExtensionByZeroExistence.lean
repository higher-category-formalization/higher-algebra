module

public import HigherAlgebra.FilteredObjects.ExtensionByZero
public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Pointed.FiberPullbacks

/-!
# Existence of extensions by zero

Consider the functors from the integers to a pointed quasicategory which are zero at the negative
integers. Restriction to the natural numbers is a trivial Kan fibration from these functors to all
functors (`trivialKanFibrations_sequenceToInt`), because they are the left Kan extensions from the
natural numbers. Indeed, the values of a left Kan extension at the negative integers are colimits
over the empty category, so they are initial objects.

In particular every sequence `E` has an extension by zero to the integers
(`exists_isExtensionByZero`).
-/

public section

open CategoryTheory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension (inducedCommaCone)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor from the integers is zero at the negative integers. -/
@[expose] def IsZeroOnNegatives (D : nerve (ULift.{u} ℤ) ⟶ C) : Prop :=
  ∀ n : ℤ, n < 0 → IsZero C (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩))

private abbrev toInt : AsSmall.{u} ℕ ⥤ ULift.{u} ℤ :=
  AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦ (⟨n⟩ : ULift.{u} ℤ)) fun _ _ h ↦
    Int.ofNat_le.2 h

private abbrev nonneg : ObjectProperty (nerve (ULift.{u} ℤ)).HomotopyCategory :=
  fun x ↦ 0 ≤ ((HomotopyCategory.objEquiv x).obj 0).down

private theorem isFullInclusion_toInt : IsFullInclusion toInt.{u} nonneg where
  full := ⟨fun {a b} f ↦
    ⟨⟨homOfLE (Int.ofNat_le.1 (show toInt.obj a ≤ toInt.obj b from leOfHom f))⟩,
      Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun _ ↦ ULift.ext (Subsingleton.elim _ _)⟩
  injective _ _ h := ULift.ext (Int.ofNat_inj.1 (congrArg ULift.down h))
  property_iff n := ⟨fun hn ↦ ⟨⟨n.down.toNat⟩, ULift.ext (Int.toNat_of_nonneg hn)⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ Int.natCast_nonneg (ULift.down k)⟩

private theorem hasInitialFactorizations_empty {d : ULift.{u} ℤ} (hd : d.down < 0) :
    HasInitialFactorizations nonneg (Functor.empty (CostructuredArrow toInt.{u} d)) :=
  fun x hx f ↦ absurd (le_trans (show 0 ≤ x.down from hx) (show x ≤ d from leOfHom f))
    (not_le.2 hd)

private noncomputable def isInitialNerveEmpty :
    Limits.IsInitial (nerve (Discrete PEmpty.{u + 1})) :=
  .ofUniqueHom
    (fun _ ↦
      { app _ := ↾fun x ↦ (x.obj 0).as.elim
        naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ (x.obj 0).as.elim })
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.obj 0).as.elim

private theorem isPointwiseLeftKan_iff (hC : IsPointed C) (D : nerve (ULift.{u} ℤ) ⟶ C) :
    IsPointwiseLeftKan nonneg D ↔ IsZeroOnNegatives D := by
  have key {n : ℤ} (hn : n < 0) : IsColimitDiagram (inducedCommaCone nonneg D (nerveVertex ⟨n⟩)) ↔
      IsZero C (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩)) := by
    rw [isColimitDiagram_inducedCommaCone_iff isFullInclusion_toInt.property
      (hasInitialFactorizations_empty (d := ⟨n⟩) hn), isColimitDiagram_iff_isInitial_of_isInitial
        isInitialNerveEmpty, ← Category.assoc, inr_costructuredCone, SSet.const_comp,
        SSet.yonedaEquiv_const]
    exact ⟨isZero_of_isInitial hC, fun h ↦ h.1⟩
  rw [isPointwiseLeftKan_iff_forall]
  exact ⟨fun h n hn ↦ (key hn).1 (h ⟨n⟩ (not_le.2 hn)),
    fun h n hn ↦ (key (not_le.1 hn)).2 (h n.down (not_le.1 hn))⟩

private theorem trivialKanFibrations_restrict (hC : IsPointed C) : trivialKanFibrations
    (restrictFunctors sequenceToInt.{u} (P := IsZeroOnNegatives (C := C)) (Q := fun _ ↦ True)
      fun _ _ ↦ trivial) := by
  obtain ⟨z, hz⟩ := id hC
  exact isFullInclusion_toInt.trivialKanFibrations_restrictFunctors
    (fun D ↦ by rw [isPointwiseLeftKan_iff hC, and_true]) fun E _ d hd ↦
      ⟨_, _, _, hasInitialFactorizations_empty (not_le.1 hd), SSet.const z,
        isInitialNerveEmpty.hom_ext _ _,
        (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveEmpty _).2 (by
          rw [SSet.comp_const, SSet.yonedaEquiv_const]
          exact hz.1)⟩

/-- Let `C` be a pointed quasicategory. Restriction to the natural numbers is a trivial Kan
fibration from the functors on the integers which are zero at the negative integers. -/
theorem trivialKanFibrations_sequenceToInt (hC : IsPointed C) :
    trivialKanFibrations ((functorSubcategory _ C IsZeroOnNegatives).ι ≫
      (pre sequenceToInt.{u}).app C) := by
  have := isIso_functorSubcategory_ι (K := smallNerve.{u} ℕ) (C := C) (R := fun _ ↦ True)
    fun _ ↦ trivial
  rw [← restrictFunctors_ι (Q := fun _ ↦ True) _ fun _ _ ↦ trivial]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_restrict hC)
    (trivialKanFibrations.of_isIso _)

/-- A functor from the natural numbers to a pointed quasicategory has an extension by zero to the
integers. -/
theorem exists_isExtensionByZero (hC : IsPointed C) (E : smallNerve.{u} ℕ ⟶ C) :
    ∃ D, IsExtensionByZero E D := by
  obtain ⟨D, hD, h⟩ :=
    exists_extension_of_trivialKanFibrations (trivialKanFibrations_restrict hC) E trivial
  exact ⟨D, h, fun hn ↦ hD _ hn⟩

end HigherAlgebra.FilteredObjects
