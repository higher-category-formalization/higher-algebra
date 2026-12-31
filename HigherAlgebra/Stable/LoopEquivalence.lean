module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import Mathlib.Data.List.TFAE
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SuspensionEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Stability and the loop functor

Higher Algebra, Corollary 1.4.2.27 (pp. 149–150). Let `C` be a pointed quasicategory.
By passing to the opposite quasicategory, the suspension equivalence criterion of
`HigherAlgebra.Stable.SuspensionEquivalence` dualizes to a loop equivalence criterion:
when every arrow in `C` admits a fiber, `C` is stable if and only if its loop functor is
a categorical equivalence.

Combining the suspension and loop criteria with the existence of finite limits and finite
colimits in stable quasicategories yields the three-way equivalence (`isStable_tfae_suspension_loop`):
1. `C` is stable;
2. `C` admits finite colimits and every suspension functor `Σ_C : C → C` is a categorical
   equivalence;
3. `C` admits finite limits (`AdmitsFiniteColimits C.op`) and every loop functor `Ω_C : C → C`
   is a categorical equivalence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The loop functor of a stable quasicategory is a categorical equivalence. -/
theorem IsStable.categoricalEquivalences_loopFunctor (hC : IsStable C)
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hτ : IsLoopSection τ) :
    SSet.categoricalEquivalences (loopFunctor τ) := by
  have : C.op.Quasicategory := quasicategory_op
  have h := (isStable_op_iff.mpr hC).categoricalEquivalences_suspension
    hτ.isSuspensionSection_oppositeSection
  rw [suspension_oppositeSection] at h
  exact (SSet.categoricalEquivalences_op_iff (loopFunctor τ)).mp h

/-- Let `C` be a pointed quasicategory in which all arrows have fibers. If the loop functor of `C`
is a categorical equivalence, then `C` is stable. -/
theorem isStable_of_categoricalEquivalences_loopFunctor (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hτ : IsLoopSection τ)
    (he : SSet.categoricalEquivalences (loopFunctor τ)) : IsStable C := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨z, hz⟩ := hC
  have hCop : IsPointed C.op := ⟨_, (isZero_op_iff z).mpr hz⟩
  have hCofOp : ∀ g : (Δ[1] : SSet.{u}) ⟶ C.op, HasCofiber g := by
    intro g
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨σ, hσ, e⟩ := h f
    exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).mpr hσ,
      (squareTopEdge_oppositeSquare σ).trans (congrArg oppositeEdge e)⟩
  refine isStable_op_iff.mp (isStable_of_categoricalEquivalences_suspension hCop hCofOp
    hτ.isSuspensionSection_oppositeSection ?_)
  rw [suspension_oppositeSection]
  exact (SSet.categoricalEquivalences_op_iff (loopFunctor τ)).mpr he

/-- A pointed quasicategory in which all arrows have fibers is stable if and only if its loop
functor is a categorical equivalence. -/
theorem isStable_iff_categoricalEquivalences_loopFunctor (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hτ : IsLoopSection τ) :
    IsStable C ↔ SSet.categoricalEquivalences (loopFunctor τ) :=
  ⟨fun hs => hs.categoricalEquivalences_loopFunctor hτ,
    isStable_of_categoricalEquivalences_loopFunctor hC h hτ⟩

/-- A pointed quasicategory is stable if and only if it admits finite colimits and every suspension
functor is a categorical equivalence. -/
theorem isStable_iff_admitsFiniteColimits_and_categoricalEquivalences_suspension
    (hC : IsPointed C) :
    IsStable C ↔ AdmitsFiniteColimits C ∧
      ∀ s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsSuspensionSection s →
        SSet.categoricalEquivalences (suspension s) := by
  refine ⟨fun h => ⟨h.admitsFiniteColimits, fun _ hs => h.categoricalEquivalences_suspension hs⟩,
    fun ⟨hColim, hSusp⟩ => ?_⟩
  have hCof : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f :=
    hasCofiber_of_admitsPushouts hC (fun p => hColim _ p)
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC hCof
  exact isStable_of_categoricalEquivalences_suspension hC hCof hs (hSusp s hs)

/-- A pointed quasicategory is stable if and only if it admits finite limits and every loop functor
is a categorical equivalence. -/
theorem isStable_iff_admitsFiniteLimits_and_categoricalEquivalences_loopFunctor
    (hC : IsPointed C) :
    IsStable C ↔ AdmitsFiniteColimits C.op ∧
      ∀ t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsLoopSection t →
        SSet.categoricalEquivalences (loopFunctor t) := by
  have : C.op.Quasicategory := quasicategory_op
  refine ⟨fun h => ⟨(isStable_op_iff.mpr h).admitsFiniteColimits,
      fun _ ht => h.categoricalEquivalences_loopFunctor ht⟩,
    fun ⟨hLim, hLoop⟩ => ?_⟩
  obtain ⟨z, hz⟩ := hC
  have hCop : IsPointed C.op := ⟨_, (isZero_op_iff z).mpr hz⟩
  have hCofOp : ∀ g : (Δ[1] : SSet.{u}) ⟶ C.op, HasCofiber g :=
    hasCofiber_of_admitsPushouts hCop (fun p => hLim _ p)
  have hFib : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f := fun f => by
    obtain ⟨σ, hσ, ht⟩ := hCofOp (oppositeEdge f)
    obtain ⟨τ, rfl⟩ := oppositeSquare_surjective σ
    refine ⟨τ, (isCofiberSequence_oppositeSquare_iff τ).mp hσ, ?_⟩
    have : SSet.opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
    exact SSet.opFunctor.map_injective
      ((cancel_epi _).mp ((squareTopEdge_oppositeSquare τ).symm.trans ht))
  obtain ⟨t, ht⟩ := exists_isLoopSection ⟨z, hz⟩ hFib
  exact isStable_of_categoricalEquivalences_loopFunctor ⟨z, hz⟩ hFib ht (hLoop t ht)

/-- **Higher Algebra, Corollary 1.4.2.27 (pp. 149–150).** For a pointed quasicategory `C`, the
following are equivalent:
1. `C` is stable;
2. `C` admits finite colimits and every suspension functor is a categorical equivalence;
3. `C` admits finite limits and every loop functor is a categorical equivalence. -/
theorem isStable_tfae_suspension_loop (hC : IsPointed C) :
    [IsStable C,
     AdmitsFiniteColimits C ∧
       ∀ s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsSuspensionSection s →
         SSet.categoricalEquivalences (suspension s),
     AdmitsFiniteColimits C.op ∧
       ∀ t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsLoopSection t →
         SSet.categoricalEquivalences (loopFunctor t)].TFAE := by
  tfae_have 1 ↔ 2 := isStable_iff_admitsFiniteColimits_and_categoricalEquivalences_suspension hC
  tfae_have 1 ↔ 3 := isStable_iff_admitsFiniteLimits_and_categoricalEquivalences_loopFunctor hC
  tfae_finish

end HigherAlgebra.Stable
