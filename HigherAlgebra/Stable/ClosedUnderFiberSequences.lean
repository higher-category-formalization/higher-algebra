module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.FullSubcategory
public import HigherAlgebra.Stable.TStructure
-- For the private lemma `exists_lift` on squares in a full subcategory.
import all HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.TStructureInvariance

/-!
# Classes of objects closed under fiber sequences

Let `C` be a stable quasicategory. A class `R` of objects is closed under fiber sequences
(`IsClosedUnderFiberSequences`) if it contains a zero object and, for each fiber sequence whose
middle term is in `R`, contains both of the outer terms or neither of them. Then `R` is closed under
fibers and cofibers, so that the full subcategory on `R` is stable, and its inclusion is exact.

A functor to a full subcategory is exact if its composite with the inclusion is exact. A t-structure
on `C` restricts to the full subcategory on `R` if `R` contains the connective cover of each of its
objects (`IsTStructure.restrict`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} {R S : ObjectProperty C.HomotopyCategory}

/-- A class of objects is closed under fiber sequences if it contains a zero object and if, for
each fiber sequence with middle term in the class, one outer term is in the class exactly when the
other one is. In a stable quasicategory the full subcategory on such a class is stable. -/
@[expose] def IsClosedUnderFiberSequences (R : ObjectProperty C.HomotopyCategory) : Prop :=
  (∃ z, IsZero C z ∧ R (mk z)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
        (R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) ↔
          R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))))

/-- The condition of `IsClosedUnderFiberSequences`, for the objects of a simplicial subset. -/
theorem isClosedUnderFiberSequences_iff_mem {A : C.Subcomplex}
    (hA : ∀ x : C _⦋0⦌, x ∈ A.obj (op ⦋0⦌) ↔ R (mk x)) :
    IsClosedUnderFiberSequences R ↔ (∃ z, IsZero C z ∧ z ∈ A.obj (op ⦋0⦌)) ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ A.obj (op ⦋0⦌) →
          (σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∈ A.obj (op ⦋0⦌) ↔
            σ.app (op ⦋0⦌) (squareShapeVertex 1 1) ∈ A.obj (op ⦋0⦌)) := by
  simp only [hA, IsClosedUnderFiberSequences]

/-- The objects of the full subcategory on `R` that lie in the class `S` of objects of `C`. -/
abbrev restrictClass (R S : ObjectProperty C.HomotopyCategory) :
    ObjectProperty (fullSubcategory C R : SSet.{u}).HomotopyCategory :=
  S.inverseImage (SSet.mapHomotopyCategory (fullSubcategory C R).ι)

namespace IsClosedUnderFiberSequences

/-- A class closed under fiber sequences is closed under fibers. -/
theorem isClosedUnderFibers (h : IsClosedUnderFiberSequences R) : IsClosedUnderFibers R :=
  fun σ hσ h₁ h₂ ↦ (h.2 σ hσ h₁).2 h₂

variable [C.Quasicategory]

/-- A class closed under fiber sequences is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms (h : IsClosedUnderFiberSequences R) :
    R.IsClosedUnderIsomorphisms :=
  h.isClosedUnderFibers.isClosedUnderIsomorphisms h.1

/-- A class closed under fiber sequences contains all zero objects. -/
theorem prop_of_isZero (h : IsClosedUnderFiberSequences R) {z : C _⦋0⦌} (hz : IsZero C z) :
    R (mk z) := by
  obtain ⟨z', hz', hR⟩ := h.1
  exact h.isClosedUnderIsomorphisms.of_iso (nonempty_iso_of_isZero hz' hz).some hR

omit [C.Quasicategory] in
/-- In a stable quasicategory a class closed under fiber sequences is closed under cofibers. -/
theorem isClosedUnderCofibers (hC : IsStable C) (h : IsClosedUnderFiberSequences R) :
    IsClosedUnderCofibers R :=
  fun σ hσ h₀ h₁ ↦ (h.2 σ ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ) h₁).1 h₀

/-- The full subcategory on a class closed under fiber sequences is stable. -/
theorem isStable_fullSubcategory (hC : IsStable C) (h : IsClosedUnderFiberSequences R) :
    IsStable (fullSubcategory C R : SSet.{u}) :=
  hC.fullSubcategory_of_isClosed h.1 h.isClosedUnderFibers (h.isClosedUnderCofibers hC)

/-- The intersection of two classes closed under fiber sequences is closed under fiber
sequences. -/
theorem inf (h : IsClosedUnderFiberSequences R) (h' : IsClosedUnderFiberSequences S) :
    IsClosedUnderFiberSequences (R ⊓ S) := by
  obtain ⟨z, hz, hR⟩ := h.1
  exact ⟨⟨z, hz, hR, h'.prop_of_isZero hz⟩, fun σ hσ h₁ ↦
    and_congr (h.2 σ hσ h₁.1) (h'.2 σ hσ h₁.2)⟩

/-- A fiber sequence whose middle term and one outer term are in `R` comes from a fiber sequence in
the full subcategory on `R`. -/
private theorem exists_lift_isFiberSequence (h : IsClosedUnderFiberSequences R)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsFiberSequence σ)
    (h₁ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h₂ : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C R : SSet.{u}),
      IsFiberSequence τ ∧ τ ≫ (fullSubcategory C R).ι = σ := by
  obtain ⟨τ, rfl⟩ := exists_lift σ fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [(h.2 σ hσ h₁).2 h₂, h.prop_of_isZero hσ.1, h₁, h₂]
  exact ⟨τ, isFiberSequence_of_fullSubcategory_ι hσ, rfl⟩

/-- The inclusion of the full subcategory on `R` is exact. A fiber sequence of the subcategory is
equivalent to the fiber sequence of `C` with the same second map, and that one has all its corners
in `R`. -/
theorem isExact_ι (hC : IsStable C) (h : IsClosedUnderFiberSequences R) :
    IsExact (fullSubcategory C R).ι := by
  have : (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨fun x hx ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨z, hz, hR⟩ := h.1
    let z' : (fullSubcategory C R : SSet.{u}) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hR⟩
    obtain ⟨i⟩ := nonempty_iso_of_isZero (isZero_of_isZero_fullSubcategory_ι (x := z') hz) hx
    exact isZero_of_nonempty_iso hz ⟨(SSet.mapHomotopyCategory (fullSubcategory C R).ι).mapIso i⟩
  · obtain ⟨σ, hσ, e⟩ := hC.hasFiber (squareRightEdge τ ≫ (fullSubcategory C R).ι)
    have key (i : Fin 2) : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 i))) := by
      have := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
      exact (congrArg (fun x ↦ R (mk x)) this).mpr ((mem_fullSubcategory_obj_zero _ _).1
        ((squareRightEdge τ).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)).2)
    obtain ⟨σ', hσ', rfl⟩ := h.exists_lift_isFiberSequence hσ (key 0) (key 1)
    exact hσ'.comp_of_squareRightEdge_eq _ hτ ((cancel_mono (fullSubcategory C R).ι).1 e) hσ

end IsClosedUnderFiberSequences

/-- A functor to a full subcategory is exact if its composite with the inclusion is exact. -/
theorem IsExact.of_comp_fullSubcategory_ι [C.Quasicategory]
    {F : D ⟶ (fullSubcategory C R : SSet.{u})} (hF : IsExact (F ≫ (fullSubcategory C R).ι)) :
    IsExact F :=
  ⟨fun x hx ↦ isZero_of_isZero_fullSubcategory_ι (hF.1 x hx),
    fun σ hσ ↦ isFiberSequence_of_fullSubcategory_ι (hF.2 σ hσ)⟩

/-- Let `R` be closed under fiber sequences, and suppose that `R` contains the first term of each
fiber sequence `a ⟶ x ⟶ b` with `x` in `R`, `a` in `P` and `b` in `Q[-1]`. Then the t-structure on
`C` restricts to a t-structure on the full subcategory on `R`. -/
theorem IsTStructure.restrict [C.Quasicategory] (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q)
    (hR : IsClosedUnderFiberSequences R)
    (hc : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      shift Q (-1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))) :
    IsTStructure (restrictClass R P) (restrictClass R Q) := by
  have : (fullSubcategory C R : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hS := hR.isStable_fullSubcategory hC
  have hι := hR.isExact_ι hC
  rw [IsTStructure, shift_inverseImage hS hC hι h.1, shift_inverseImage hS hC hι h.2.1]
  refine ⟨⟨fun i hx ↦ h.1.of_iso ((SSet.mapHomotopyCategory _).mapIso i) hx⟩,
    ⟨fun i hx ↦ h.2.1.of_iso ((SSet.mapHomotopyCategory _).mapIso i) hx⟩, fun X Y hX hY ↦ ?_,
    ⟨fun X hX ↦ h.2.2.2.1.1 _ hX, fun X hX ↦ h.2.2.2.1.2 _ hX⟩, fun x ↦ ?_⟩
  · have := h.2.2.1 _ _ hX hY
    have e := (isFullyFaithful_fullSubcategory_ι (C := C) R).ordinary.some.homEquiv
      (X := X) (Y := Y)
    exact ⟨fun φ ψ ↦ e.injective (this.elim (e φ) (e ψ))⟩
  · obtain ⟨σ, hσ, e, ha, hb⟩ := h.2.2.2.2 x.1
    have hx : R (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) :=
      (congrArg (fun x ↦ R (mk x)) e).mpr ((mem_fullSubcategory_obj_zero _ _).1 x.2)
    obtain ⟨τ, hτ, rfl⟩ := hR.exists_lift_isFiberSequence hσ hx
      ((hR.2 σ hσ hx).1 (hc σ hσ hx ha hb))
    exact ⟨τ, hτ, Subtype.ext e, ha, hb⟩

end HigherAlgebra.Stable
