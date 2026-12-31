module

public import HigherAlgebra.Stable.FiberSequences
public import Mathlib.CategoryTheory.Preadditive.Basic
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-!
# Exact sequences of maps in the homotopy category

Let `a ⟶ x ⟶ b` be a fiber sequence in a stable quasicategory, and let `t` be an object. We prove
that the sequences of maps from `t` and of maps to `t` in the homotopy category are exact in the
middle. If there is only one map from `t` to `b[-1]`, then the map from `Hom(t, a)` to `Hom(t, x)`
is injective. If there is only one map from `a[1]` to `t`, then the map from `Hom(b, t)` to
`Hom(x, t)` is injective. The last two statements follow from the first two, because the fiber
sequence can be continued on both sides.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk opHomEquiv_comp)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.HasFiberSequence

variable {C : SSet.{u}} [C.Quasicategory] {a x b t : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

private theorem exists_comp_eq_of_factors (h : HasFiberSequence f g) {φ : mk t ⟶ mk x}
    {z : C _⦋0⦌} (hz : IsZero C z) {p : mk t ⟶ mk z} {q : mk z ⟶ mk b}
    (hφ : φ ≫ homMk g = p ≫ q) : ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, z', p', q', hσ, hs⟩ := h
  have hz' : IsZero C z' := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz hz'
  obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right φ (p ≫ i.hom) (by
    rw [hφ, Category.assoc, hom_ext_of_isZero_left hz (i.hom ≫ homMk q') q])
  exact ⟨χ, hχ⟩

variable [Preadditive C.HomotopyCategory]

/-- The composite of the two maps of a fiber sequence is zero. -/
theorem comp_eq_zero (h : HasFiberSequence f g) : homMk f ≫ homMk g = 0 := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := id h
  exact (h.homMk_comp_homMk (hs.corners.2.2.1 ▸ hσ.1) 0 0).trans Limits.zero_comp

/-- Let `a ⟶ x ⟶ b` be a fiber sequence. A map from `t` to `x` whose composite with `x ⟶ b` is zero
factors through `a`. -/
theorem exists_comp_eq (h : HasFiberSequence f g) {φ : mk t ⟶ mk x} (hφ : φ ≫ homMk g = 0) :
    ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := id h
  exact h.exists_comp_eq_of_factors (hs.corners.2.2.1 ▸ hσ.1) (p := 0) (q := 0)
    (hφ.trans Limits.zero_comp.symm)

/-- Let `a ⟶ x ⟶ b` be a fiber sequence in a stable quasicategory. A map from `x` to `t` whose
composite with `a ⟶ x` is zero factors through `b`. -/
theorem exists_eq_comp (hC : IsStable C) (h : HasFiberSequence f g) {φ : mk x ⟶ mk t}
    (hφ : homMk f ≫ φ = 0) : ∃ χ : mk b ⟶ mk t, homMk g ≫ χ = φ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨χ, hχ⟩ := (h.op hC).exists_comp_eq_of_factors (t := SSet.opObjEquiv.symm t)
    (φ := opHomEquiv x t φ) (z := SSet.opObjEquiv.symm z) ((isZero_op_iff z).2 hz)
    (p := opHomEquiv z t 0) (q := opHomEquiv a z 0) (by
      rw [← opHomEquiv_homMk, ← opHomEquiv_comp, ← opHomEquiv_comp, hφ, Limits.zero_comp])
  obtain ⟨χ, rfl⟩ := (opHomEquiv b t).surjective χ
  refine ⟨χ, (opHomEquiv x t).injective ?_⟩
  rw [opHomEquiv_comp, opHomEquiv_homMk, hχ]

/-- Let `a ⟶ x ⟶ b` be a fiber sequence in a stable quasicategory. If there is only one map from `t`
to `b[-1]`, then a map from `t` to `a` is zero if its composite with `a ⟶ x` is zero. -/
theorem eq_zero_of_comp_homMk_eq_zero (hC : IsStable C) (h : HasFiberSequence f g)
    (ht : ∀ d : C _⦋0⦌, IsSuspension d b → Subsingleton (mk t ⟶ mk d)) {φ : mk t ⟶ mk a}
    (hφ : φ ≫ homMk f = 0) : φ = 0 := by
  obtain ⟨d, k, hk, hd⟩ := h.exists_rotate_back hC
  obtain ⟨χ, rfl⟩ := hk.exists_comp_eq hφ
  have := ht d hd
  rw [Subsingleton.elim χ 0, Limits.zero_comp]

/-- Let `a ⟶ x ⟶ b` be a fiber sequence in a stable quasicategory. If there is only one map from
`a[1]` to `t`, then a map from `b` to `t` is zero if its composite with `x ⟶ b` is zero. -/
theorem eq_zero_of_homMk_comp_eq_zero (hC : IsStable C) (h : HasFiberSequence f g)
    (ht : ∀ c : C _⦋0⦌, IsSuspension a c → Subsingleton (mk c ⟶ mk t)) {φ : mk b ⟶ mk t}
    (hφ : homMk g ≫ φ = 0) : φ = 0 := by
  obtain ⟨c, k, hk, hc⟩ := h.exists_rotate hC
  obtain ⟨χ, rfl⟩ := hk.exists_eq_comp hC hφ
  have := ht c hc
  rw [Subsingleton.elim χ 0, Limits.comp_zero]

end HigherAlgebra.Stable.HasFiberSequence
