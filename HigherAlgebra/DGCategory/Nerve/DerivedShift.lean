module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure

/-!
# Shifts in the derived quasicategory

Let `M` be the nerve of the complexes of projective objects that vanish in low degrees, in an
abelian category. We show that the `n`th homology of a `k`-fold suspension is the homology of the
object in degree `n - k`. So the shifts of the two halves of the t-structure are again given by the
vanishing of homology, below or above a degree. Every object lies in a shift of the connective half,
because its complex vanishes in low degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology HigherAlgebra.Stable
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

/-- The homology of the `k`th term after `s m` in a suspension family is the homology of `s m` in
degree `n - k`. -/
theorem nonempty_homology_iso_of_isSuspensionFamily {s : ℤ → M.toSSet _⦋0⦌}
    (hs : IsSuspensionFamily s) (m k n : ℤ) :
    Nonempty ((M.complex (s (m + k))).homology n ≅ (M.complex (s m)).homology (n - k)) := by
  induction k using Int.induction_on generalizing n with
  | zero => rw [add_zero, sub_zero]; exact ⟨Iso.refl _⟩
  | succ k ih =>
    obtain ⟨i⟩ := nonempty_homology_iso_of_isSuspension (hs (m + k)) n
    obtain ⟨j⟩ := ih (n - 1)
    rw [← add_assoc, show n - (k + 1 : ℤ) = n - 1 - k by ring]
    exact ⟨i ≪≫ j⟩
  | pred k ih =>
    obtain ⟨i⟩ := nonempty_homology_iso_of_isSuspension (hs (m + (-k - 1))) (n + 1)
    obtain ⟨j⟩ := ih (n + 1)
    rw [show m + (-(k : ℤ) - 1) + 1 = m + -k by ring, add_sub_cancel_right] at i
    rw [show n - (-(k : ℤ) - 1) = n + 1 - -k by ring]
    exact ⟨i.symm ≪≫ j⟩

/-- An object lies in the shift by `a` of the connective objects if and only if its homology
vanishes in degrees below `a`. -/
theorem shift_connective_mk_iff {a : ℤ} {x : M.toSSet _⦋0⦌} :
    shift M.connective a (SSet.HomotopyCategory.mk x) ↔
      ∀ n < a, IsZero ((M.complex x).homology n) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + a)
  rw [hs.shift_iff hC isClosedUnderIsomorphisms_connective, connective_mk_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (h (n - a) (by lia)).of_iso (nonempty_homology_iso_of_isSuspensionFamily hs 0 a n).some
  · have i := (nonempty_homology_iso_of_isSuspensionFamily hs 0 a (n + a)).some
    rw [add_sub_cancel_right] at i
    exact (h (n + a) (by lia)).of_iso i.symm

/-- An object lies in the shift by `a` of the coconnective objects if and only if its homology
vanishes in degrees above `a`. -/
theorem shift_coconnective_mk_iff_forall {a : ℤ} {x : M.toSSet _⦋0⦌} :
    shift M.coconnective a (SSet.HomotopyCategory.mk x) ↔
      ∀ n > a, IsZero ((M.complex x).homology n) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + a)
  rw [hs.shift_iff hC isClosedUnderIsomorphisms_coconnective, coconnective_mk_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (h (n - a) (by lia)).of_iso (nonempty_homology_iso_of_isSuspensionFamily hs 0 a n).some
  · have i := (nonempty_homology_iso_of_isSuspensionFamily hs 0 a (n + a)).some
    rw [add_sub_cancel_right] at i
    exact (h (n + a) (by lia)).of_iso i.symm

/-- The derived quasicategory is right bounded: every object lies in a shift of the connective
objects. -/
theorem exists_shift_connective (X : M.toSSet.HomotopyCategory) :
    ∃ n : ℤ, shift M.connective (-n) X := by
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    obtain ⟨m, hm⟩ := Filter.eventually_atBot.1 (M.vertex x).property
    exact ⟨-m, shift_connective_mk_iff.2 fun n hn ↦
      isZero_homology_of_isZero (hm n (by lia))⟩

end HigherAlgebra.DGCategory.NerveModel
