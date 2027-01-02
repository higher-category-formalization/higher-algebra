module

public import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.TStructure
public import HigherAlgebra.Stable.RightCompletion
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.ColimitClosure
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.Presentability
import HigherAlgebra.Stable.RightCompleteTStructure
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
-- The homology of a suspension in the nerve of all complexes is computed by a private theorem.
import all HigherAlgebra.GrothendieckAbelian.ChainComplexTStructure

/-!
# Right completeness of the homological t-structure

Let `A` be a Grothendieck abelian category. The homological t-structure on `D(A)` is right complete.

The `n`-fold suspension raises the degree of homology by `n`. So an object of `D(A)` that is an
`n`-fold suspension of a coconnective object for every `n` has no homology, and it is zero. Moreover
`D(A)` has countable coproducts, and the coconnective objects are closed under them. These are the
conditions of the criterion for right completeness.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem nonempty_homology_iso_family
    {N : (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ ↦ True)).NerveModel}
    {s : ℤ → N.toSSet _⦋0⦌} (hs : IsSuspensionFamily s) (m k n : ℤ) :
    Nonempty ((N.vertex (s (m + k))).obj.homology n ≅ (N.vertex (s m)).obj.homology (n - k)) := by
  induction k using Int.induction_on generalizing n with
  | zero => rw [add_zero, sub_zero]; exact ⟨Iso.refl _⟩
  | succ k ih =>
    obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension_all (hs (m + k)) n
    obtain ⟨e'⟩ := ih (n - 1)
    rw [← add_assoc, show n - ((k : ℤ) + 1) = n - 1 - k by ring]
    exact ⟨e ≪≫ e'⟩
  | pred k ih =>
    obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension_all (hs (m + (-k - 1))) (n + 1)
    obtain ⟨e'⟩ := ih (n + 1)
    rw [show m + (-(k : ℤ) - 1) + 1 = m + -k by ring, add_sub_cancel_right] at e
    rw [show n - (-(k : ℤ) - 1) = n + 1 - -k by ring]
    exact ⟨e.symm ≪≫ e'⟩

variable [IsGrothendieckAbelian.{w} A] {Q : ObjectProperty (ChainComplex A ℤ)}

/-- The `n`-fold suspensions of the objects of `D(A)` without homology in positive degrees are the
objects without homology in the degrees greater than `n`. -/
theorem shift_homologyVanishing_iff
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (hM : IsStable M.toSSet) (n : ℤ)
    (x : M.toSSet _⦋0⦌) :
    shift (homologyVanishing M (· > 0)) n (mk x) ↔
      ∀ k > n, IsZero ((M.vertex x).obj.homology k) := by
  have := M.quasicategory
  obtain ⟨N, j, hE, -, -, hv, -⟩ := exists_exact_inclusion.{w} hQ M
  have := N.quasicategory
  have hN := (quasicategory_and_isStable_of_allChainComplexes N).2
  obtain ⟨s, hs, rfl⟩ := hM.exists_isSuspensionFamily x (0 + n)
  have hs' : IsSuspensionFamily fun k ↦ j.app (.op ⦋0⦌) (s k) := fun k ↦ (hs k).map hM hN hE
  have e (k : ℤ) := nonempty_homology_iso_family hs' 0 n k
  simp only [hv] at e
  rw [hs.shift_iff hM (isTStructure_homologyVanishing.{w} hQ M hM).2.1, homologyVanishing_mk_iff]
  refine ⟨fun h k hk ↦ (h (k - n) (by lia)).of_iso (e k).some, fun h k hk ↦ ?_⟩
  have := (h (k + n) (by lia)).of_iso (e (k + n)).some.symm
  rwa [add_sub_cancel_right] at this

/-- The homological t-structure on `D(A)` is right complete. -/
theorem isRightComplete_homologyVanishing
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (hM : IsStable M.toSSet) :
    IsRightComplete (homologyVanishing M (· < 0)) := by
  have := M.quasicategory
  have hT := isTStructure_homologyVanishing.{w} hQ M hM
  refine (hT.isRightComplete_iff hM (fun J _ q ↦ ?_) fun J _ q hq h ↦ ?_).2 fun x hx ↦ ?_
  · have : FunctorToTypes.Small.{w} ((SimplicialObject.const (Type (max u v))).obj J) :=
      fun _ ↦ inferInstanceAs (Small.{w} J)
    obtain ⟨p, hp, hp'⟩ := (isPresentableQuasicategory_of_fibrant.{w} hQ M).2 q
    exact ⟨p, hp', hp⟩
  · have hc := stableUnderColimitsOfShape_iff.1
      (stableUnderColimitsOfShape_homologyVanishing_const.{w} hQ M (· > 0) J) q hq fun k ↦
        (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨k, rfl⟩)
    obtain ⟨r, rfl, -⟩ := hq.exists_lift_fullSubcategory (fun k ↦
      (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨k, rfl⟩)) hc
    rintro n _ ⟨x, rfl⟩
    exact (r.app n x).property
  · refine hM.isZero_of_subsingleton (hT.2.2.1 _ _ ?_ (hx (-1)))
    refine homologyVanishing_mk_iff.2 fun k _ ↦ ?_
    exact (shift_homologyVanishing_iff hQ M hM (k - 1) x).1 (hx _) k (by lia)

end HigherAlgebra.GrothendieckAbelian
