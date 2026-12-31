module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter6.EssentialImageClosure

/-!
# Pulling back shifts and t-structures

Let `F : C ⟶ D` be an exact functor between stable quasicategories, and let `R` be a class of
objects of `D` that is closed under isomorphism. The preimage of the shifted class `R[n]` is the
shift by `n` of the preimage of `R` (`shift_inverseImage`). If `F` is a categorical equivalence,
then the preimages of the two halves of a t-structure on `D` are the two halves of a t-structure on
`C` (`IsTStructure.inverseImage`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}

/-- For an exact functor between stable quasicategories, the preimage of the shift `R[n]` is the
shift by `n` of the preimage of `R`. -/
theorem shift_inverseImage (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    {R : ObjectProperty D.HomotopyCategory} (hR : R.IsClosedUnderIsomorphisms) (n : ℤ) :
    shift (R.inverseImage (SSet.mapHomotopyCategory F)) n =
      (shift R n).inverseImage (SSet.mapHomotopyCategory F) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + n)
  have hs' : IsSuspensionFamily fun k ↦ F.app (op ⦋0⦌) (s k) := fun k ↦ by
    obtain ⟨σ, hσ, h, h₀, h₁⟩ := hs k
    exact ⟨σ ≫ F, hF.isCofiberSequence_comp hC hD hσ, hF.isZero_app h,
      congrArg (F.app (op ⦋0⦌)) h₀, congrArg (F.app (op ⦋0⦌)) h₁⟩
  exact (hs.shift_iff hC inferInstance 0 n).trans (hs'.shift_iff hD hR 0 n).symm

/-- The preimages of the two halves of a t-structure under a categorical equivalence are the two
halves of a t-structure. For the fiber sequence of an object `x` of `C` take the fiber sequence of
`F x` in `D` and apply an inverse of `F`. The middle term is isomorphic to `x`, and it can be
replaced by `x`. -/
theorem IsTStructure.inverseImage (hD : IsStable D) (hF : SSet.categoricalEquivalences F)
    {P Q : ObjectProperty D.HomotopyCategory} (h : IsTStructure P Q) :
    IsTStructure (P.inverseImage (SSet.mapHomotopyCategory F))
      (Q.inverseImage (SSet.mapHomotopyCategory F)) := by
  have hC := (isStable_iff_of_categoricalEquivalences hF).2 hD
  have hE := IsExact.of_categoricalEquivalences hF
  obtain ⟨hP, hQ, hPQ, ⟨hP₁, hQ₁⟩, hx⟩ := h
  rw [IsTStructure, shift_inverseImage hC hD hE hP, shift_inverseImage hC hD hE hQ]
  refine ⟨inferInstance, inferInstance,
    fun X Y hX hY ↦ ?_, ⟨fun X hX ↦ hP₁ _ hX, fun X hX ↦ hQ₁ _ hX⟩, fun x ↦ ?_⟩
  · have := SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      (.of_categoricalEquivalences _ hF)
    have := hPQ _ _ hX hY
    exact ⟨fun f g ↦ (SSet.mapHomotopyCategory F).map_injective (Subsingleton.elim _ _)⟩
  · obtain ⟨G, h, h'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h h'
    obtain ⟨σ, hσ, e, ha, hb⟩ := hx (F.app (op ⦋0⦌) x)
    obtain ⟨ρ, hρ, -, H⟩ := exists_areHomotopic_replace_vertex
      (⊥ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex).ι (v := squareShapeVertex 1 0)
      (fun y ↦ y.2.elim) (σ ≫ G) (z := x) (by
        change Nonempty (mk (G.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) ≅ _)
        rw [e]
        exact h.iso_app_zero x)
    have H' : AreHomotopic (ρ ≫ F) σ := by
      have := (H.comp_right F).symm.trans (h'.comp_left σ)
      rwa [Category.comp_id] at this
    refine ⟨ρ, ?_, hρ, ?_, ?_⟩
    · rw [← isFiberSequence_comp_iff_of_categoricalEquivalences hF,
        isFiberSequence_iff_of_areHomotopic H']
      exact hσ
    · exact hP.of_iso (H'.iso_app_zero _).some.symm ha
    · exact (isClosedUnderIsomorphisms_shift hD hQ _).of_iso (H'.iso_app_zero _).some.symm hb

end HigherAlgebra.Stable
