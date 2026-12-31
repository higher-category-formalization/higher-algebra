module

public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# Pairings of ∞-categories

A pairing of ∞-categories is a right fibration `p : M ⟶ C ⨯ D` whose target is a binary product of
quasicategories.

* A binary product of quasicategories is a quasicategory (`quasicategory_prod`).
* The domain of a right fibration over a quasicategory is a quasicategory
  (`quasicategory_of_rightFibrations`).
* For a map `p : M ⟶ C ⨯ D`, being a right fibration is equivalent to filling right horns in `M`
  with prescribed extensions of their projections to `C` and `D` (`rightFibrations_prod_iff`).
* Combining these gives the equivalence between the explicit componentwise horn-lifting condition
  for a pairing of quasicategories and the library class `rightFibrations`
  (`pairing_iff_rightFibrations`).
-/

public section

open CategoryTheory Limits
open LeanFormalizations.Quasicategories (rightFibrations rightFibrations_le_innerFibrations
  rightHornInclusions)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- A binary product of quasicategories is a quasicategory. -/
theorem quasicategory_prod {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] :
    (C ⨯ D).Quasicategory where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨c, hc⟩ := SSet.Quasicategory.hornFilling' (σ₀ ≫ prod.fst) h0 hn
    obtain ⟨d, hd⟩ := SSet.Quasicategory.hornFilling' (σ₀ ≫ prod.snd) h0 hn
    exact ⟨prod.lift c d, prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, ← hc])
      (by rw [Category.assoc, prod.lift_snd, ← hd])⟩

/-- The domain of a right fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_of_rightFibrations {M B : SSet.{u}} [B.Quasicategory]
    {p : M ⟶ B} (hp : rightFibrations p) : M.Quasicategory :=
  have : SSet.InnerFibration p := ⟨rightFibrations_le_innerFibrations p hp⟩
  SSet.quasicategory_of_innerFibration p

/-- A map `p : M ⟶ C ⨯ D` into a binary product is a right fibration if and only if every right
horn in `M` with prescribed extensions of its two component images to `C` and `D` lifts to a
simplex of `M` over those extensions. -/
theorem rightFibrations_prod_iff {C D M : SSet.{u}} (p : M ⟶ C ⨯ D) :
    rightFibrations p ↔
      ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
        ∀ (h : (Λ[n + 1, i] : SSet.{u}) ⟶ M) (c : Δ[n + 1] ⟶ C) (d : Δ[n + 1] ⟶ D),
          Λ[n + 1, i].ι ≫ c = h ≫ p ≫ prod.fst → Λ[n + 1, i].ι ≫ d = h ≫ p ≫ prod.snd →
            ∃ s : Δ[n + 1] ⟶ M, Λ[n + 1, i].ι ≫ s = h ∧ s ≫ p ≫ prod.fst = c ∧
              s ≫ p ≫ prod.snd = d := by
  constructor
  · intro hp n i hi h c d hc hd
    have sq : CommSq h Λ[n + 1, i].ι p (prod.lift c d) := ⟨by
      apply prod.hom_ext
      · rw [Category.assoc, Category.assoc, prod.lift_fst, hc]
      · rw [Category.assoc, Category.assoc, prod.lift_snd, hd]⟩
    have : HasLiftingProperty Λ[n + 1, i].ι p := hp _ (rightHornInclusions.intro i hi)
    exact ⟨sq.lift, sq.fac_left,
      by rw [← Category.assoc, sq.fac_right, prod.lift_fst],
      by rw [← Category.assoc, sq.fac_right, prod.lift_snd]⟩
  · rintro hlift _ _ _ @⟨n, i, hi⟩
    refine ⟨fun {h g} sq ↦ ?_⟩
    obtain ⟨s, hsh, hsc, hsd⟩ := hlift n i hi h (g ≫ prod.fst) (g ≫ prod.snd)
      (by rw [← Category.assoc, ← sq.w, Category.assoc])
      (by rw [← Category.assoc, ← sq.w, Category.assoc])
    exact CommSq.HasLift.mk' ⟨s, hsh, prod.hom_ext
      (by rw [Category.assoc, hsc]) (by rw [Category.assoc, hsd])⟩

/-- A map `p : M ⟶ C ⨯ D` satisfies the explicit pairing conditions (that `C`, `D`, `M` are
quasicategories and right horns lift componentwise) if and only if `C` and `D` are quasicategories
and `p` is a right fibration. -/
theorem pairing_iff_rightFibrations {C D M : SSet.{u}} (p : M ⟶ C ⨯ D) :
    (C.Quasicategory ∧ D.Quasicategory ∧ M.Quasicategory ∧
      ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
        ∀ (h : (Λ[n + 1, i] : SSet.{u}) ⟶ M) (c : Δ[n + 1] ⟶ C) (d : Δ[n + 1] ⟶ D),
          Λ[n + 1, i].ι ≫ c = h ≫ p ≫ prod.fst → Λ[n + 1, i].ι ≫ d = h ≫ p ≫ prod.snd →
            ∃ s : Δ[n + 1] ⟶ M, Λ[n + 1, i].ι ≫ s = h ∧ s ≫ p ≫ prod.fst = c ∧
              s ≫ p ≫ prod.snd = d) ↔
      C.Quasicategory ∧ D.Quasicategory ∧ rightFibrations p := by
  constructor
  · rintro ⟨hC, hD, -, hlift⟩
    exact ⟨hC, hD, (rightFibrations_prod_iff p).2 hlift⟩
  · rintro ⟨hC, hD, hp⟩
    have : (C ⨯ D).Quasicategory := @quasicategory_prod C D hC hD
    exact ⟨hC, hD, quasicategory_of_rightFibrations hp, (rightFibrations_prod_iff p).1 hp⟩

end HigherAlgebra.Fibrations
