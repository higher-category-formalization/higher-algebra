module

public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# Finite products of cofinal maps

We prove that a finite product of cofinal maps of simplicial sets is cofinal.
-/

public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst lift snd)

universe u

namespace HigherAlgebra.Limits

private noncomputable def piFinSuccIso {n : ℕ} (X : Fin (n + 1) → SSet.{u}) :
    ∏ᶜ X ≅ X 0 ⊗ ∏ᶜ fun i ↦ X (Fin.succ i) where
  hom := lift (Pi.π X 0) (Pi.lift fun i ↦ Pi.π X i.succ)
  inv := Pi.lift (Fin.cons (fst _ _) fun i ↦ snd _ _ ≫ Pi.π _ i)
  hom_inv_id := by
    refine Pi.hom_ext _ _ (Fin.cases ?_ fun i ↦ ?_)
    · simp
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · refine Pi.hom_ext _ _ fun i ↦ ?_
      simp

/-- A finite product of cofinal maps is cofinal. -/
theorem isCofinal_piMap {n : ℕ} {X Y : Fin n → SSet.{u}} {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, IsCofinal (f i)) : IsCofinal (Limits.Pi.map f) := by
  induction n with
  | zero =>
    have : IsIso (Limits.Pi.map f) :=
      ⟨Pi.lift fun i ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0⟩
    exact isCofinal_of_isIso _
  | succ n ih =>
    have hr : IsCofinal (f 0 ▷ ∏ᶜ fun i ↦ X (Fin.succ i)) := by
      have h := ((isCofinal_of_isIso (β_ _ _).hom).comp ((hf 0).whiskerLeft
        (∏ᶜ fun i ↦ X (Fin.succ i)))).comp (isCofinal_of_isIso (β_ _ _).inv)
      simpa using h
    have h := ((isCofinal_of_isIso (piFinSuccIso X).hom).comp (hr.comp
      ((ih fun i ↦ hf i.succ).whiskerLeft (Y 0)))).comp (isCofinal_of_isIso (piFinSuccIso Y).inv)
    convert h using 1
    rw [← cancel_mono (piFinSuccIso Y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp [piFinSuccIso]
    · refine Pi.hom_ext _ _ fun i ↦ ?_
      simp [piFinSuccIso]

end HigherAlgebra.Limits
