module

public import HigherToposTheory.Chapter1.HomotopyPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Symmetry of homotopy pullbacks

A square in a model category is a homotopy pullback exactly when its reflection along the diagonal
is one. To see this, exchange the two legs of a fibrant resolution of the cospan. As a consequence,
a pullback along a fibration is a homotopy pullback for both positions of the fibration, if the
model category is right proper or the objects of the cospan are fibrant. The `HigherToposTheory`
library proves this for the fibration on the first leg.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra HigherToposTheory

namespace HigherAlgebra.ModelCategory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C] {P X B Y : C} {a : P ⟶ X} {b : P ⟶ B}
  {p : X ⟶ Y} {q : B ⟶ Y}

private theorem isHomotopyPullback_of_flip (sq : CommSq a b p q)
    (h : IsHomotopyPullback sq.flip) : IsHomotopyPullback sq := by
  let R := FibrantCospanResolution.ofCospan p q
  let R' : FibrantCospanResolution q p :=
    { base := R.base, left := R.right, right := R.left, f := R.g, g := R.f
      k := R.k, i := R.j, j := R.i, i_f := R.j_g, j_g := R.i_f
      fibrant_base := R.fibrant_base
      fibration_f := R.fibration_g
      fibration_g := R.fibration_f
      weakEquivalence_k := R.weakEquivalence_k
      weakEquivalence_i := R.weakEquivalence_j
      weakEquivalence_j := R.weakEquivalence_i }
  have h1 := (isHomotopyPullback_iff _ R').1 h
  have e : R.comparison sq ≫ (pullbackSymmetry R.f R.g).hom = R'.comparison sq.flip := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, FibrantCospanResolution.comparison_snd]
      exact (R'.comparison_fst sq.flip).symm
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, FibrantCospanResolution.comparison_fst]
      exact (R'.comparison_snd sq.flip).symm
  rw [← e] at h1
  exact (isHomotopyPullback_iff sq R).2 ((weakEquivalence_postcomp_iff _ _).1 h1)

/-- A square is a homotopy pullback exactly when its reflection along the diagonal is one. -/
theorem isHomotopyPullback_flip_iff (sq : CommSq a b p q) :
    IsHomotopyPullback sq.flip ↔ IsHomotopyPullback sq :=
  ⟨isHomotopyPullback_of_flip sq, isHomotopyPullback_of_flip sq.flip⟩

/-- A pullback along a fibration on the second leg is a homotopy pullback if the base and the other
endpoint are fibrant or the model category is right proper. -/
theorem isHomotopyPullback_of_isPullback_of_fibration_right (sq : IsPullback a b p q) [Fibration q]
    (h : (IsFibrant Y ∧ IsFibrant X) ∨ IsRightProper C) : IsHomotopyPullback sq.toCommSq :=
  (isHomotopyPullback_flip_iff _).1 (isHomotopyPullback_of_isPullback sq.flip h)

end HigherAlgebra.ModelCategory
