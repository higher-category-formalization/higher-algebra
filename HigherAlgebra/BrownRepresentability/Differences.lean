module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Group.Basic

/-!
# Morphisms with differences

Let `T` and `O` be objects of a category. We consider operations on the sets of morphisms `T ⟶ Z`
that are natural in `Z` and behave like the difference `u * w⁻¹` in a group, whose unit factors
through a morphism `e : T ⟶ O`. This is weaker than a group structure and is preserved by more
constructions.

* `HasDifferences e`: such an operation exists.
* `hasDifferences_of_mul_comp`: it exists if the sets `T ⟶ Z` are groups and composition is
  compatible with the multiplication.
* `HasDifferences.map`: a functor with a right adjoint preserves the property. We only ask for the
  universal morphisms of the right adjoint.
-/

public section

open CategoryTheory

namespace HigherAlgebra.BrownRepresentability

/-- A morphism `e : T ⟶ O` has differences if there is a natural operation `d` on the sets of
morphisms `T ⟶ Z` such that `d w w` factors through `e` by every morphism `O ⟶ Z`, and
such that `d u w = d w w` only for `u = w`. In the applications `O` is initial, and `d u w` is
`u * w⁻¹` for a group structure whose unit factors through `e`. -/
@[expose] def HasDifferences {H : Type*} [Category* H] {T O : H} (e : T ⟶ O) : Prop :=
  ∃ d : ∀ ⦃Z : H⦄, (T ⟶ Z) → (T ⟶ Z) → (T ⟶ Z),
    (∀ ⦃Z Z' : H⦄ (u w : T ⟶ Z) (h : Z ⟶ Z'), d u w ≫ h = d (u ≫ h) (w ≫ h)) ∧
    (∀ ⦃Z : H⦄ (w : T ⟶ Z) (m : O ⟶ Z), d w w = e ≫ m) ∧
    ∀ ⦃Z : H⦄ (u w : T ⟶ Z), d u w = d w w → u = w

variable {H : Type*} [Category* H] {T O : H}

/-- Let the sets of morphisms from `T` be groups, so that composition with each `Z ⟶ Z'` is
multiplicative. Then the unit of `T ⟶ O` has differences. -/
theorem hasDifferences_of_mul_comp [∀ Z : H, Group (T ⟶ Z)]
    (hmul : ∀ ⦃Z Z' : H⦄ (f g : T ⟶ Z) (h : Z ⟶ Z'), (f * g) ≫ h = (f ≫ h) * (g ≫ h)) :
    HasDifferences (1 : T ⟶ O) := by
  have hone ⦃Z Z' : H⦄ (h : Z ⟶ Z') : (1 : T ⟶ Z) ≫ h = 1 :=
    left_eq_mul.1 (by rw [← hmul, one_mul])
  have hinv ⦃Z Z' : H⦄ (f : T ⟶ Z) (h : Z ⟶ Z') : f⁻¹ ≫ h = (f ≫ h)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel, hone])
  refine ⟨fun Z u w ↦ u * w⁻¹, fun Z Z' u w h ↦ ?_, fun Z w m ↦ ?_, fun Z u w h ↦ ?_⟩
  · rw [hmul, hinv]
  · exact (mul_inv_cancel w).trans (hone m).symm
  · exact mul_right_cancel h

/-- If `e ≫ i` has differences and `i` is an isomorphism, then `e` has differences. -/
theorem HasDifferences.of_comp_iso {e : T ⟶ O} {O' : H} (i : O ⟶ O') [IsIso i]
    (h : HasDifferences (e ≫ i)) : HasDifferences e := by
  obtain ⟨d, h₁, h₂, h₃⟩ := h
  exact ⟨d, h₁, fun Z w m ↦ by simpa using h₂ w (inv i ≫ m), h₃⟩

/-- Let `U` be a functor such that each object `Z` of the target has a universal morphism from an
object `U.obj R`. Then `U` preserves morphisms with differences. -/
theorem HasDifferences.map {H' : Type*} [Category* H'] (U : H ⥤ H')
    (hU : ∀ Z : H', ∃ (R : H) (ε : U.obj R ⟶ Z), ∀ t : H,
      Function.Bijective fun g : t ⟶ R ↦ U.map g ≫ ε) {e : T ⟶ O} (h : HasDifferences e) :
    HasDifferences (U.map e) := by
  choose R ε hε using hU
  obtain ⟨d, h₁, h₂, h₃⟩ := h
  choose l hl using fun Z ↦ (hε Z T).2
  have huniq {Z : H'} {t : H} {g g' : t ⟶ R Z} (h : U.map g ≫ ε Z = U.map g' ≫ ε Z) : g = g' :=
    (hε Z t).1 h
  refine ⟨fun Z u w ↦ U.map (d (l Z u) (l Z w)) ≫ ε Z, fun Z Z' u w h ↦ ?_, fun Z w m ↦ ?_,
    fun Z u w h ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (hε Z' (R Z)).2 (ε Z ≫ h)
    dsimp only at hr
    have hlr (u : U.obj T ⟶ Z) : l Z u ≫ r = l Z' (u ≫ h) := by
      apply huniq
      rw [U.map_comp, Category.assoc, hr, ← Category.assoc]
      exact (congrArg (· ≫ h) (hl Z u)).trans (hl Z' (u ≫ h)).symm
    rw [Category.assoc, ← hr, ← Category.assoc, ← U.map_comp, h₁, hlr, hlr]
  · obtain ⟨m', hm⟩ := (hε Z O).2 m
    dsimp only at hm
    change U.map (d (l Z w) (l Z w)) ≫ ε Z = _
    rw [h₂ _ m', U.map_comp, Category.assoc, hm]
  · rw [← hl Z u, ← hl Z w, h₃ _ _ (huniq h)]

end HigherAlgebra.BrownRepresentability
