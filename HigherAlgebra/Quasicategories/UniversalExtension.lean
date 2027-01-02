module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The universal family of extensions

Fix maps `κ : K ⟶ J` and `q : C ⟶ O` and a lifting problem of `κ` against `q` with parameters in a
simplicial set `X`. We construct a simplicial set over `X` which classifies the solutions of the
problem after a change of parameters `Y ⟶ X`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)

universe u

namespace HigherAlgebra.Quasicategory

variable {X J K C O : SSet.{u}}

/-- The solutions of a family of lifting problems are classified by a simplicial set over the
parameters. -/
theorem exists_universalExtension (κ : K ⟶ J) (q : C ⟶ O) (u : K ⊗ X ⟶ C) (v : J ⊗ X ⟶ O) :
    ∃ (D : SSet.{u}) (r : D ⟶ X) (e : J ⊗ D ⟶ C), κ ▷ D ≫ e = K ◁ r ≫ u ∧ e ≫ q = J ◁ r ≫ v ∧
      (∀ {Y : SSet.{u}} (y : Y ⟶ X) (f : J ⊗ Y ⟶ C), κ ▷ Y ≫ f = K ◁ y ≫ u →
        f ≫ q = J ◁ y ≫ v → ∃ g : Y ⟶ D, g ≫ r = y ∧ J ◁ g ≫ e = f) ∧
      ∀ {Y : SSet.{u}} (g g' : Y ⟶ D), g ≫ r = g' ≫ r → J ◁ g ≫ e = J ◁ g' ≫ e → g = g' := by
  let a : (ihom J).obj C ⟶ (ihom K).obj C ⊗ (ihom J).obj O := lift ((pre κ).app C) ((ihom J).map q)
  let b : X ⟶ (ihom K).obj C ⊗ (ihom J).obj O := lift (curry u) (curry v)
  have hab {Y : SSet.{u}} (y : Y ⟶ X) (f : J ⊗ Y ⟶ C) : curry f ≫ a = y ≫ b ↔
      κ ▷ Y ≫ f = K ◁ y ≫ u ∧ f ≫ q = J ◁ y ≫ v := by
    rw [← curry_injective.eq_iff, ← curry_pre_app, curry_natural_left,
      ← curry_injective.eq_iff (a := f ≫ q), curry_natural_right, curry_natural_left]
    simp only [a, b, CartesianMonoidalCategory.comp_lift]
    exact CartesianMonoidalCategory.hom_ext_iff.trans (by simp)
  have hg {Y : SSet.{u}} (g : Y ⟶ pullback a b) :
      g ≫ pullback.fst a b = curry (J ◁ g ≫ uncurry (pullback.fst a b)) := by
    rw [curry_natural_left, curry_uncurry]
  obtain ⟨h₁, h₂⟩ := (hab (pullback.snd a b) (uncurry (pullback.fst a b))).1
    (by rw [curry_uncurry, pullback.condition])
  refine ⟨pullback a b, pullback.snd a b, _, h₁, h₂, fun y f hu hv ↦ ?_, fun g g' h h' ↦ ?_⟩
  · refine ⟨pullback.lift (curry f) y ((hab y f).2 ⟨hu, hv⟩), pullback.lift_snd _ _ _,
      curry_injective ?_⟩
    rw [← hg, pullback.lift_fst]
  · exact pullback.hom_ext (by rw [hg, hg, h']) h

end HigherAlgebra.Quasicategory
