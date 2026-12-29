module

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Lifting properties against maps of corepresenting objects

A natural transformation `τ : T₂ ⟶ T₁` of corepresentable functors to types corresponds to a
morphism from the object that corepresents `T₁` to the object that corepresents `T₂`. A morphism
`p : X ⟶ Y` has the right lifting property against this morphism if and only if every element of
`T₁.obj X` and every element of `T₂.obj Y` with the same image in `T₁.obj Y` come from an element of
`T₂.obj X`.
-/

public section

open CategoryTheory

universe v u

namespace HigherAlgebra

variable {C : Type u} [Category.{v} C] {T₁ T₂ : C ⥤ Type v} [T₁.IsCorepresentable]
  [T₂.IsCorepresentable]

/-- The morphism of corepresenting objects that corresponds to a natural transformation. -/
noncomputable def coreprMap (τ : T₂ ⟶ T₁) : T₁.coreprX ⟶ T₂.coreprX :=
  T₁.corepresentableBy.homEquiv.symm (τ.app _ (T₂.corepresentableBy.homEquiv (𝟙 _)))

private theorem homEquiv_coreprMap_comp (τ : T₂ ⟶ T₁) {X : C} (f : T₂.coreprX ⟶ X) :
    T₁.corepresentableBy.homEquiv (coreprMap τ ≫ f) =
      τ.app X (T₂.corepresentableBy.homEquiv f) := by
  rw [T₁.corepresentableBy.homEquiv_comp, coreprMap, Equiv.apply_symm_apply,
    T₂.corepresentableBy.homEquiv_eq f]
  exact (NatTrans.naturality_apply τ f _).symm

/-- The lifting property against a morphism of corepresenting objects in terms of elements. -/
theorem hasLiftingProperty_coreprMap_iff (τ : T₂ ⟶ T₁) {X Y : C} (p : X ⟶ Y) :
    HasLiftingProperty (coreprMap τ) p ↔
      ∀ (x : T₁.obj X) (y : T₂.obj Y), T₁.map p x = τ.app Y y →
        ∃ z : T₂.obj X, τ.app X z = x ∧ T₂.map p z = y := by
  let r₁ := T₁.corepresentableBy
  let r₂ := T₂.corepresentableBy
  constructor
  · intro h x y hxy
    obtain ⟨f, rfl⟩ := r₁.homEquiv.surjective x
    obtain ⟨g, rfl⟩ := r₂.homEquiv.surjective y
    have sq : CommSq f (coreprMap τ) p g := ⟨r₁.homEquiv.injective (by
      rw [homEquiv_coreprMap_comp, r₁.homEquiv_comp, hxy])⟩
    refine ⟨r₂.homEquiv sq.lift, ?_, ?_⟩
    · rw [← homEquiv_coreprMap_comp, sq.fac_left]
    · rw [← r₂.homEquiv_comp, sq.fac_right]
  · refine fun h => ⟨fun {f g} sq => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h (r₁.homEquiv f) (r₂.homEquiv g) (by
      rw [← r₁.homEquiv_comp, sq.w, homEquiv_coreprMap_comp])
    obtain ⟨l, rfl⟩ := r₂.homEquiv.surjective z
    exact ⟨⟨⟨l, r₁.homEquiv.injective (by rw [homEquiv_coreprMap_comp, hz]),
      r₂.homEquiv.injective (by rw [r₂.homEquiv_comp, hz'])⟩⟩⟩

end HigherAlgebra
