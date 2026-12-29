module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Oplax monoidal structures on quotients of functors

Let `F` be an oplax monoidal functor and let `V : F ⟶ G` be a natural transformation whose
components are epimorphisms. Suppose that maps `G.obj (X ⊗ Y) ⟶ G.obj X ⊗ G.obj Y` and
`G.obj (𝟙_ C) ⟶ 𝟙_ D` are given that form commutative squares with those of `F` and with `V`. Then
these maps make `G` an oplax monoidal functor. Each axiom holds because it holds for `F` and because
the components of `V` can be cancelled.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F G : C ⥤ D} [F.OplaxMonoidal] (V : F ⟶ G) [∀ X, Epi (V.app X)]

/-- The oplax monoidal structure on a quotient `G` of an oplax monoidal functor `F`, for structure
maps of `G` that are compatible with those of `F`. -/
@[simps -isSimp, instance_reducible]
def oplaxMonoidalOfEpi (η' : G.obj (𝟙_ C) ⟶ 𝟙_ D)
    (δ' : ∀ X Y, G.obj (X ⊗ Y) ⟶ G.obj X ⊗ G.obj Y) (hη : V.app (𝟙_ C) ≫ η' = η F)
    (hδ : ∀ X Y, V.app (X ⊗ Y) ≫ δ' X Y = δ F X Y ≫ (V.app X ⊗ₘ V.app Y)) :
    G.OplaxMonoidal where
  η := η'
  δ := δ'
  δ_natural_left f X' := by
    rw [← cancel_epi (V.app _), reassoc_of% hδ, ← V.naturality_assoc, hδ, ← δ_natural_left_assoc]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, V.naturality, Category.id_comp,
      Category.comp_id]
  δ_natural_right X' f := by
    rw [← cancel_epi (V.app _), reassoc_of% hδ, ← V.naturality_assoc, hδ, ← δ_natural_right_assoc]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, V.naturality, Category.id_comp,
      Category.comp_id]
  oplax_associativity X Y Z := by
    have h₁ : (V.app (X ⊗ Y) ⊗ₘ V.app Z) ≫ δ' X Y ▷ G.obj Z =
        δ F X Y ▷ F.obj Z ≫ ((V.app X ⊗ₘ V.app Y) ⊗ₘ V.app Z) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hδ,
        Category.comp_id, Category.id_comp]
    have h₂ : (V.app X ⊗ₘ V.app (Y ⊗ Z)) ≫ G.obj X ◁ δ' Y Z =
        F.obj X ◁ δ F Y Z ≫ (V.app X ⊗ₘ (V.app Y ⊗ₘ V.app Z)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hδ,
        Category.comp_id, Category.id_comp]
    rw [← cancel_epi (V.app _), reassoc_of% hδ, ← V.naturality_assoc, reassoc_of% hδ, h₂,
      reassoc_of% h₁, associator_naturality]
    exact (reassoc_of% oplax_associativity F X Y Z) _
  oplax_left_unitality X := by
    have h : (V.app (𝟙_ C) ⊗ₘ V.app X) ≫ η' ▷ G.obj X = η F ▷ F.obj X ≫ 𝟙_ D ◁ V.app X := by
      rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, hη, Category.comp_id, Category.id_comp, Category.comp_id]
    rw [← cancel_epi (V.app _), ← V.naturality_assoc, reassoc_of% hδ, h, leftUnitor_inv_naturality,
      oplax_left_unitality F X, Category.assoc, Category.assoc]
  oplax_right_unitality X := by
    have h : (V.app X ⊗ₘ V.app (𝟙_ C)) ≫ G.obj X ◁ η' = F.obj X ◁ η F ≫ V.app X ▷ 𝟙_ D := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, hη, Category.comp_id, Category.id_comp, Category.comp_id]
    rw [← cancel_epi (V.app _), ← V.naturality_assoc, reassoc_of% hδ, h, rightUnitor_inv_naturality,
      oplax_right_unitality F X, Category.assoc, Category.assoc]

end HigherAlgebra
