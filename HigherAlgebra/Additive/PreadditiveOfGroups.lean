module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Additive structures from groups of morphisms

Let `S` be a family of objects of a category such that every object is isomorphic to some `S i`.
Suppose that all sets of morphisms `S i ⟶ Y` are groups and that composition on both sides is a
homomorphism. Then the category is preadditive. The groups are automatically commutative: the
morphism `(f * g) ≫ (𝟙 * 𝟙)` has two expansions.

Conversely, in a preadditive category with binary biproducts there is only one natural group
structure on the morphisms out of a given object. This is meant for the triangulated structure on
the homotopy category of a stable quasicategory, where the sum of morphisms is compared with the
composition of loops.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherAlgebra.Additive

variable {D : Type u} [Category.{v} D]

/-- If the sets of morphisms of a category are groups and composition is a homomorphism on both
sides, then the groups are commutative. -/
theorem mul_comm_of_comp [∀ X Y : D, Group (X ⟶ Y)]
    (mul_comp : ∀ {X Y Z : D} (f g : X ⟶ Y) (h : Y ⟶ Z), (f * g) ≫ h = (f ≫ h) * (g ≫ h))
    (comp_mul : ∀ {X Y Z : D} (f : X ⟶ Y) (g h : Y ⟶ Z), f ≫ (g * h) = (f ≫ g) * (f ≫ h))
    {X Y : D} (f g : X ⟶ Y) : f * g = g * f := by
  have h : (f * g) * (f * g) = (f * f) * (g * g) := by
    calc (f * g) * (f * g) = (f * g) ≫ (𝟙 Y * 𝟙 Y) := by rw [comp_mul, Category.comp_id]
      _ = (f * f) * (g * g) := by
        rw [mul_comp, comp_mul, comp_mul, Category.comp_id, Category.comp_id]
  rw [mul_assoc, mul_assoc, mul_right_inj, ← mul_assoc, ← mul_assoc, mul_left_inj] at h
  exact h.symm

/-- Let every object be isomorphic to some `S i`, and let the sets of morphisms `S i ⟶ Y` be groups
such that composition on both sides is a homomorphism. Then the category is preadditive. -/
theorem nonempty_preadditive_of_groups {ι : Type w} (S : ι → D) (hS : ∀ X, ∃ i, Nonempty (S i ≅ X))
    [∀ i Y, Group (S i ⟶ Y)]
    (mul_comp : ∀ {i} {Y Z : D} (f g : S i ⟶ Y) (h : Y ⟶ Z), (f * g) ≫ h = (f ≫ h) * (g ≫ h))
    (comp_mul : ∀ {i j} {Y : D} (f : S i ⟶ S j) (g h : S j ⟶ Y),
      f ≫ (g * h) = (f ≫ g) * (f ≫ h)) :
    Nonempty (Preadditive D) := by
  choose i e using hS
  let e X := (e X).some
  let m {X Y : D} (f g : X ⟶ Y) : X ⟶ Y := (e X).inv ≫ (((e X).hom ≫ f) * ((e X).hom ≫ g))
  have h₁ {X Y Z : D} (f g : X ⟶ Y) (h : Y ⟶ Z) : m f g ≫ h = m (f ≫ h) (g ≫ h) := by
    simp only [m, Category.assoc, mul_comp]
  have h₂ {X Y Z : D} (f : X ⟶ Y) (g h : Y ⟶ Z) : f ≫ m g h = m (f ≫ g) (f ≫ h) := by
    rw [← cancel_epi (e X).hom]
    simpa [m] using comp_mul ((e X).hom ≫ f ≫ (e Y).inv) ((e Y).hom ≫ g) ((e Y).hom ≫ h)
  let G (X Y : D) : { G : Group (X ⟶ Y) // ∀ f g, G.mul f g = m f g } :=
    ⟨((e X).homFromEquiv (Z := Y)).symm.group,
      Equiv.mul_def ((e X).homFromEquiv (Z := Y)).symm⟩
  let (X Y : D) : Group (X ⟶ Y) := (G X Y).1
  replace h₁ {X Y Z : D} (f g : X ⟶ Y) (h : Y ⟶ Z) : (f * g) ≫ h = (f ≫ h) * (g ≫ h) :=
    (congrArg (· ≫ h) ((G X Y).2 f g)).trans ((h₁ f g h).trans ((G X Z).2 _ _).symm)
  replace h₂ {X Y Z : D} (f : X ⟶ Y) (g h : Y ⟶ Z) : f ≫ (g * h) = (f ≫ g) * (f ≫ h) :=
    (congrArg (f ≫ ·) ((G Y Z).2 g h)).trans ((h₂ f g h).trans ((G X Z).2 _ _).symm)
  let (X Y : D) : CommGroup (X ⟶ Y) := { mul_comm := mul_comm_of_comp h₁ h₂ }
  exact ⟨{ homGroup := fun X Y => inferInstanceAs (AddCommGroup (Additive (X ⟶ Y)))
           add_comp := fun _ _ _ => h₁
           comp_add := fun _ _ _ => h₂ }⟩

/-- In a preadditive category with binary biproducts, a group structure on the
morphisms out of `S` for which postcomposition is a homomorphism is the addition of morphisms. -/
theorem mul_eq_add_of_comp [Preadditive D] [HasBinaryBiproducts D] {S : D}
    [∀ Y, Group (S ⟶ Y)]
    (mul_comp : ∀ {Y Z : D} (f g : S ⟶ Y) (h : Y ⟶ Z), (f * g) ≫ h = (f ≫ h) * (g ≫ h))
    {Y : D} (f g : S ⟶ Y) : f * g = f + g := by
  have h₀ (Z : D) : (0 : S ⟶ Z) = 1 := by
    have := mul_comp (0 : S ⟶ Z) 0 (0 : Z ⟶ Z)
    simpa using this
  have h : (f ≫ biprod.inl) * (g ≫ biprod.inr) = biprod.lift f g := by
    apply biprod.hom_ext
    · rw [mul_comp]
      simp [h₀]
    · rw [mul_comp]
      simp [h₀]
  have := congrArg (· ≫ biprod.desc (𝟙 Y) (𝟙 Y)) h
  simpa [mul_comp, biprod.lift_desc] using this

end HigherAlgebra.Additive
