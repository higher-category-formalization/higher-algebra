module

public import HigherAlgebra.Additive.MultiAdditive
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Biadditive functors

Let `T` be a functor from the product of two preadditive categories to a preadditive category. It is
biadditive if it is additive in each of the two variables. This is the notion of a multi-additive
functor for two variables, without the condition that the two categories lie in the same universes.

If the two categories have finite biproducts, then `T` is biadditive exactly when it preserves
finite coproducts in each variable. The tensor product of a preadditive monoidal category is an
example.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherAlgebra

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D : Type u₃} [Category.{v₃} D]

/-- The action of a functor of two variables on a pair of morphisms. -/
abbrev map₂ (T : C₁ × C₂ ⥤ D) {x x' : C₁} {y y' : C₂} (f : x ⟶ x') (g : y ⟶ y') :
    T.obj (x, y) ⟶ T.obj (x', y') :=
  T.map (X := (x, y)) (Y := (x', y')) (f, g)

/-- A functor of two variables preserves composition of pairs of morphisms. -/
@[reassoc]
theorem map₂_comp (T : C₁ × C₂ ⥤ D) {x x' x'' : C₁} {y y' y'' : C₂} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') : map₂ T f g ≫ map₂ T f' g' = map₂ T (f ≫ f') (g ≫ g') :=
  (T.map_comp _ _).symm

/-- A functor of two variables preserves pairs of identities. -/
theorem map₂_id (T : C₁ × C₂ ⥤ D) (x : C₁) (y : C₂) : map₂ T (𝟙 x) (𝟙 y) = 𝟙 _ :=
  T.map_id _

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D] {T : C₁ × C₂ ⥤ D}

/-- A functor of two variables is biadditive if it is additive in each variable. -/
structure IsBiadditive (T : C₁ × C₂ ⥤ D) : Prop where
  /-- The functor is additive in the first variable. -/
  map_add_left {x x' : C₁} {y y' : C₂} (f f' : x ⟶ x') (g : y ⟶ y') :
    map₂ T (f + f') g = map₂ T f g + map₂ T f' g
  /-- The functor is additive in the second variable. -/
  map_add_right {x x' : C₁} {y y' : C₂} (f : x ⟶ x') (g g' : y ⟶ y') :
    map₂ T f (g + g') = map₂ T f g + map₂ T f g'

namespace IsBiadditive

/-- The action of a biadditive functor on pairs, as a bilinear map. -/
def mapHom (hT : IsBiadditive T) (x x' : C₁) (y y' : C₂) :
    (x ⟶ x') →+ (y ⟶ y') →+ (T.obj (x, y) ⟶ T.obj (x', y')) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (map₂ T f) (hT.map_add_right f)) fun f f' =>
    AddMonoidHom.ext (hT.map_add_left f f')

variable (hT : IsBiadditive T) {x x' : C₁} {y y' : C₂}
include hT

/-- A biadditive functor is zero on pairs whose first morphism is zero. -/
theorem map_zero_left (g : y ⟶ y') : map₂ T (0 : x ⟶ x') g = 0 :=
  DFunLike.congr_fun (map_zero (hT.mapHom x x' y y')) g

/-- A biadditive functor is zero on pairs whose second morphism is zero. -/
theorem map_zero_right (f : x ⟶ x') : map₂ T f (0 : y ⟶ y') = 0 :=
  map_zero (hT.mapHom x x' y y' f)

/-- A biadditive functor preserves integral linear combinations in the first variable. -/
theorem map_sum_zsmul_left {J : Type*} (s : Finset J) (n : J → ℤ) (f : J → (x ⟶ x'))
    (g : y ⟶ y') : map₂ T (∑ j ∈ s, n j • f j) g = ∑ j ∈ s, n j • map₂ T (f j) g := by
  have h := map_sum ((hT.mapHom x x' y y').flip g) (fun j => n j • f j) s
  simp only [map_zsmul] at h
  exact h

/-- A biadditive functor preserves integral linear combinations in the second variable. -/
theorem map_sum_zsmul_right {J : Type*} (s : Finset J) (n : J → ℤ) (f : x ⟶ x')
    (g : J → (y ⟶ y')) : map₂ T f (∑ j ∈ s, n j • g j) = ∑ j ∈ s, n j • map₂ T f (g j) := by
  have h := map_sum (hT.mapHom x x' y y' f) (fun j => n j • g j) s
  simp only [map_zsmul] at h
  exact h

/-- The functors of the second variable are additive. -/
theorem additive_sectR (x : C₁) : (Prod.sectR x C₂ ⋙ T).Additive :=
  ⟨fun {_ _ g g'} => hT.map_add_right (𝟙 x) g g'⟩

/-- The functors of the first variable are additive. -/
theorem additive_sectL (y : C₂) : (Prod.sectL C₁ y ⋙ T).Additive :=
  ⟨fun {_ _ f f'} => hT.map_add_left f f' (𝟙 y)⟩

/-- The functor to the category of functors of the second variable is additive. -/
theorem additive_curry : (Functor.curry.obj T).Additive :=
  ⟨fun {_ _ f f'} => NatTrans.ext (funext fun y => hT.map_add_left f f' (𝟙 y))⟩

/-- The values of the functor to the category of functors of the second variable are additive. -/
theorem additive_curry_obj (x : C₁) : ((Functor.curry.obj T).obj x).Additive :=
  hT.additive_sectR x

omit hT in
/-- A functor of two variables is biadditive if the functors of one variable are additive. -/
theorem of_additive (h₁ : ∀ y, (Prod.sectL C₁ y ⋙ T).Additive)
    (h₂ : ∀ x, (Prod.sectR x C₂ ⋙ T).Additive) : IsBiadditive T := by
  have h {x x' : C₁} {y y' : C₂} (f : x ⟶ x') (g : y ⟶ y') :
      map₂ T f g = map₂ T f (𝟙 y) ≫ map₂ T (𝟙 x') g := by
    rw [map₂_comp, Category.comp_id, Category.id_comp]
  refine ⟨fun {x x' y y'} f f' g => ?_, fun {x x' y y'} f g g' => ?_⟩
  · have hf : map₂ T (f + f') (𝟙 y) = map₂ T f (𝟙 y) + map₂ T f' (𝟙 y) :=
      (Prod.sectL C₁ y ⋙ T).map_add
    rw [h, hf, Preadditive.add_comp, ← h, ← h]
  · have hg : map₂ T (𝟙 x') (g + g') = map₂ T (𝟙 x') g + map₂ T (𝟙 x') g' :=
      (Prod.sectR x' C₂ ⋙ T).map_add
    rw [h, hg, Preadditive.comp_add, ← h, ← h]

omit hT in
/-- A functor of two variables is biadditive exactly when it preserves finite coproducts in each
variable. -/
theorem iff_preservesFiniteCoproducts [HasFiniteBiproducts C₁] [HasFiniteBiproducts C₂] :
    IsBiadditive T ↔ (∀ x, PreservesFiniteCoproducts (Prod.sectR x C₂ ⋙ T)) ∧
      ∀ y, PreservesFiniteCoproducts (Prod.sectL C₁ y ⋙ T) := by
  constructor
  · intro hT
    have := hT.additive_sectL
    have := hT.additive_sectR
    exact ⟨fun _ => ⟨fun _ => inferInstance⟩, fun _ => ⟨fun _ => inferInstance⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact of_additive (fun y => MultiAdditive.additive_of_preservesFiniteCoproducts _)
      fun x => MultiAdditive.additive_of_preservesFiniteCoproducts _

end IsBiadditive

section Tensor

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- The value of the tensor product functor on an identity in the second variable. -/
theorem map₂_tensor_id_right {X Y : B} (f : X ⟶ Y) (Z : B) : map₂ (tensor B) f (𝟙 Z) = f ▷ Z :=
  tensorHom_id f Z

/-- The value of the tensor product functor on an identity in the first variable. -/
theorem map₂_tensor_id_left {X Y : B} (f : X ⟶ Y) (Z : B) : map₂ (tensor B) (𝟙 Z) f = Z ◁ f :=
  id_tensorHom Z f

/-- The associativity isomorphisms as a natural transformation between functors on `(B × B) × B`. -/
@[simps]
def tensorAssociator (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] :
    (tensor B).prod (𝟭 B) ⋙ tensor B ⟶
      CategoryTheory.prod.associator B B B ⋙ (𝟭 B).prod (tensor B) ⋙ tensor B where
  app X := (α_ X.1.1 X.1.2 X.2).hom
  naturality _ _ f := associator_naturality f.1.1 f.1.2 f.2

/-- The tensor product of a preadditive monoidal category is biadditive. -/
theorem isBiadditive_tensor (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] [Preadditive B]
    [MonoidalPreadditive B] : IsBiadditive (tensor B) where
  map_add_left _ _ _ := MonoidalPreadditive.add_tensor _ _ _
  map_add_right _ _ _ := MonoidalPreadditive.tensor_add _ _ _

variable [Preadditive B]

/-- If tensoring with an object from the left and from the right preserves finite products, then the
tensor product is additive in both variables. -/
theorem monoidalPreadditive_of_preservesFiniteProducts [HasFiniteBiproducts B]
    (hL : ∀ X : B, PreservesFiniteProducts (tensorLeft X))
    (hR : ∀ X : B, PreservesFiniteProducts (tensorRight X)) : MonoidalPreadditive B := by
  have : HasZeroObject B := hasZeroObject_of_hasFiniteBiproducts B
  have h (F : B ⥤ B) [PreservesFiniteProducts F] : F.Additive :=
    F.additive_of_preserves_binary_products
  have hL (X : B) := h (tensorLeft X)
  have hR (X : B) := h (tensorRight X)
  exact
    { whiskerLeft_zero := fun {X _ _} => (tensorLeft X).map_zero _ _
      zero_whiskerRight := fun {X _ _} => (tensorRight X).map_zero _ _
      whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
      add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }

end Tensor

end HigherAlgebra
