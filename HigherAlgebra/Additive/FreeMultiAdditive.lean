module

public import HigherAlgebra.Additive.MultiAdditive
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# Formal sums of morphisms and multi-additive functors

Let `Free ℤ C` be the category with the objects of `C` and with formal sums of morphisms of `C` as
morphisms. For a family of categories `C j` we define a multi-additive functor `freePi C` from the
product of the categories `Free ℤ (C j)` to the category `Free ℤ (∀ j, C j)`. It multiplies the
coefficients.

This functor is universal in the following sense. Let `F` be a multi-additive functor on a product
of categories `A j`, and let `X j : C j ⥤ A j` be functors. Then `F` applied to formal sums of
morphisms of the `C j` factors through `freePi C`. So an identity between formal sums gives an
identity in the target of `F`, for all `F` and `X`.

Mathlib's `Free.lift` needs that the two categories have the same universe levels. We define the
functor `freeLift` without this condition.
-/

public section

open CategoryTheory

universe v v₁ v' u u₁ u' w

namespace HigherAlgebra.MultiAdditive

section EvalFree

variable {C : Type u} [Category.{v} C]

/-- Additive maps out of a group of formal sums are determined on the morphisms of `C`. -/
theorem free_addHom_ext {X Y : C} {M : Type*} [AddCommGroup M]
    {f g : ((Free.embedding ℤ C).obj X ⟶ (Free.embedding ℤ C).obj Y) →+ M}
    (h : ∀ φ, f ((Free.embedding ℤ C).map φ) = g ((Free.embedding ℤ C).map φ)) : f = g :=
  Finsupp.addHom_ext' fun φ => AddMonoidHom.ext_int (h φ)

/-- The additive map on formal sums with given values on the morphisms of `C`. -/
noncomputable def freeAddHom {X Y : C} {M : Type*} [AddCommGroup M] (f : (X ⟶ Y) → M) :
    ((Free.embedding ℤ C).obj X ⟶ (Free.embedding ℤ C).obj Y) →+ M :=
  Finsupp.liftAddHom fun φ => (zmultiplesHom M) (f φ)

/-- The values of `freeAddHom f` on the morphisms of `C`. -/
@[simp]
theorem freeAddHom_map {X Y : C} {M : Type*} [AddCommGroup M] (f : (X ⟶ Y) → M) (φ : X ⟶ Y) :
    freeAddHom f ((Free.embedding ℤ C).map φ) = f φ :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (G : C ⥤ D)

private lemma freeAddHom_id (X : C) :
    freeAddHom (fun φ : X ⟶ X => G.map φ) (𝟙 ((Free.embedding ℤ C).obj X)) = 𝟙 (G.obj X) := by
  rw [← (Free.embedding ℤ C).map_id X, freeAddHom_map, G.map_id]

private lemma freeAddHom_comp {X Y Z : C}
    (f : (Free.embedding ℤ C).obj X ⟶ (Free.embedding ℤ C).obj Y)
    (g : (Free.embedding ℤ C).obj Y ⟶ (Free.embedding ℤ C).obj Z) :
    freeAddHom (fun φ => G.map φ) (f ≫ g) =
      freeAddHom (fun φ => G.map φ) f ≫ freeAddHom (fun φ => G.map φ) g := by
  let a (X Y : C) := freeAddHom (X := X) (Y := Y) (fun φ => G.map φ)
  refine DFunLike.congr_fun (free_addHom_ext (f := (a X Z).comp (Preadditive.rightComp _ g))
    (g := (Preadditive.rightComp _ (a Y Z g)).comp (a X Y)) fun φ => ?_) f
  refine DFunLike.congr_fun (free_addHom_ext
    (f := (a X Z).comp (Preadditive.leftComp _ ((Free.embedding ℤ C).map φ)))
    (g := (Preadditive.leftComp _ (a X Y ((Free.embedding ℤ C).map φ))).comp (a Y Z))
    fun ψ => ?_) g
  change a X Z ((Free.embedding ℤ C).map φ ≫ (Free.embedding ℤ C).map ψ) =
    a X Y ((Free.embedding ℤ C).map φ) ≫ a Y Z ((Free.embedding ℤ C).map ψ)
  rw [← Functor.map_comp]
  simp only [a, freeAddHom_map, G.map_comp]

/-- The additive extension of a functor `G` to formal sums of morphisms. -/
@[expose] noncomputable def freeLift : Free ℤ C ⥤ D where
  obj X := G.obj X
  map {X Y} f := freeAddHom (C := C) (X := X) (Y := Y) (fun φ => G.map φ) f
  map_id X := by exact freeAddHom_id G X
  map_comp f g := by exact freeAddHom_comp G f g

/-- The functor `freeLift G` is additive. -/
instance : (freeLift G).Additive where
  map_add := map_add (freeAddHom (C := C) (fun φ => G.map φ)) _ _

/-- On the morphisms of `C` the functor `freeLift G` is `G`. -/
@[simp]
theorem freeLift_map_map {X Y : C} (φ : X ⟶ Y) :
    (freeLift G).map ((Free.embedding ℤ C).map φ) = G.map φ :=
  freeAddHom_map (C := C) (fun φ => G.map φ) φ

end EvalFree

variable {J : Type w} [Fintype J] [DecidableEq J] {C : J → Type u} [∀ j, Category.{v} (C j)]

/-- Functions that are additive in every variable are determined on families of morphisms. -/
private lemma eq_of_map {X Y : ∀ j, C j} {M : Type*} [AddCommGroup M]
    {G G' : (∀ j, (Free.embedding ℤ (C j)).obj (X j) ⟶ (Free.embedding ℤ (C j)).obj (Y j)) → M}
    (hG : ∀ f i x y, G (Function.update f i (x + y)) =
      G (Function.update f i x) + G (Function.update f i y))
    (hG' : ∀ f i x y, G' (Function.update f i (x + y)) =
      G' (Function.update f i x) + G' (Function.update f i y))
    (h : ∀ φ : ∀ j, X j ⟶ Y j, G (fun j => (Free.embedding ℤ (C j)).map (φ j)) =
      G' (fun j => (Free.embedding ℤ (C j)).map (φ j))) : G = G' := by
  have key (s : Finset J) :
      ∀ f, (∀ j ∉ s, ∃ φ, f j = (Free.embedding ℤ (C j)).map φ) → G f = G' f := by
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      choose φ hφ using fun j => hf j (Finset.notMem_empty j)
      rw [funext hφ, h]
    | insert i s hi ih =>
      intro f hf
      have := DFunLike.congr_fun (free_addHom_ext
        (f := AddMonoidHom.mk' (fun x => G (Function.update f i x)) (hG f i))
        (g := AddMonoidHom.mk' (fun x => G' (Function.update f i x)) (hG' f i))
        fun φ => ih _ fun j hj => ?_) (f i)
      · simpa using this
      · by_cases hji : j = i
        · subst hji
          exact ⟨φ, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hji]
          exact hf j (by simp [hji, hj])
  exact funext fun f => key Finset.univ f (by simp)

open scoped Classical in
/-- The product of a family of formal sums. Its coefficients are the products of the
coefficients. -/
noncomputable def freeProd {X Y : ∀ j, C j}
    (f : ∀ j, (Free.embedding ℤ (C j)).obj (X j) ⟶ (Free.embedding ℤ (C j)).obj (Y j)) :
    (Free.embedding ℤ (∀ j, C j)).obj X ⟶ (Free.embedding ℤ (∀ j, C j)).obj Y :=
  PiTensorProduct.ofFinsuppEquiv' (R := ℤ) (κ := fun j => (X j ⟶ Y j))
    (PiTensorProduct.tprod ℤ f)

/-- The product of a family of morphisms of the categories `C j` is the family itself. -/
theorem freeProd_map {X Y : ∀ j, C j} (φ : X ⟶ Y) :
    freeProd (fun j => (Free.embedding ℤ (C j)).map (φ j)) =
      (Free.embedding ℤ (∀ j, C j)).map φ := by
  classical
  refine (PiTensorProduct.ofFinsuppEquiv'_tprod_single (R := ℤ) φ fun _ => 1).trans ?_
  rw [Finset.prod_const_one]
  rfl

private lemma freeProd_update_add {X Y : ∀ j, C j}
    (f : ∀ j, (Free.embedding ℤ (C j)).obj (X j) ⟶ (Free.embedding ℤ (C j)).obj (Y j)) (i : J)
    (x y : (Free.embedding ℤ (C i)).obj (X i) ⟶ (Free.embedding ℤ (C i)).obj (Y i)) :
    freeProd (Function.update f i (x + y)) =
      freeProd (Function.update f i x) + freeProd (Function.update f i y) :=
  (congrArg _ ((PiTensorProduct.tprod ℤ).map_update_add f i x y)).trans (map_add _ _ _)

omit [Fintype J] in
private lemma update_comp {A : J → Type*} [∀ j, Category* (A j)] {X Y Z : ∀ j, A j}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : J) (x : X i ⟶ Y i) :
    (fun j => (Function.update f i x : X ⟶ Y) j ≫ g j) =
      Function.update (fun j => f j ≫ g j) i (x ≫ g i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [Fintype J] in
private lemma comp_update {A : J → Type*} [∀ j, Category* (A j)] {X Y Z : ∀ j, A j}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : J) (x : Y i ⟶ Z i) :
    (fun j => f j ≫ (Function.update g i x : Y ⟶ Z) j) =
      Function.update (fun j => f j ≫ g j) i (f i ≫ x) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma freeProd_comp {X Y Z : ∀ j, C j}
    (f : ∀ j, (Free.embedding ℤ (C j)).obj (X j) ⟶ (Free.embedding ℤ (C j)).obj (Y j))
    (g : ∀ j, (Free.embedding ℤ (C j)).obj (Y j) ⟶ (Free.embedding ℤ (C j)).obj (Z j)) :
    freeProd (fun j => f j ≫ g j) = freeProd f ≫ freeProd g := by
  refine congrFun (eq_of_map (G := fun f => freeProd fun j => f j ≫ g j)
    (G' := fun f => freeProd f ≫ freeProd g) (fun f i x y => ?_) (fun f i x y => ?_) fun φ => ?_) f
  · rw [update_comp, update_comp, update_comp, Preadditive.add_comp, freeProd_update_add]
  · rw [freeProd_update_add, Preadditive.add_comp]
  refine congrFun (eq_of_map (G := fun g => freeProd fun j =>
    (Free.embedding ℤ (C j)).map (φ j) ≫ g j)
      (G' := fun g => freeProd (fun j => (Free.embedding ℤ (C j)).map (φ j)) ≫ freeProd g)
      (fun f i x y => ?_) (fun f i x y => ?_) fun ψ => ?_) g
  · rw [comp_update, comp_update, comp_update, Preadditive.comp_add, freeProd_update_add]
  · rw [freeProd_update_add, Preadditive.comp_add]
  · simp only [← Functor.map_comp]
    exact ((freeProd_map (φ ≫ ψ)).trans (Functor.map_comp _ _ _)).trans
      (congrArg₂ _ (freeProd_map φ) (freeProd_map ψ)).symm

private lemma freeProd_id (X : ∀ j, C j) :
    freeProd (fun j => 𝟙 ((Free.embedding ℤ (C j)).obj (X j))) =
      𝟙 ((Free.embedding ℤ (∀ j, C j)).obj X) := by
  refine Eq.trans (congrArg freeProd (funext fun j => ?_))
    ((freeProd_map (𝟙 X)).trans (CategoryTheory.Functor.map_id _ _))
  exact ((Free.embedding ℤ (C j)).map_id (X j)).symm

variable (C) in
/-- The universal multi-additive functor on formal sums of morphisms. On families of morphisms of
the categories `C j` it is the identity. -/
@[expose] noncomputable def freePi : (∀ j, Free ℤ (C j)) ⥤ Free ℤ (∀ j, C j) where
  obj X := X
  map {X Y} f := freeProd (C := C) (X := X) (Y := Y) f
  map_id X := by exact freeProd_id (C := C) X
  map_comp {X Y Z} f g := by exact freeProd_comp (C := C) (X := X) (Y := Y) (Z := Z) f g

/-- The values of `freePi C` on families of morphisms of the categories `C j`. -/
theorem freePi_map_map {X Y : ∀ j, C j} (φ : X ⟶ Y) :
    (freePi C).map (X := fun j => (Free.embedding ℤ (C j)).obj (X j))
        (Y := fun j => (Free.embedding ℤ (C j)).obj (Y j))
        (fun j => (Free.embedding ℤ (C j)).map (φ j)) =
      (Free.embedding ℤ (∀ j, C j)).map φ :=
  freeProd_map φ

variable (C) in
/-- The functor `freePi C` is multi-additive. -/
theorem isMultiAdditive_freePi : IsMultiAdditive (freePi C) :=
  fun X Y f i g g' => freeProd_update_add (C := C) (X := X) (Y := Y) f i g g'

variable {A : J → Type u₁} [∀ j, Category.{v₁} (A j)] [∀ j, Preadditive (A j)] {B : Type u'}
  [Category.{v'} B] [Preadditive B] {F : (∀ j, A j) ⥤ B}

/-- A multi-additive functor on formal sums of morphisms factors through `freePi C`. -/
theorem freeLift_map_freePi_map (hF : IsMultiAdditive F) (G : ∀ j, C j ⥤ A j) {X Y : ∀ j, C j}
    (f : ∀ j, (Free.embedding ℤ (C j)).obj (X j) ⟶ (Free.embedding ℤ (C j)).obj (Y j)) :
    (freeLift (Functor.pi G ⋙ F)).map ((freePi C).map
        (X := fun j => (Free.embedding ℤ (C j)).obj (X j))
        (Y := fun j => (Free.embedding ℤ (C j)).obj (Y j)) f) =
      F.map (X := fun j => (G j).obj (X j)) (Y := fun j => (G j).obj (Y j))
        fun j => (freeLift (G j)).map (f j) := by
  refine congrFun (eq_of_map
    (G := fun f => (freeLift (Functor.pi G ⋙ F)).map ((freePi C).map
        (X := fun j => (Free.embedding ℤ (C j)).obj (X j))
        (Y := fun j => (Free.embedding ℤ (C j)).obj (Y j)) f))
    (G' := fun f => F.map (X := fun j => (G j).obj (X j)) (Y := fun j => (G j).obj (Y j))
      fun j => (freeLift (G j)).map (f j)) (fun f i x y => ?_) (fun f i x y => ?_) fun φ => ?_) f
  · exact (congrArg _ (isMultiAdditive_freePi C _ _ _ _ _ _)).trans (Functor.map_add _)
  · have h (z) : (fun j => (freeLift (G j)).map (Function.update f i z j)) =
        Function.update (fun j => (freeLift (G j)).map (f j)) i ((freeLift (G i)).map z) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    refine (congrArg F.map (h _)).trans (Eq.trans ?_
      (congrArg₂ (· + ·) (congrArg F.map (h _)) (congrArg F.map (h _))).symm)
    rw [Functor.map_add]
    exact hF _ _ _ _ _ _
  · refine (congrArg _ (freePi_map_map φ)).trans
      ((freeLift_map_map (Functor.pi G ⋙ F) φ).trans ?_)
    exact congrArg F.map (funext fun j => (freeLift_map_map (G j) (φ j)).symm)

end HigherAlgebra.MultiAdditive
