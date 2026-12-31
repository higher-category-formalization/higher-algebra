module

public import HigherAlgebra.Monoidal.ListTensorJoin

/-!
# Tensor products of lists of objects

For a family of objects `X i` and a list `l` of indices, `listTensor X l` is a tensor product along
`l`. It is equal to the tensor product `tensorObjects (l.map X)` of a list of objects, which is
defined by `List.foldr`. This file describes the exchange of two neighbours and the maps `split` and
`join` for lists of objects and compares them with those for lists of indices.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I J : Type w}

/-- The tensor product of a list of objects. The brackets are on the right, and the last factor is
the unit. -/
def tensorObjects (L : List C) : C := L.foldr (· ⊗ ·) (𝟙_ C)

/-- The tensor product along a list of indices is the tensor product of the list of objects. -/
theorem tensorObjects_map (X : I → C) (l : List I) : tensorObjects (l.map X) = listTensor X l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (X i ⊗ ·) ih

/-- The map from the tensor product of a concatenation to the tensor product of the two parts. -/
def splitObjects (L R : List C) : tensorObjects (L ++ R) ⟶ tensorObjects L ⊗ tensorObjects R :=
  List.rec (λ_ _).inv (fun X _ f ↦ X ◁ f ≫ (α_ _ _ _).inv) L

/-- The tensor product of the maps `φ j` for `j` in a list, after the brackets are moved. -/
def joinObjects (L : J → List C) (Y : J → C) (φ : ∀ j, tensorObjects (L j) ⟶ Y j) (m : List J) :
    tensorObjects (m.flatMap L) ⟶ tensorObjects (m.map Y) :=
  List.rec (𝟙 _) (fun j _ f ↦ splitObjects _ _ ≫ (φ j ⊗ₘ f)) m

/-- `splitObjects` agrees with `split`. -/
theorem splitObjects_eq (X : I → C) (l r : List I) {L R : List C} (hL : L = l.map X)
    (hR : R = r.map X) (h : tensorObjects (L ++ R) = listTensor X (l ++ r)) :
    splitObjects L R = eqToHom h ≫ split X l r ≫
      (eqToHom (hL ▸ tensorObjects_map X l).symm ⊗ₘ eqToHom (hR ▸ tensorObjects_map X r).symm) := by
  subst hL hR
  induction l with
  | nil =>
    have key {P Q : C} (h : P = Q) : (λ_ P).inv =
        eqToHom h ≫ (λ_ Q).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ eqToHom h.symm) := by
      subst h; simp
    exact key (tensorObjects_map X r)
  | cons i l ih =>
    have h' : tensorObjects (l.map X ++ r.map X) = listTensor X (l ++ r) := by
      rw [← List.map_append, tensorObjects_map]
    refine (congrArg (X i ◁ · ≫ (α_ _ _ _).inv) (ih h')).trans ?_
    have e₁ : eqToHom h = X i ◁ eqToHom h' := (eqToHom_tensor (C := C) rfl h' _).trans (by simp)
    have e₂ : (eqToHom (tensorObjects_map X (i :: l)).symm : listTensor X (i :: l) ⟶ _) =
        X i ◁ eqToHom (tensorObjects_map X l).symm :=
      (eqToHom_tensor (C := C) rfl (tensorObjects_map X l).symm _).trans (by simp)
    rw [e₁, split_cons, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ X i ◁ split X l r ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (fun f ↦ (α_ _ _ _).inv ≫ (f ⊗ₘ _)) e₂.symm)
    rw [← id_tensorHom, ← id_tensorHom, associator_inv_naturality]

/-- `joinObjects` agrees with `join`. -/
theorem joinObjects_eq (X : I → C) (Y : J → C) (l : J → List I)
    (φ : ∀ j, listTensor X (l j) ⟶ Y j) (m : List J)
    (h : tensorObjects (m.flatMap fun j ↦ (l j).map X) = listTensor X (m.flatMap l)) :
    joinObjects (fun j ↦ (l j).map X) Y (fun j ↦ eqToHom (tensorObjects_map X (l j)) ≫ φ j) m =
      eqToHom h ≫ join X φ m ≫ eqToHom (tensorObjects_map Y m).symm := by
  induction m with
  | nil => exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  | cons j m ih =>
    have h' : (m.flatMap fun j ↦ (l j).map X) = (m.flatMap l).map X := List.map_flatMap.symm
    have e : (eqToHom (tensorObjects_map Y (j :: m)).symm : listTensor Y (j :: m) ⟶ _) =
        Y j ◁ eqToHom (tensorObjects_map Y m).symm :=
      (eqToHom_tensor (C := C) rfl (tensorObjects_map Y m).symm _).trans (by simp)
    refine (congrArg (fun f ↦ splitObjects _ _ ≫ (_ ⊗ₘ f))
      (ih (h' ▸ tensorObjects_map X _))).trans ?_
    rw [splitObjects_eq X (l j) (m.flatMap l) rfl h' h, e, join_cons]
    refine Eq.trans ?_ (congrArg (eqToHom h ≫ ·) (Category.assoc _ _ _).symm)
    simp only [Category.assoc]
    refine congrArg (eqToHom h ≫ split X _ _ ≫ ·) ?_
    rw [tensorHom_comp_tensorHom, eqToHom_trans_assoc, eqToHom_trans_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
      Category.comp_id]

variable [SymmetricCategory C]

/-- The exchange of `x` and `y` after the list `p`, for lists of objects. -/
def swapObjects (X : I → C) (p : List I) (x y : I) (r : List I) :
    tensorObjects ((p ++ x :: y :: r).map X) ⟶ tensorObjects ((p ++ y :: x :: r).map X) :=
  List.rec ((α_ _ _ _).inv ≫ (β_ (X x) (X y)).hom ▷ _ ≫ (α_ _ _ _).hom) (fun i _ f ↦ X i ◁ f) p

/-- `swapObjects` agrees with `swapAfter`. -/
theorem swapObjects_eq (X : I → C) (p : List I) (x y : I) (r : List I) :
    swapObjects X p x y r = eqToHom (tensorObjects_map X _) ≫ swapAfter X p x y r ≫
      eqToHom (tensorObjects_map X _).symm := by
  induction p with
  | nil =>
    have key {P Q : C} (h : P = Q) : exchange (X x) (X y) P =
        eqToHom (by rw [h]) ≫ exchange (X x) (X y) Q ≫ eqToHom (by rw [h]) := by
      subst h; simp
    exact key (tensorObjects_map X r)
  | cons i p ih =>
    have key {P P' Q Q' : C} (h : P = P') (h' : Q' = Q) (f : P' ⟶ Q') :
        X i ◁ (eqToHom h ≫ f ≫ eqToHom h') =
          eqToHom (by rw [h]) ≫ X i ◁ f ≫ eqToHom (by rw [h']) := by
      subst h h'; simp
    exact (congrArg (X i ◁ ·) ih).trans (key _ _ _)

end ListTensor

end HigherAlgebra
