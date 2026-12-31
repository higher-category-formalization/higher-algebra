module

public import HigherAlgebra.Monoidal.ListTensorJoin

/-!
# Maps between ordered tensor products

A family of maps `f i : X i ⟶ Y i` gives a map `listTensorMap f l` from the tensor product of the
`X i` along a list `l` to the tensor product of the `Y i`. This file proves that it is functorial in
the family and compatible with the canonical maps `permute`, `split` and `join`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I J : Type w} {X Y Z : I → C}

/-- The tensor product of the maps `f i` for `i` in a list. -/
def listTensorMap (f : ∀ i, X i ⟶ Y i) : ∀ l : List I, listTensor X l ⟶ listTensor Y l
  | [] => 𝟙 _
  | i :: l => f i ⊗ₘ listTensorMap f l

/-- The tensor product of identities is the identity. -/
@[simp]
lemma listTensorMap_id (l : List I) : listTensorMap (fun i ↦ 𝟙 (X i)) l = 𝟙 _ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listTensorMap, ih]
    exact id_tensorHom_id _ _

/-- The tensor product of composites is the composite of the tensor products. -/
@[reassoc]
lemma listTensorMap_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) (l : List I) :
    listTensorMap (fun i ↦ f i ≫ g i) l = listTensorMap f l ≫ listTensorMap g l := by
  induction l with
  | nil => exact (Category.id_comp _).symm
  | cons i l ih => rw [listTensorMap, ih, listTensorMap, listTensorMap, tensorHom_comp_tensorHom]

/-- The tensor product of isomorphisms is an isomorphism. -/
instance isIso_listTensorMap (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] (l : List I) :
    IsIso (listTensorMap f l) := by
  induction l with
  | nil => exact inferInstanceAs (IsIso (𝟙 _))
  | cons i l ih => exact inferInstanceAs (IsIso (f i ⊗ₘ listTensorMap f l))

/-- If the maps of all blocks are isomorphisms, their join is an isomorphism. -/
theorem isIso_join {l : J → List I} {Y : J → C} (f : ∀ j, listTensor X (l j) ⟶ Y j)
    [∀ j, IsIso (f j)] (m : List J) : IsIso (join X f m) := by
  induction m with
  | nil => exact inferInstanceAs (IsIso (𝟙 _))
  | cons j m ih => rw [join_cons]; infer_instance

/-- Joining the blocks is compatible with maps of the values. -/
@[reassoc]
lemma join_comp_listTensorMap {l : J → List I} {Y Y' : J → C} (f : ∀ j, listTensor X (l j) ⟶ Y j)
    (g : ∀ j, Y j ⟶ Y' j) (m : List J) :
    join X (fun j ↦ f j ≫ g j) m = join X f m ≫ listTensorMap g m := by
  induction m with
  | nil => exact (Category.id_comp _).symm
  | cons j m ih =>
    rw [join_cons, ih, join_cons, listTensorMap, Category.assoc, tensorHom_comp_tensorHom]

variable [SymmetricCategory C]

/-- The canonical maps `permute` are natural. -/
@[reassoc]
lemma permute_naturality (f : ∀ i, X i ⟶ Y i) {l l₀ : List I} (h : l.Perm l₀) (h₀ : l₀.Nodup) :
    permute X l l₀ h h₀ ≫ listTensorMap f l₀ = listTensorMap f l ≫ permute Y l l₀ h h₀ := by
  have hs {l l' : List I} (s : AdjSwap l l') :
      listTensorMap f l ≫ swap Y s = swap X s ≫ listTensorMap f l' := by
    induction s with
    | head x y r => exact exchange_naturality (f x) (f y) (listTensorMap f r)
    | tail b s ih =>
      change (f b ⊗ₘ listTensorMap f _) ≫ Y b ◁ swap Y s = X b ◁ swap X s ≫ (f b ⊗ₘ _)
      rw [tensorHom_comp_whiskerLeft, ih, whiskerLeft_comp_tensorHom]
  have := permute_induction X (𝟭 C) h₀ (fun l h ↦ listTensorMap f l ≫ permute Y l l₀ h h₀)
    (fun l l' h h' s ↦ by
      rw [permute_swap Y h h' h₀ s, reassoc_of% hs s]
      rfl) l h
  rw [this, permute_self, Category.comp_id]
  rfl

end ListTensor

end HigherAlgebra
