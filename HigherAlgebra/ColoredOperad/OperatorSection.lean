module

public import HigherAlgebra.ColoredOperad.OperatorsOfSymmetricMonoidal
public import HigherAlgebra.Monoidal.IteratedMultiplication

/-!
# Sections for a symmetric monoidal category

Let `C` be a symmetric monoidal category. We study the sections of the projection from the category
of operators of `C` to finite pointed sets. An `OperatorSection C` describes such a section by its
values, which are families of objects of `C`, and by maps out of tensor products along ordered
fibers. Every section arises in this way (`OperatorSection.exists_toFunctor_eq`).

A section `s` has an underlying object `s.carrier`, its value at `⟨1⟩`. For a list `l` of ordinary
elements of `S`, the indicator map of `l` gives a map `s.mul l` from the tensor product of the
values along `l` to the underlying object. For lists with one entry this is the comparison map
`s.comparison S i`, up to a unitor.

Suppose that the comparison maps are isomorphisms. Then `s.mul` is the iterated multiplication for a
unit and a multiplication on the underlying object (`mul_eq_iteratedMul`). The proof is by induction
on the list, where a map to `⟨2⟩` separates the first entry from the others. As `s.mul` does not
depend on the order of the list, the underlying object is a commutative monoid object.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

open ListTensor FinitePointed

namespace ColoredOperad

open Operators

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A section of the projection from the category of operators of `C` to finite pointed sets, given
by families of objects and maps out of tensor products. -/
structure OperatorSection where
  /-- The family of objects over a finite pointed set. -/
  obj (S : FinitePointed.{w}) : ULift.{w} (Fin S.arity) → C
  /-- The components of the morphism over `α`. -/
  map {S T : FinitePointed.{w}} (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) :
    listTensor (obj S) (fiberList α j) ⟶ obj T j
  /-- The morphism over an identity is the identity. -/
  ofTensor_map_id (S : FinitePointed.{w}) : ofTensor (A := of _ S (obj S)) (B := of _ S (obj S))
    (𝟙 S) (map (𝟙 S)) = 𝟙 _
  /-- The morphisms are compatible with composition. -/
  ofTensor_map_comp {S T U : FinitePointed.{w}} (α : S ⟶ T) (β : T ⟶ U) :
    ofTensor (A := of _ S (obj S)) (B := of _ U (obj U)) (α ≫ β) (map (α ≫ β)) =
      ofTensor (B := of _ T (obj T)) α (map α) ≫ ofTensor β (map β)

namespace OperatorSection

variable {C} (s : OperatorSection.{w} C)

/-- The functor given by the data of a section. -/
@[simps]
noncomputable def toFunctor : FinitePointed.{w} ⥤ (ofSymmetricMonoidal.{w} C).Operators where
  obj S := of _ S (s.obj S)
  map {S T} α := ofTensor (A := of _ S (s.obj S)) (B := of _ T (s.obj T)) α (s.map α)
  map_id := s.ofTensor_map_id
  map_comp := s.ofTensor_map_comp

/-- The functor given by the data of a section is a section of the projection. -/
theorem toFunctor_comp_projection :
    s.toFunctor ⋙ (ofSymmetricMonoidal.{w} C).projection = 𝟭 _ :=
  rfl

/-- Every section of the projection is given by an `OperatorSection`. -/
theorem exists_toFunctor_eq (G : FinitePointed.{w} ⥤ (ofSymmetricMonoidal.{w} C).Operators)
    (h : G ⋙ (ofSymmetricMonoidal.{w} C).projection = 𝟭 _) :
    ∃ s : OperatorSection.{w} C, s.toFunctor = G := by
  have ho (S : FinitePointed.{w}) : ∃ X, G.obj S = of _ S X := by
    have hS := Functor.congr_obj h S
    change (G.obj S).1 = S at hS
    generalize G.obj S = A at hS ⊢
    obtain ⟨T, X⟩ := A
    obtain rfl : T = S := hS
    exact ⟨X, rfl⟩
  choose X hX using ho
  have hm {S T : FinitePointed.{w}} (α : S ⟶ T) : ∃ f, ofTensor (A := of _ S (X S))
      (B := of _ T (X T)) α f = eqToHom (hX S).symm ≫ G.map α ≫ eqToHom (hX T) := by
    refine exists_ofTensor_eq (A := of _ S (X S)) (B := of _ T (X T)) _ ?_
    have := Functor.congr_hom h α
    rw [Functor.comp_map] at this
    rw [Functor.map_comp, Functor.map_comp, this, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (Category.id_comp _).trans (Category.comp_id _)
  choose φ hφ using @hm
  refine ⟨⟨X, φ, fun S ↦ ?_, fun α β ↦ ?_⟩, CategoryTheory.Functor.ext (fun S ↦ (hX S).symm)
    fun S T α ↦ hφ α⟩
  · rw [hφ]
    simp
  · rw [hφ, hφ, hφ]
    simp

/-- The component of the morphism over a composite. -/
theorem map_comp {S T U : FinitePointed.{w}} (α : S ⟶ T) (β : T ⟶ U) (k) :
    s.map (α ≫ β) k = permute (s.obj S) _ _ (perm_fiberList_comp α β k)
      (nodup_flatMap_fiberList α (nodup_fiberList β k)) ≫ join (s.obj S) (s.map α) (fiberList β k) ≫
        s.map β k :=
  congrFun (ofTensor_injective (A := of _ S (s.obj S)) (B := of _ U (s.obj U)) _
    ((s.ofTensor_map_comp α β).trans (ofTensor_comp (A := of _ S (s.obj S)) (B := of _ T (s.obj T))
      (D := of _ U (s.obj U)) α (s.map α) β (s.map β)))) k

/-! ### Multiplication along lists -/

/-- The underlying object of a section is its value at `⟨1⟩`. -/
abbrev carrier : C := s.obj (FinitePointed.obj 1) ⟨0⟩

variable {S T : FinitePointed.{w}} {l l' : List (ULift.{w} (Fin S.arity))}

/-- The map from the tensor product of the values along a list to the underlying object. -/
noncomputable def mul (l : List (ULift.{w} (Fin S.arity))) (hl : l.Nodup) :
    listTensor (s.obj S) l ⟶ s.carrier :=
  permute (s.obj S) l _ (perm_fiberList_indicator hl) (nodup_fiberList _ _) ≫
    s.map (indicator l) ⟨0⟩

/-- The multiplication along a list can be computed with every map to `⟨1⟩` whose ordered fiber is a
permutation of the list. -/
theorem mul_eq {α : S ⟶ FinitePointed.obj 1} (h : l.Perm (fiberList α ⟨0⟩)) :
    s.mul l (h.nodup_iff.2 (nodup_fiberList α _)) =
      permute (s.obj S) l _ h (nodup_fiberList _ _) ≫ s.map α ⟨0⟩ := by
  obtain rfl := eq_indicator h
  rfl

/-- The multiplication along a list does not depend on the order of the list. -/
@[reassoc]
theorem permute_mul (h : l.Perm l') (hl' : l'.Nodup) :
    permute (s.obj S) l l' h hl' ≫ s.mul l' hl' = s.mul l (h.nodup_iff.2 hl') := by
  rw [mul, permute_trans_assoc]
  exact (s.mul_eq (h.trans (perm_fiberList_indicator hl'))).symm

/-- The multiplication along a list of fibers is computed in two steps. -/
theorem mul_flatMap (β : S ⟶ T) (m : List (ULift.{w} (Fin T.arity))) (hm : m.Nodup) :
    s.mul (m.flatMap (fiberList β)) (nodup_flatMap_fiberList β hm) =
      join (s.obj S) (s.map β) m ≫ s.mul m hm := by
  have hp := perm_fiberList_indicator (nodup_flatMap_fiberList β hm)
  rw [← comp_indicator] at hp
  rw [s.mul_eq hp, map_comp, permute_trans_assoc, mul]
  exact (reassoc_of% permute_join_right (s.obj S) (s.map β) (perm_fiberList_indicator hm)
    (nodup_fiberList _ _) _ _) _

/-- The map from a value of the section to the underlying object. -/
noncomputable def comparison (S : FinitePointed.{w}) (i : ULift.{w} (Fin S.arity)) :
    s.obj S i ⟶ s.carrier :=
  (ρ_ _).inv ≫ s.mul [i] (List.nodup_singleton i)

/-- The components of a section followed by the comparison maps. -/
@[reassoc]
theorem map_comparison (β : S ⟶ T) (j : ULift.{w} (Fin T.arity)) :
    s.map β j ≫ s.comparison T j = s.mul (fiberList β j) (nodup_fiberList β j) := by
  have h : [j].flatMap (fiberList β) = fiberList β j := List.flatMap_singleton _ _
  have e := s.mul_flatMap β [j] (List.nodup_singleton j)
  rw [join_singleton _ _ j (congrArg _ h),
    ← permute_eq_eqToHom _ h (.of_eq h) (nodup_fiberList β j),
    ← s.permute_mul (.of_eq h) (nodup_fiberList β j)] at e
  simp only [Category.assoc] at e
  exact ((cancel_epi _).1 e).symm

/-- The unit of the underlying object. -/
noncomputable def unit : 𝟙_ C ⟶ s.carrier := s.mul (S := FinitePointed.obj 0) [] List.nodup_nil

/-- The multiplication along the empty list is the unit. -/
theorem mul_nil : s.mul (S := S) [] List.nodup_nil = s.unit :=
  (s.mul_flatMap (indicator [] ≫ ⟨fun _ ↦ none, rfl⟩ : S ⟶ FinitePointed.obj 0) []
    List.nodup_nil).trans (Category.id_comp _)

variable [∀ S i, IsIso (s.comparison S i)]

private lemma nodup_pair : [(⟨0⟩ : ULift.{w} (Fin (FinitePointed.obj.{w} 2).arity)), ⟨1⟩].Nodup :=
  by simp

/-- The binary multiplication of the underlying object. -/
noncomputable def binaryMul : s.carrier ⊗ s.carrier ⟶ s.carrier :=
  s.carrier ◁ (ρ_ _).inv ≫ inv (listTensorMap (s.comparison (FinitePointed.obj 2)) [⟨0⟩, ⟨1⟩]) ≫
    s.mul (S := FinitePointed.obj 2) [⟨0⟩, ⟨1⟩] (by exact nodup_pair)

/-- The multiplication along a list, split into the first entry and the others. -/
theorem mul_cons (i : ULift.{w} (Fin S.arity)) (l : List (ULift.{w} (Fin S.arity)))
    (h : (i :: l).Nodup) :
    s.mul (i :: l) h = (s.comparison S i ⊗ₘ s.mul l (List.nodup_cons.1 h).2) ≫ s.binaryMul := by
  have hl := (List.nodup_cons.1 h).2
  obtain ⟨β, h₀, h₁⟩ := exists_perm_fiberList (List.nodup_singleton i) hl
    (by simpa using (List.nodup_cons.1 h).1)
  let L (j : ULift.{w} (Fin (FinitePointed.obj.{w} 2).arity)) : List (ULift.{w} (Fin S.arity)) :=
    Fin.cases [i] (fun _ ↦ l) j.down
  have hL (j) : (L j).Perm (fiberList β j) := by
    obtain ⟨j⟩ := j
    change Fin 2 at j
    fin_cases j
    exacts [h₀, h₁]
  have hn (j) : (L j).Nodup := (hL j).nodup_iff.2 (nodup_fiberList β j)
  have e₀ : i :: l = [⟨0⟩, ⟨1⟩].flatMap L := (List.append_nil (i :: l)).symm
  have hp : ([⟨0⟩, ⟨1⟩].flatMap L).Perm ([⟨0⟩, ⟨1⟩].flatMap (fiberList β)) :=
    List.Perm.flatMap_left _ fun j _ ↦ hL j
  have hp' := nodup_flatMap_fiberList β nodup_pair
  rw [← s.permute_mul (.of_eq e₀) (hp.nodup_iff.2 hp'), ← s.permute_mul hp hp',
    s.mul_flatMap β _ nodup_pair, binaryMul]
  have e₁ := join_comp_listTensorMap (X := s.obj S) (s.map β) (s.comparison _) [⟨0⟩, ⟨1⟩]
  rw [← cancel_mono (inv (listTensorMap (s.comparison _) [⟨0⟩, ⟨1⟩])), Category.assoc,
    IsIso.hom_inv_id, Category.comp_id] at e₁
  rw [← e₁, funext fun j ↦ s.map_comparison β j]
  have e₂ := permute_join_left (s.obj S) (l := L) (fun j ↦ s.mul (L j) (hn j))
    (fun j ↦ s.mul (fiberList β j) (nodup_fiberList β j)) hL (nodup_fiberList β)
    (fun j ↦ (s.permute_mul (hL j) _).symm) [⟨0⟩, ⟨1⟩] hp hp'
  rw [Category.assoc, reassoc_of% e₂, join_pair (s.obj S) (l := L) _ ⟨0⟩ ⟨1⟩ (congrArg _ e₀.symm),
    permute_eq_eqToHom _ e₀]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have e₃ : split (s.obj S) [i] l ≫ (s.mul [i] (List.nodup_singleton i) ⊗ₘ s.mul l hl) =
      s.comparison S i ⊗ₘ s.mul l hl := by
    change (_ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ _ = _
    rw [comparison]
    simp [tensorHom_def]
  exact (Category.id_comp _).trans ((reassoc_of% e₃) _)

/-- The multiplication along a list is the iterated multiplication of the underlying object. -/
theorem mul_eq_iteratedMul (l : List (ULift.{w} (Fin S.arity))) (hl : l.Nodup) :
    s.mul l hl = listTensorMap (s.comparison S) l ≫ iteratedMul s.unit s.binaryMul l := by
  induction l with
  | nil => exact s.mul_nil.trans (Category.id_comp _).symm
  | cons i l ih =>
    rw [mul_cons, ih, listTensorMap, iteratedMul, tensorHom_comp_whiskerLeft_assoc]

private lemma permute_iteratedMul' (h : l.Perm l') (hl' : l'.Nodup) :
    permute (fun _ ↦ s.carrier) l l' h hl' ≫ iteratedMul s.unit s.binaryMul l' =
      iteratedMul s.unit s.binaryMul l := by
  rw [← cancel_epi (listTensorMap (s.comparison S) l), ← s.mul_eq_iteratedMul l (h.nodup_iff.2 hl'),
    ← permute_naturality_assoc, ← s.mul_eq_iteratedMul l' hl', permute_mul]

/-- The unit is a right unit of the multiplication. -/
theorem whiskerLeft_unit_binaryMul : s.carrier ◁ s.unit ≫ s.binaryMul = (ρ_ _).hom := by
  have h := s.mul_cons (S := FinitePointed.obj 1) ⟨0⟩ [] (List.nodup_singleton _)
  rw [mul_nil, tensorHom_def, Category.assoc, ← cancel_epi (ρ_ _).inv] at h
  have h' : s.comparison _ _ = _ := h
  rw [← rightUnitor_inv_naturality_assoc, eq_comm, ← Category.comp_id (s.comparison _ _),
    Category.assoc, cancel_epi, Category.id_comp, Iso.inv_comp_eq, Category.comp_id] at h'
  exact h'

/-- The product of three factors does not change under an exchange of the first two factors. -/
theorem exchange_binaryMul : exchange s.carrier s.carrier s.carrier ≫
    s.carrier ◁ s.binaryMul ≫ s.binaryMul = s.carrier ◁ s.binaryMul ≫ s.binaryMul := by
  let S := FinitePointed.obj.{w} 3
  let i (j : Fin 3) : ULift.{w} (Fin S.arity) := ⟨j⟩
  have hn : [i 1, i 0, i 2].Nodup := by simp [i]
  have h := s.permute_iteratedMul' (S := S) (.swap (i 1) (i 0) [i 2]) hn
  rw [permute_swap _ _ (.refl _) hn (.head (i 0) (i 1) [i 2]), permute_self, Category.comp_id] at h
  have hu := s.whiskerLeft_unit_binaryMul
  simp only [iteratedMul, swap, hu] at h
  have h' := exchange_naturality (𝟙 s.carrier) (𝟙 s.carrier) (ρ_ s.carrier).hom
  simp only [id_tensorHom] at h'
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
  exact (cancel_epi _).1 (((reassoc_of% h') _).trans h)

/-- The underlying commutative monoid object of a section whose comparison maps are
isomorphisms. -/
noncomputable def toCommMon : CommMon C :=
  commMonOfExchange s.unit s.binaryMul s.whiskerLeft_unit_binaryMul s.exchange_binaryMul

end OperatorSection

end ColoredOperad

end HigherAlgebra
