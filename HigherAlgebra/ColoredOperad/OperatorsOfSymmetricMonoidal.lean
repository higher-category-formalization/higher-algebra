module

public import HigherAlgebra.ColoredOperad.OfSymmetricMonoidal
public import HigherAlgebra.ColoredOperad.Operators
public import HigherAlgebra.FinitePointed.FiberList
public import HigherAlgebra.Monoidal.ListTensorMap

/-!
# The category of operators of a symmetric monoidal category

A symmetric monoidal category `C` is a colored operad, so it has a category of operators. Its
objects are finite families of objects of `C`. An operation of this colored operad is defined
without a choice of an order of the inputs. This file describes the morphisms with the increasing
order of the inputs.

* `TensorOperation.fiberEquiv` identifies the operations indexed by the fiber of a map `α` of finite
  pointed sets over `j` with the maps out of the tensor product along `fiberList α j`.
* `Operators.ofTensor α f` is the morphism over `α` with components `f j`. Every morphism over `α`
  has this form for unique components.
* `Operators.ofTensor_comp` describes the composition. The canonical map `permute` compares the
  ordered fiber of a composite with the ordered fibers of the two maps, and `join` tensors the
  components of the first morphism.
* `Operators.ofFamily φ` is the morphism over an identity given by a family of maps `φ j`. It is an
  isomorphism exactly when all maps `φ j` are isomorphisms.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

open ListTensor FinitePointed

namespace ColoredOperad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace TensorOperation

variable {S T U : FinitePointed.{w}}

/-- The ordered fiber as a list of elements of the fiber. -/
private def fiberOrder (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) : List (Fiber α j) :=
  (fiberList α j).attachWith _ fun _ ↦ mem_fiberList.1

private theorem map_fiberOrder (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) :
    (fiberOrder α j).map Subtype.val = fiberList α j :=
  List.attachWith_map_subtype_val _

private theorem isOrder_fiberOrder (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) :
    IsOrder (fiberOrder α j) :=
  ⟨.of_map Subtype.val (map_fiberOrder α j ▸ nodup_fiberList α j),
    fun i ↦ (List.mem_attachWith _ _).2 (mem_fiberList.2 i.2)⟩

omit [SymmetricCategory C] in
private theorem listTensor_fiberOrder (α : S ⟶ T) (j : ULift.{w} (Fin T.arity))
    (X : ULift.{w} (Fin S.arity) → C) :
    listTensor (fun i : Fiber α j ↦ X i.1) (fiberOrder α j) = listTensor X (fiberList α j) :=
  (listTensor_map (g := Subtype.val) (fun _ ↦ rfl) _).symm.trans
    (congrArg (listTensor X) (map_fiberOrder α j))

/-- The operations indexed by a fiber are the maps out of the tensor product along the ordered
fiber. -/
@[no_expose]
noncomputable def fiberEquiv (α : S ⟶ T) (j : ULift.{w} (Fin T.arity))
    (X : ULift.{w} (Fin S.arity) → C) (Y : C) :
    (listTensor X (fiberList α j) ⟶ Y) ≃ TensorOperation C (Fiber α j) (fun i ↦ X i.1) Y :=
  ((eqToIso (listTensor_fiberOrder α j X).symm).homCongr (Iso.refl Y)).trans
    (homEquiv (fiberOrder α j) (isOrder_fiberOrder α j) _ _)

private theorem fiberEquiv_apply {α : S ⟶ T} {j : ULift.{w} (Fin T.arity)}
    {X : ULift.{w} (Fin S.arity) → C} {Y : C} (f : listTensor X (fiberList α j) ⟶ Y) :
    fiberEquiv α j X Y f = homEquiv (fiberOrder α j) (isOrder_fiberOrder α j) _ _
      (eqToHom (listTensor_fiberOrder α j X) ≫ f) :=
  congrArg (homEquiv _ _ _ _) (congrArg (_ ≫ ·) (Category.comp_id f))

omit [SymmetricCategory C] in
private theorem join_eqToHom {I J : Type w} {X : I → C} {Y : J → C} {l : J → List I}
    (f : ∀ j, listTensor X (l j) ⟶ Y j) {m m' : List J} (h : m = m') :
    join X f m ≫ eqToHom (congrArg (listTensor Y) h) =
      eqToHom (congrArg (fun m ↦ listTensor X (m.flatMap l)) h) ≫ join X f m' := by
  subst h; simp

/-- Composition along fibers, in terms of the tensor products along ordered fibers. -/
theorem comp_fiberEquiv (α : S ⟶ T) (β : T ⟶ U) (k : ULift.{w} (Fin U.arity))
    {X : ULift.{w} (Fin S.arity) → C} {Y : ULift.{w} (Fin T.arity) → C} {Z : C}
    (f : ∀ j, listTensor X (fiberList α j) ⟶ Y j) (g : listTensor Y (fiberList β k) ⟶ Z) :
    comp (sigmaFiberComp α β k) (fun _ _ ↦ rfl) (fun j : Fiber β k ↦ fiberEquiv α j.1 X (Y j.1)
      (f j.1)) (fiberEquiv β k Y Z g) =
      fiberEquiv (α ≫ β) k X Z (permute X _ _ (perm_fiberList_comp α β k)
        (nodup_flatMap_fiberList α (nodup_fiberList β k)) ≫ join X f (fiberList β k) ≫ g) := by
  simp only [fiberEquiv_apply]
  refine (comp_homEquiv (sigmaFiberComp α β k) (fun _ _ ↦ rfl)
    (fun j : Fiber β k ↦ isOrder_fiberOrder α j.1) (isOrder_fiberOrder β k) _ _).trans ?_
  let L : List (Fiber (α ≫ β) k) := (fiberOrder β k).flatMap fun j ↦
    (fiberOrder α j.1).map fun a ↦ sigmaFiberComp α β k ⟨j, a⟩
  have hL : IsOrder L := IsOrder.flatMap (sigmaFiberComp α β k)
    (fun j : Fiber β k ↦ isOrder_fiberOrder α j.1) (isOrder_fiberOrder β k)
  have ho := isOrder_fiberOrder (α ≫ β) k
  rw [← homEquiv_permute ho hL]
  refine congrArg (homEquiv _ _ _ _) ?_
  have hq (j : Fiber β k) : ((fiberOrder α j.1).map fun a ↦ sigmaFiberComp α β k ⟨j, a⟩).map
      Subtype.val = fiberList α j.1 := by
    rw [List.map_map]
    exact map_fiberOrder α j.1
  have hm : L.map Subtype.val = ((fiberOrder β k).map Subtype.val).flatMap (fiberList α) := by
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun j _ ↦ hq j
  have hm' : L.map Subtype.val = (fiberList β k).flatMap (fiberList α) := by
    rw [hm, map_fiberOrder]
  have e1 := join_rename (W := X) (X := Y) (fiberList α) f (fun j : Fiber β k ↦ j.1)
    (fun i : Fiber (α ≫ β) k ↦ i.1) _ hq
    (fun j ↦ rename (X := fun i : Fiber (α ≫ β) k ↦ X i.1)
      (g := fun a ↦ sigmaFiberComp α β k ⟨j, a⟩) (fun _ ↦ rfl) (fiberOrder α j.1) ≫
      eqToHom (listTensor_fiberOrder α j.1 X) ≫ f j.1)
    (fun j ↦ by simp only [rename, eqToHom_trans_assoc]; exact eqToHom_trans_assoc _ _ _)
    (fiberOrder β k) (congrArg _ hm)
  have e2 := permute_rename X (fun i : Fiber (α ≫ β) k ↦ i.1) (ho.perm hL) hL.1
    ((ho.perm hL).map _) (hL.1.map Subtype.val_injective)
  rw [← cancel_epi (rename (X := X) (fun _ ↦ rfl) (fiberOrder (α ≫ β) k)), ← reassoc_of% e2]
  refine (congrArg (permute X _ _ _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) e1))).trans ?_
  have e3 := join_eqToHom f (map_fiberOrder β k)
  simp only [rename, Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% e3, eqToHom_trans_assoc, ← permute_eq_eqToHom X hm' (.of_eq hm')
    (nodup_flatMap_fiberList α (nodup_fiberList β k)), permute_trans_assoc,
    ← permute_eq_eqToHom X (map_fiberOrder (α ≫ β) k) (.of_eq (map_fiberOrder _ k))
      (nodup_fiberList _ k), permute_trans_assoc]

end TensorOperation

namespace Operators

variable {A B D : (ofSymmetricMonoidal.{w} C).Operators}

/-- A morphism of the category of operators of a symmetric monoidal category is a map `α` of finite
pointed sets with a map out of the tensor product along each ordered fiber of `α`. -/
noncomputable def tensorEquiv (A B : (ofSymmetricMonoidal.{w} C).Operators) :
    (A ⟶ B) ≃ Σ α : A.1 ⟶ B.1, ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j :=
  Equiv.sigmaCongrRight fun α ↦ Equiv.piCongrRight fun j ↦
    (TensorOperation.fiberEquiv α j A.2 (B.2 j)).symm

/-- The morphism over `α` that is given by maps out of the tensor products along the ordered
fibers. -/
noncomputable def ofTensor (α : A.1 ⟶ B.1) (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j) :
    A ⟶ B :=
  (tensorEquiv A B).symm ⟨α, f⟩

/-- The morphism `ofTensor α f` lies over `α`. -/
@[simp]
theorem projection_map_ofTensor (α : A.1 ⟶ B.1)
    (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j) :
    (ofSymmetricMonoidal.{w} C).projection.map (ofTensor α f) = α :=
  rfl

/-- Every morphism over `α` is given by maps out of the tensor products. -/
theorem exists_ofTensor_eq (g : A ⟶ B) {α : A.1 ⟶ B.1}
    (h : (ofSymmetricMonoidal.{w} C).projection.map g = α) : ∃ f, ofTensor α f = g := by
  subst h
  exact ⟨(tensorEquiv A B g).2, (tensorEquiv A B).symm_apply_apply g⟩

/-- The maps out of the tensor products are determined by the morphism. -/
theorem ofTensor_injective (α : A.1 ⟶ B.1) :
    Function.Injective (ofTensor (A := A) (B := B) α) := fun _ _ h ↦
  eq_of_heq (Sigma.mk.inj ((tensorEquiv A B).symm.injective h)).2

/-- Two morphisms over equal maps of finite pointed sets are equal if their components agree up to
the canonical map between the ordered fibers. -/
theorem ofTensor_congr {α α' : A.1 ⟶ B.1} (h : α = α')
    {f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j}
    {f' : ∀ j, listTensor A.2 (fiberList α' j) ⟶ B.2 j}
    (hf : ∀ j, f j = permute A.2 _ _ (.of_eq (congrArg (fiberList · j) h)) (nodup_fiberList α' j) ≫
      f' j) : ofTensor α f = ofTensor α' f' := by
  subst h
  exact congrArg (ofTensor α) (funext fun j ↦ (hf j).trans (by rw [permute_self, Category.id_comp]))

/-- Composition is given by the tensor products of the maps along the ordered fibers. -/
@[reassoc]
theorem ofTensor_comp (α : A.1 ⟶ B.1) (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j)
    (β : B.1 ⟶ D.1) (g : ∀ k, listTensor B.2 (fiberList β k) ⟶ D.2 k) :
    ofTensor α f ≫ ofTensor β g = ofTensor (α ≫ β) fun k ↦
      permute A.2 _ _ (perm_fiberList_comp α β k)
        (nodup_flatMap_fiberList α (nodup_fiberList β k)) ≫ join A.2 f (fiberList β k) ≫ g k :=
  Sigma.ext rfl (heq_of_eq (funext fun k ↦ TensorOperation.comp_fiberEquiv α β k f (g k)))

/-! ### Families of maps -/

section Family

variable {S : FinitePointed.{w}} {X Y Z : ULift.{w} (Fin S.arity) → C}

/-- A family of maps `X j ⟶ Y j`, as a morphism over the identity. -/
noncomputable def ofFamily (φ : ∀ j, X j ⟶ Y j) :
    of (ofSymmetricMonoidal.{w} C) S X ⟶ of _ S Y :=
  ofTensor (A := of _ S X) (B := of _ S Y) (𝟙 S) fun j ↦
    permute X _ [j] (.of_eq (fiberList_id j)) (List.nodup_singleton j) ≫ (ρ_ (X j)).hom ≫ φ j

/-- Composition with a family of maps on the right. -/
@[reassoc]
theorem ofTensor_comp_ofFamily (α : A.1 ⟶ S) (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ X j)
    (φ : ∀ j, X j ⟶ Y j) :
    ofTensor (B := of _ S X) α f ≫ ofFamily φ =
      ofTensor (B := of _ S Y) α fun j ↦ f j ≫ φ j := by
  refine (ofTensor_comp (B := of _ S X) (D := of _ S Y) α f (𝟙 S) _).trans
    (ofTensor_congr (B := of _ S Y) (Category.comp_id α) fun j ↦ ?_)
  have h : [j].flatMap (fiberList α) = fiberList α j := List.flatMap_singleton _ _
  have hn : ([j].flatMap (fiberList α)).Nodup := h ▸ nodup_fiberList α j
  have e := permute_join_right A.2 f (.of_eq (fiberList_id j)) (List.nodup_singleton j)
    (.of_eq (by rw [fiberList_id])) hn
  rw [← reassoc_of% e, permute_trans_assoc, join_singleton A.2 f j (congrArg _ h),
    ← permute_eq_eqToHom A.2 h (.of_eq h) (nodup_fiberList α j)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact permute_trans_assoc _ _ _ _ _ _

/-- Composition with a family of maps on the left. -/
@[reassoc]
theorem ofFamily_comp_ofTensor (φ : ∀ j, X j ⟶ Y j) (α : S ⟶ B.1)
    (f : ∀ j, listTensor Y (fiberList α j) ⟶ B.2 j) :
    ofFamily φ ≫ ofTensor (A := of _ S Y) α f =
      ofTensor (A := of _ S X) α fun j ↦ listTensorMap φ (fiberList α j) ≫ f j := by
  refine (ofTensor_comp (A := of _ S X) (B := of _ S Y) (𝟙 S) _ α f).trans
    (ofTensor_congr (A := of _ S X) (Category.id_comp α) fun k ↦ ?_)
  have h : (fiberList α k).flatMap (fun j ↦ [j]) = fiberList α k := List.flatMap_singleton' _
  have hn : ((fiberList α k).flatMap fun j ↦ [j]).Nodup := h.symm ▸ nodup_fiberList α k
  have e := permute_join_left X (l' := fun j ↦ [j])
    (fun j ↦ permute X _ [j] (.of_eq (fiberList_id j)) (List.nodup_singleton j) ≫
      (ρ_ (X j)).hom ≫ φ j) (fun j ↦ (ρ_ (X j)).hom ≫ φ j) (fun j ↦ .of_eq (fiberList_id j))
    (fun j ↦ List.nodup_singleton j) (fun _ ↦ rfl) (fiberList α k)
    (.of_eq (congrArg (List.flatMap · _) (funext fiberList_id))) hn
  rw [← reassoc_of% e, permute_trans_assoc, join_comp_listTensorMap,
    join_singletons X _ (.of_eq h) (nodup_fiberList α k), Category.assoc, permute_trans_assoc]

/-- The family of identities is the identity. -/
@[simp]
theorem ofFamily_id : ofFamily (fun j ↦ 𝟙 (X j)) = 𝟙 (of (ofSymmetricMonoidal.{w} C) S X) := by
  obtain ⟨f, hf⟩ := exists_ofTensor_eq (𝟙 (of (ofSymmetricMonoidal.{w} C) S X)) (α := 𝟙 S) rfl
  refine (Category.comp_id _).symm.trans ((congrArg (ofFamily _ ≫ ·) hf.symm).trans
    ((ofFamily_comp_ofTensor (B := of _ S X) _ (𝟙 S) f).trans (Eq.trans ?_ hf)))
  simp

/-- Composition of families of maps. -/
@[reassoc]
theorem ofFamily_comp (φ : ∀ j, X j ⟶ Y j) (ψ : ∀ j, Y j ⟶ Z j) :
    ofFamily (C := C) φ ≫ ofFamily ψ = ofFamily fun j ↦ φ j ≫ ψ j := by
  refine (ofTensor_comp_ofFamily (A := of _ S X) (𝟙 S) _ ψ).trans ?_
  simp only [ofFamily, Category.assoc]

/-- A family of maps is determined by the corresponding morphism. -/
theorem ofFamily_injective :
    Function.Injective (ofFamily (C := C) : (∀ j, X j ⟶ Y j) → _) := fun φ ψ h ↦ by
  funext j
  have := congrFun (ofTensor_injective (A := of _ S X) (B := of _ S Y) (𝟙 S) h) j
  exact (cancel_epi _).1 ((cancel_epi _).1 this)

/-- Every morphism over an identity is a family of maps. -/
theorem exists_ofFamily_eq (g : of (ofSymmetricMonoidal.{w} C) S X ⟶ of _ S Y)
    (h : (ofSymmetricMonoidal.{w} C).projection.map g = 𝟙 S) : ∃ φ, ofFamily φ = g := by
  obtain ⟨f, rfl⟩ := exists_ofTensor_eq g h
  refine ⟨fun j ↦ (ρ_ (X j)).inv ≫ permute X [j] _ (.of_eq (fiberList_id j).symm)
    (nodup_fiberList _ j) ≫ f j, congrArg
    (ofTensor (A := of _ S X) (B := of _ S Y) (𝟙 S)) (funext fun j ↦ ?_)⟩
  rw [Iso.hom_inv_id_assoc, permute_trans_assoc, permute_self, Category.id_comp]

/-- A family of maps gives an isomorphism if and only if all maps are isomorphisms. -/
theorem isIso_ofFamily_iff (φ : ∀ j, X j ⟶ Y j) :
    IsIso (ofFamily (C := C) φ) ↔ ∀ j, IsIso (φ j) := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    have hg := congrArg (ofSymmetricMonoidal.{w} C).projection.map h₁
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at hg
    obtain ⟨ψ, rfl⟩ := exists_ofFamily_eq g ((Category.id_comp _).symm.trans hg)
    rw [ofFamily_comp, ← ofFamily_id] at h₁ h₂
    exact fun j ↦ ⟨ψ j, congrFun (ofFamily_injective h₁) j, congrFun (ofFamily_injective h₂) j⟩
  · intro h
    exact ⟨ofFamily fun j ↦ inv (φ j), by simp [ofFamily_comp], by simp [ofFamily_comp]⟩

end Family

end Operators

end ColoredOperad

end HigherAlgebra
