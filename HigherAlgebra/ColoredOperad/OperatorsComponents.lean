module

public import HigherAlgebra.ColoredOperad.OperatorsOfSymmetricMonoidal
public import HigherAlgebra.Monoidal.ListTensorObjects

/-!
# Components along arbitrary orders of the fibers

Let `f : A ⟶ B` be a morphism in the category of operators of a symmetric monoidal category, over a
map `α` of finite pointed sets. For every list `l` that contains the elements of the fiber of `α`
over `j` once, `f` has a component `component f j h` from the tensor product along `l` to `B j`. The
file describes the components of identities and composites, and it shows that a morphism is the same
as a compatible family of components for all orders (`componentEquiv`) or a family of components for
one order of each fiber (`existsUnique_component_eq`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

open ListTensor FinitePointed

/-- The list `l` contains every element of the fiber of `α` over `j` exactly once, and no other
elements. -/
def FinitePointed.IsFiberOrder {S T : FinitePointed.{w}} (α : S ⟶ T) (j : ULift.{w} (Fin T.arity))
    (l : List (ULift.{w} (Fin S.arity))) : Prop :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ α.toFun (some i) = some j

/-- The ordered fiber is an order of the fiber. -/
theorem FinitePointed.isFiberOrder_fiberList {S T : FinitePointed.{w}} (α : S ⟶ T)
    (j : ULift.{w} (Fin T.arity)) : IsFiberOrder α j (fiberList α j) :=
  ⟨nodup_fiberList α j, fun _ ↦ mem_fiberList⟩

/-- Every order of a fiber is a permutation of the ordered fiber. -/
theorem FinitePointed.IsFiberOrder.perm {S T : FinitePointed.{w}} {α : S ⟶ T}
    {j : ULift.{w} (Fin T.arity)} {l : List (ULift.{w} (Fin S.arity))} (h : IsFiberOrder α j l) :
    l.Perm (fiberList α j) :=
  perm_fiberList h.1 h.2

namespace ColoredOperad.Operators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A B D : (ofSymmetricMonoidal.{w} C).Operators}

/-- The component of a morphism for `j`, as a map out of the tensor product along an order `l` of
the fiber over `j`. -/
noncomputable def component (f : A ⟶ B) (j : ULift.{w} (Fin B.1.arity))
    {l : List (ULift.{w} (Fin A.1.arity))}
    (h : IsFiberOrder ((ofSymmetricMonoidal.{w} C).projection.map f) j l) :
    tensorObjects (l.map A.2) ⟶ B.2 j :=
  eqToHom (tensorObjects_map A.2 l) ≫ permute A.2 l _ h.perm (nodup_fiberList _ j) ≫
    (tensorEquiv A B f).2 j

/-- The components of the morphism `ofTensor α f`. -/
theorem component_ofTensor (α : A.1 ⟶ B.1) (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j)
    (j : ULift.{w} (Fin B.1.arity)) {l : List (ULift.{w} (Fin A.1.arity))}
    (h : IsFiberOrder α j l) : component (ofTensor α f) j h = eqToHom (tensorObjects_map A.2 l) ≫
      permute A.2 l _ h.perm (nodup_fiberList α j) ≫ f j := by
  have e : (tensorEquiv A B (ofTensor α f)) = ⟨α, f⟩ := (tensorEquiv A B).apply_symm_apply _
  exact congrArg (fun g ↦ eqToHom (tensorObjects_map A.2 l) ≫ permute A.2 l _ h.perm
    (nodup_fiberList α j) ≫ g) (congrFun (eq_of_heq (Sigma.mk.inj e).2) j)

/-- An exchange of two neighbours in the order changes the component by the symmetry. -/
theorem swapObjects_component (f : A ⟶ B) (j : ULift.{w} (Fin B.1.arity))
    (p : List (ULift.{w} (Fin A.1.arity))) (x y : ULift.{w} (Fin A.1.arity))
    (r : List (ULift.{w} (Fin A.1.arity))) (h : IsFiberOrder _ j (p ++ x :: y :: r))
    (h' : IsFiberOrder _ j (p ++ y :: x :: r)) :
    component f j h = swapObjects A.2 p x y r ≫ component f j h' := by
  simp only [component, swapObjects_eq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  have e := (permute_swap A.2 h.perm h'.perm (nodup_fiberList _ j) (.after x y r p)).trans
    (congrArg (· ≫ _) (swap_after A.2 x y r p))
  exact congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- Equal morphisms have equal components. -/
private theorem component_congr {f g : A ⟶ B} (e : f = g) (j : ULift.{w} (Fin B.1.arity))
    {l : List (ULift.{w} (Fin A.1.arity))} (h : IsFiberOrder _ j l) (h' : IsFiberOrder _ j l) :
    component f j h = component g j h' := by
  subst e; rfl

/-- The components of a family of maps are the maps of the family, after a right unitor. -/
theorem component_ofFamily {S : FinitePointed.{w}} {X Y : ULift.{w} (Fin S.arity) → C}
    (φ : ∀ j, X j ⟶ Y j) (j : ULift.{w} (Fin S.arity)) (h : IsFiberOrder (𝟙 S) j [j]) :
    component (ofFamily (C := C) φ) j h = (ρ_ (X j)).hom ≫ φ j := by
  refine (component_ofTensor (A := of _ S X) (B := of _ S Y) (𝟙 S) _ j h).trans ?_
  rw [permute_trans_assoc, permute_self, Category.id_comp]
  exact Category.id_comp _

/-- The components of an identity are right unitors. -/
theorem component_id (A : (ofSymmetricMonoidal.{w} C).Operators) (j : ULift.{w} (Fin A.1.arity))
    (h : IsFiberOrder ((ofSymmetricMonoidal.{w} C).projection.map (𝟙 A)) j [j]) :
    component (𝟙 A) j h = (ρ_ (A.2 j)).hom :=
  (component_congr (ofFamily_id (S := A.1) (X := A.2)).symm j h h).trans
    ((component_ofFamily (fun j ↦ 𝟙 (A.2 j)) j h).trans (Category.comp_id _))

/-- Joining the blocks along arbitrary orders of the fibers agrees with joining them along the
ordered fibers. -/
private theorem permute_join {S T U : FinitePointed.{w}} {X : ULift.{w} (Fin S.arity) → C}
    {Y : ULift.{w} (Fin T.arity) → C} (α : S ⟶ T) (β : T ⟶ U)
    (a : ∀ j, listTensor X (fiberList α j) ⟶ Y j) (k : ULift.{w} (Fin U.arity))
    {m : List (ULift.{w} (Fin T.arity))} (hm : IsFiberOrder β k m)
    {l : ULift.{w} (Fin T.arity) → List (ULift.{w} (Fin S.arity))}
    (hl : ∀ j, IsFiberOrder α j (l j)) (h : IsFiberOrder (α ≫ β) k (m.flatMap l)) :
    permute X _ _ h.perm (nodup_fiberList _ k) ≫ permute X _ _ (perm_fiberList_comp α β k)
        (nodup_flatMap_fiberList α (nodup_fiberList β k)) ≫ join X a (fiberList β k) =
      join X (fun j ↦ permute X (l j) _ (hl j).perm (nodup_fiberList α j) ≫ a j) m ≫
        permute Y m _ hm.perm (nodup_fiberList β k) := by
  have hn : (m.flatMap (fiberList α)).Nodup := nodup_flatMap_fiberList α hm.1
  have hp : (m.flatMap l).Perm (m.flatMap (fiberList α)) :=
    List.Perm.flatMap_left m fun j _ ↦ (hl j).perm
  rw [← permute_join_left X (fun j ↦ permute X (l j) _ (hl j).perm (nodup_fiberList α j) ≫ a j) a
    (fun j ↦ (hl j).perm) (nodup_fiberList α) (fun _ ↦ rfl) m hp hn, Category.assoc,
    ← permute_join_right X a hm.perm (nodup_fiberList β k) (hm.perm.flatMap_right _)
      (nodup_flatMap_fiberList α (nodup_fiberList β k)), permute_trans_assoc, permute_trans_assoc]

/-- The components of a composite are obtained by joining the components of the first morphism. -/
theorem component_comp (f : A ⟶ B) (g : B ⟶ D) (k : ULift.{w} (Fin D.1.arity))
    {m : List (ULift.{w} (Fin B.1.arity))}
    (hm : IsFiberOrder ((ofSymmetricMonoidal.{w} C).projection.map g) k m)
    {l : ULift.{w} (Fin B.1.arity) → List (ULift.{w} (Fin A.1.arity))}
    (hl : ∀ j, IsFiberOrder ((ofSymmetricMonoidal.{w} C).projection.map f) j (l j))
    (h : IsFiberOrder ((ofSymmetricMonoidal.{w} C).projection.map (f ≫ g)) k (m.flatMap l))
    (e : (m.flatMap l).map A.2 = m.flatMap fun j ↦ (l j).map A.2) :
    component (f ≫ g) k h = eqToHom (congrArg tensorObjects e) ≫
      joinObjects _ B.2 (fun j ↦ component f j (hl j)) m ≫ component g k hm := by
  obtain ⟨α, a, rfl⟩ : ∃ α a, ofTensor α a = f := ⟨_, exists_ofTensor_eq f rfl⟩
  obtain ⟨β, b, rfl⟩ : ∃ β b, ofTensor β b = g := ⟨_, exists_ofTensor_eq g rfl⟩
  have hl' (j) : IsFiberOrder α j (l j) := hl j
  have h₃ := joinObjects_eq A.2 B.2 l (fun j ↦ permute A.2 (l j) _ (hl' j).perm
    (nodup_fiberList α j) ≫ a j) m (e ▸ tensorObjects_map A.2 _)
  refine (component_congr (ofTensor_comp α a β b) k h h).trans
    ((component_ofTensor (α ≫ β) _ k h).trans ?_)
  rw [component_ofTensor β b k hm, show (fun j ↦ component (ofTensor α a) j (hl j)) = _ from
    funext fun j ↦ component_ofTensor α a j (hl j)]
  refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (congrArg tensorObjects e) ≫ f ≫
    eqToHom (tensorObjects_map B.2 m) ≫ permute B.2 m _ hm.perm (nodup_fiberList β k) ≫ b k)
      h₃.symm)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) ((reassoc_of% permute_join α β a k hm hl' h) (b k))

/-! ### Morphisms as families of components -/

/-- A morphism over `α` is the same as one component for each element of the target. -/
theorem existsUnique_component_eq (α : A.1 ⟶ B.1)
    (l : ULift.{w} (Fin B.1.arity) → List (ULift.{w} (Fin A.1.arity)))
    (hl : ∀ j, IsFiberOrder α j (l j)) (φ : ∀ j, tensorObjects ((l j).map A.2) ⟶ B.2 j) :
    ∃! f : A ⟶ B, (ofSymmetricMonoidal.{w} C).projection.map f = α ∧
      ∀ j (h : IsFiberOrder _ j (l j)), component f j h = φ j := by
  have key (a : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j) (j) :
      component (ofTensor α a) j (hl j) = φ j ↔
        a j = inv (permute A.2 (l j) _ (hl j).perm (nodup_fiberList α j)) ≫
          eqToHom (tensorObjects_map A.2 (l j)).symm ≫ φ j := by
    rw [component_ofTensor α a j (hl j), IsIso.eq_inv_comp, eqToHom_comp_iff]
  refine ⟨ofTensor α fun j ↦ _, ⟨rfl, fun j _ ↦ (key _ j).2 rfl⟩, ?_⟩
  rintro f ⟨h, h'⟩
  obtain ⟨a, rfl⟩ := exists_ofTensor_eq f h
  exact congrArg (ofTensor α) (funext fun j ↦ (key a j).1 (h' j (hl j)))

variable (A B) in
/-- A morphism `A ⟶ B` is the same as a map `α` of finite pointed sets with components along all
orders of the fibers that are compatible with the exchange of two neighbours. -/
@[simps apply_coe_fst]
noncomputable def componentEquiv : (A ⟶ B) ≃
    {f : Σ α : A.1 ⟶ B.1, ∀ j l, IsFiberOrder α j l → (tensorObjects (l.map A.2) ⟶ B.2 j) //
      ∀ j p x y r h h', f.2 j (p ++ x :: y :: r) h =
        swapObjects A.2 p x y r ≫ f.2 j (p ++ y :: x :: r) h'} where
  toFun f := ⟨⟨(ofSymmetricMonoidal.{w} C).projection.map f, fun j _ h ↦ component f j h⟩,
    fun j p x y r h h' ↦ swapObjects_component f j p x y r h h'⟩
  invFun f := ofTensor f.1.1 fun j ↦ eqToHom (tensorObjects_map A.2 _).symm ≫
    f.1.2 j _ (isFiberOrder_fiberList f.1.1 j)
  left_inv f := by
    obtain ⟨α, a, rfl⟩ : ∃ α a, ofTensor α a = f := ⟨_, exists_ofTensor_eq f rfl⟩
    refine congrArg (ofTensor α) (funext fun j ↦ ?_)
    refine (congrArg (eqToHom (tensorObjects_map A.2 _).symm ≫ ·)
      (component_ofTensor α a j (isFiberOrder_fiberList α j))).trans ?_
    rw [permute_self, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  right_inv := by
    rintro ⟨⟨α, f⟩, hf⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun l ↦ funext fun h ↦ ?_)))
    have ho {l} (hl : l.Perm (fiberList α j)) : IsFiberOrder α j l :=
      ⟨hl.nodup_iff.2 (nodup_fiberList α j), fun i ↦ hl.mem_iff.trans mem_fiberList⟩
    have := permute_induction A.2 (𝟭 C) (nodup_fiberList α j)
      (fun l hl ↦ eqToHom (tensorObjects_map A.2 l).symm ≫ f j l (ho hl)) (fun l l' hl hl' s ↦ ?_)
      l h.perm
    · refine (component_ofTensor α _ j h).trans ((congrArg (eqToHom _ ≫ ·) this.symm).trans ?_)
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · obtain ⟨p, x, y, r, rfl, rfl, hs⟩ := s.exists_eq_after
      obtain rfl := eq_of_heq hs
      refine (congrArg (eqToHom _ ≫ ·) (hf j p x y r (ho hl) (ho hl'))).trans ?_
      rw [swapObjects_eq, ← swap_after]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl

end ColoredOperad.Operators

end HigherAlgebra
