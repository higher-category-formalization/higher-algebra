module

public import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
import HigherAlgebra.SimplexCategory.Block

/-!
# Joins with a fixed ordinal

The join `[m] ⋆ [n]` of two ordinals is `[m + n + 1]`. We consider the functor `- ⋆ [n]` on the
simplex category as a functor of `n`. For the empty ordinal in place of `[n]` it is the identity, so
`n` can be an object of the augmented simplex category.
-/

public section

open CategoryTheory Opposite AugmentedSimplexCategory
open HigherToposTheory (EndpointSimplexCategory)
open scoped Simplicial

namespace HigherAlgebra.SimplexCategory

/-- The values of the join of two maps. -/
theorem tensorHomOf_apply_val {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n')
    (i : Fin (m.len + n.len + 1 + 1)) :
    ((tensorHomOf f g).toOrderHom i).val =
      if h : i.val < m.len + 1 then (f.toOrderHom ⟨i.val, h⟩).val
      else m'.len + 1 + (g.toOrderHom ⟨i.val - (m.len + 1), by lia⟩).val := by
  dsimp only [tensorHomOf]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.eqToHom_toOrderHom]
  change (Fin.addCases (motive := fun _ ↦ Fin _) (fun i ↦ (f.toOrderHom i).castAdd _)
    (fun i ↦ (g.toOrderHom i).natAdd _) (Fin.cast (Nat.succ_add _ _).symm i)).val = _
  split_ifs with h
  · have : (Fin.cast (Nat.succ_add _ _).symm i : Fin (m.len + 1 + (n.len + 1))) =
        Fin.castAdd (n.len + 1) ⟨i.val, h⟩ := rfl
    rw [this, Fin.addCases_left]
    rfl
  · have : (Fin.cast (Nat.succ_add _ _).symm i : Fin (m.len + 1 + (n.len + 1))) =
        Fin.natAdd (m.len + 1) (⟨i.val - (m.len + 1), by lia⟩ : Fin (n.len + 1)) :=
      Fin.ext (show i.val = m.len + 1 + (i.val - (m.len + 1)) by lia)
    rw [this, Fin.addCases_right]
    rfl

/-- The values of the inclusion of the first ordinal into a join. -/
theorem inl'_apply_val (m n : SimplexCategory) (i : Fin (m.len + 1)) :
    ((inl' m n).toOrderHom i).val = i.val := by
  rw [inl'_eval]
  rfl

/-- The join is compatible with the composition of maps. -/
theorem tensorHomOf_comp {m m' m'' n n' n'' : SimplexCategory} (f : m ⟶ m')
    (f' : m' ⟶ m'') (g : n ⟶ n') (g' : n' ⟶ n'') :
    tensorHomOf (f ≫ f') (g ≫ g') = tensorHomOf f g ≫ tensorHomOf f' g' :=
  (tensorHom_comp_tensorHom (x₁ := .of m) (y₁ := .of m') (z₁ := .of m'') (x₂ := .of n)
    (y₂ := .of n') (z₂ := .of n'') f g f' g').symm

/-- The join of two identity maps is an identity map. -/
theorem tensorHomOf_id (m n : SimplexCategory) : tensorHomOf (𝟙 m) (𝟙 n) = 𝟙 _ :=
  tensor_id (.of m) (.of n)

/-- The values of the inclusion of the second ordinal into a join. -/
theorem inr'_apply_val (m n : SimplexCategory) (i : Fin (n.len + 1)) :
    ((inr' m n).toOrderHom i).val = m.len + 1 + i.val := by
  rw [inr'_eval]
  rfl

/-- The inclusion of the second ordinal into a join is natural. -/
theorem inr'_comp {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    inr' m n ≫ tensorHomOf f g = g ≫ inr' m' n' :=
  inr_comp_tensorHom (x₁ := .of m) (y₁ := .of m') (x₂ := .of n) (y₂ := .of n') f g

/-- The inclusion of the first ordinal into a join is natural. -/
theorem inl'_comp {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    inl' m n ≫ tensorHomOf f g = f ≫ inl' m' n' :=
  inl_comp_tensorHom (x₁ := .of m) (y₁ := .of m') (x₂ := .of n) (y₂ := .of n') f g

/-- The functor that sends `n` to the functor `m ↦ [m] ⋆ [n]`. -/
@[expose] def joinRight : SimplexCategory ⥤ SimplexCategory ⥤ SimplexCategory where
  obj n :=
    { obj m := tensorObjOf m n
      map f := tensorHomOf f (𝟙 n)
      map_id m := tensorHomOf_id m n
      map_comp f g := by rw [← tensorHomOf_comp, Category.comp_id] }
  map g :=
    { app m := tensorHomOf (𝟙 m) g
      naturality _ _ f := by
        dsimp only
        rw [← tensorHomOf_comp, ← tensorHomOf_comp, Category.comp_id, Category.id_comp,
          Category.comp_id, Category.id_comp] }
  map_id n := NatTrans.ext (funext fun m ↦ tensorHomOf_id m n)
  map_comp f g := NatTrans.ext (funext fun m ↦ tensorHomOf_comp (𝟙 m) (𝟙 m) f g)

/-- The functor that sends an object `n` of the augmented simplex category to the functor
`m ↦ [m] ⋆ n`. For the empty ordinal this is the identity functor. -/
@[expose] def augmentedJoinRight : AugmentedSimplexCategory ⥤ SimplexCategory ⥤ SimplexCategory :=
  WithInitial.lift joinRight (Z := 𝟭 _)
    (fun n ↦ { app m := inl' m n, naturality _ _ f := (inl'_comp f (𝟙 n)).symm })
    fun _ _ g ↦ NatTrans.ext (funext fun m ↦ inl'_comp (𝟙 m) g)

private theorem ordinaryInclusion_map_apply_val {n n' : SimplexCategory} (g : n ⟶ n')
    (i : Fin (n.len + 1 + 1)) :
    ((EndpointSimplexCategory.toSimplexCategory.map
      (EndpointSimplexCategory.ordinaryInclusion.map g)).toOrderHom i).val =
      if h : i.val < n.len + 1 then (g.toOrderHom ⟨i.val, h⟩).val else n'.len + 1 := by
  change ((EndpointSimplexCategory.extendLast _).val i).val = _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [(EndpointSimplexCategory.extendLast _).property]
    simp
  · rw [EndpointSimplexCategory.extendLast_castSucc,
      dite_eq_left (show j.castSucc.val < _ from j.2)]
    rfl

/-- The join of the map `[n] ⟶ [n']` with `[0]` on the right of `[m]`. -/
private theorem tensorHomOf_tensorHomOf {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    tensorHomOf (tensorHomOf f g) (𝟙 ⦋0⦌) =
      tensorHomOf f (EndpointSimplexCategory.toSimplexCategory.map
        (EndpointSimplexCategory.ordinaryInclusion.map g)) := by
  refine hom_ext_val fun i ↦ ?_
  have hi : i.val < m.len + n.len + 1 + 0 + 1 + 1 := i.isLt
  refine (tensorHomOf_apply_val _ _ i).trans (Eq.symm ((tensorHomOf_apply_val (m := m) (m' := m')
    (n := ⦋n.len + 1⦌) (n' := ⦋n'.len + 1⦌) _ _ i).trans ?_))
  have h₁ (j) : ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋0⦌)) j).val = 0 :=
    Nat.lt_one_iff.1 ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋0⦌)) j).isLt
  rw [h₁]
  by_cases h : i.val < m.len + 1
  · rw [dite_eq_left h, dite_eq_left (show i.val < m.len + n.len + 1 + 1 by lia)]
    exact ((tensorHomOf_apply_val _ _ _).trans (dite_eq_left h)).symm
  · rw [dite_eq_right h]
    refine (congrArg _ (ordinaryInclusion_map_apply_val g _)).trans ?_
    by_cases h' : i.val < m.len + n.len + 1 + 1
    · rw [dite_eq_left (show i.val - (m.len + 1) < n.len + 1 by lia), dite_eq_left h']
      exact ((tensorHomOf_apply_val _ _ _).trans (dite_eq_right h)).symm
    · rw [dite_eq_right (show ¬ i.val - (m.len + 1) < n.len + 1 by lia), dite_eq_right h']
      change m'.len + 1 + (n'.len + 1) = m'.len + n'.len + 1 + 1 + 0
      lia

private theorem tensorHomOf_inl' (m n : SimplexCategory) :
    tensorHomOf (inl' m n) (𝟙 ⦋0⦌) =
      tensorHomOf (𝟙 m) (EndpointSimplexCategory.toSimplexCategory.map
        (EndpointSimplexCategory.emptyHom (EndpointSimplexCategory.ordinaryInclusion.obj n))) := by
  refine hom_ext_val fun i ↦ ?_
  have hi : i.val < m.len + 0 + 1 + 1 := i.isLt
  refine (tensorHomOf_apply_val _ _ i).trans (Eq.symm ((tensorHomOf_apply_val (m := m) (m' := m)
    (n := ⦋0⦌) (n' := ⦋n.len + 1⦌) _ _ i).trans ?_))
  by_cases h : i.val < m.len + 1
  · rw [dite_eq_left h, dite_eq_left h]
    exact (inl'_apply_val _ _ _).symm
  · rw [dite_eq_right h, dite_eq_right h]
    have h₁ (j) : ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋0⦌)) j).val = 0 :=
      Nat.lt_one_iff.1 ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋0⦌)) j).isLt
    rw [h₁]
    change m.len + 1 + (n.len + 1) = m.len + n.len + 1 + 1 + 0
    lia

/-- Let `n` be an object of the augmented simplex category. The join `([m] ⋆ n) ⋆ [0]` is the join
of `[m]` and the ordinal `n` with a new last element. -/
noncomputable def augmentedJoinRightCompIso :
    augmentedJoinRight ⋙ (Functor.whiskeringRight _ _ _).obj (joinRight.obj ⦋0⦌) ≅
      EndpointSimplexCategory.inclusion ⋙ EndpointSimplexCategory.toSimplexCategory ⋙ joinRight :=
  NatIso.ofComponents (fun n ↦ match n with
    | .of n => NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
        ((tensorHomOf_tensorHomOf f (𝟙 n)).trans ((congrArg (tensorHomOf f)
          ((congrArg _ (EndpointSimplexCategory.ordinaryInclusion.map_id n)).trans
            (EndpointSimplexCategory.toSimplexCategory.map_id _))).trans
              (Category.id_comp _).symm))
    | .star => NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm) (by
    rintro (n | _) (n' | _) f
    · refine NatTrans.ext (funext fun m ↦ ?_)
      exact (Category.comp_id _).trans ((tensorHomOf_tensorHomOf (𝟙 m) f).trans
        (Category.id_comp _).symm)
    · exact f.elim
    · refine NatTrans.ext (funext fun m ↦ ?_)
      exact (Category.comp_id _).trans ((tensorHomOf_inl' m n').trans (Category.id_comp _).symm)
    · refine NatTrans.ext (funext fun m ↦ ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

end HigherAlgebra.SimplexCategory
