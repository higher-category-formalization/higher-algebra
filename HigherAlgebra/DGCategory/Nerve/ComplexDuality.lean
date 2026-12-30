module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.DGCategory.Nerve.Opposite
public import HigherAlgebra.Homology.BoundedChainComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Dual chain complexes

Let `F` be an additive functor from the opposite of `A` to `B`. The dual of a chain complex `K` in
`A` has `F.obj (K.X (-n))` in degree `n`. We prove that the dual is a contravariant functor of
differential graded categories. The dual of a family of maps of degree `m` has in degree `k` the
image of its component in degree `-(k + m)`, and there is no sign.

If `F` is fully faithful and bijective on objects, then the dual is bijective on complexes and on
families of maps. So it gives an isomorphism from the opposite of the nerve of the complexes in `A`
to the nerve of the complexes in `B`. The dual exchanges the complexes that are bounded above and
the complexes that are bounded below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HigherAlgebra

open MappingComplex DGCategory

variable {A B : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B] [Preadditive B]
  (F : Aᵒᵖ ⥤ B) [F.Additive]

/-- The dual of a chain complex, with `F.obj (op (K.X (-n)))` in degree `n`. -/
def dualComplex (K : ChainComplex A ℤ) : ChainComplex B ℤ where
  X n := F.obj (op (K.X (-n)))
  d i j := F.map (K.d (-j) (-i)).op
  shape i j h := by
    rw [K.shape _ _ (fun h' => h (by simp only [ComplexShape.down_Rel] at h' ⊢; lia)), op_zero,
      F.map_zero]
  d_comp_d' i j k _ _ := by
    rw [← F.map_comp, ← op_comp, K.d_comp_d, op_zero, F.map_zero]

/-- The dual of a family of maps of degree `m`. -/
def dualFamily {M N : ChainComplex A ℤ} {m : ℤ} (f : Family M N m) :
    Family (dualComplex F N) (dualComplex F M) m :=
  fun k => F.map (f (-(k + m)) ≫ (N.XIsoOfEq (by lia : -(k + m) + m = -k)).hom).op

private theorem XIsoOfEq_dualComplex (K : ChainComplex A ℤ) {i j : ℤ} (h : i = j) :
    ((dualComplex F K).XIsoOfEq h).hom = F.map (K.XIsoOfEq (by rw [h] : -j = -i)).hom.op := by
  subst h; simp [dualComplex]

private theorem entry_dualFamily {M N : ChainComplex A ℤ} {m : ℤ} (f : Family M N m) (i j : ℤ)
    (h : i + m = j) : entry (dualFamily F f) i j h = F.map (entry f (-j) (-i) (by lia)).op := by
  subst h
  exact entry_rfl _ _

private theorem sub_zsmul_eq {G : Type*} [AddCommGroup G] {c : ℤ} (hc : c * c = 1) (a b : G) :
    a - c • b = -c • (b - c • a) := by
  rw [smul_sub, smul_smul, neg_mul, hc, neg_one_zsmul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]

/-- The dual of the zero family is zero. -/
theorem dualFamily_zero (M N : ChainComplex A ℤ) (m : ℤ) :
    dualFamily F (0 : Family M N m) = 0 := by
  funext k
  exact (congrArg (fun g => F.map (Quiver.Hom.op g)) zero_comp).trans (F.map_zero _ _)

/-- The dual of a sum of families is the sum of the duals. -/
theorem dualFamily_add {M N : ChainComplex A ℤ} {m : ℤ} (f g : Family M N m) :
    dualFamily F (f + g) = dualFamily F f + dualFamily F g := by
  funext k
  exact (congrArg (fun g => F.map (Quiver.Hom.op g)) (Preadditive.add_comp _ _ _ _ _ _)).trans
    F.map_add

/-- The dual commutes with the differential up to a sign. -/
theorem dualFamily_differential {M N : ChainComplex A ℤ} {m : ℤ} (f : Family M N m) :
    differential (sub_add_cancel m 1) (dualFamily F f) =
      (-m.negOnePow : ℤ) • dualFamily F (differential (sub_add_cancel m 1) f) := by
  refine family_ext fun i j hij => ?_
  have hz (g : Family (dualComplex F N) (dualComplex F M) (m - 1)) (c : ℤ) :
      entry (c • g) i j hij = c • entry g i j hij := Preadditive.zsmul_comp _ _ _
  have hm : (m.negOnePow : ℤ) * m.negOnePow = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨m, rfl⟩, Units.val_one]
  rw [hz, entry_dualFamily, entry_differential _ _ i j (j + 1) (i - 1) hij (by lia) rfl,
    entry_differential _ _ (-j) (-i) (-(i - 1)) (-(j + 1)) (by lia) (by lia) (by lia),
    entry_dualFamily, entry_dualFamily, op_sub, F.map_sub, op_comp, F.map_comp, Units.smul_def,
    Units.smul_def, op_zsmul, F.map_zsmul, op_comp, F.map_comp]
  exact sub_zsmul_eq hm _ _

/-- The dual reverses the order of composition. -/
theorem dualFamily_compose {M N K : ChainComplex A ℤ} {p q n : ℤ} (h : p + q = n)
    (g : Family N K p) (f : Family M N q) :
    dualFamily F (compose h g f) =
      compose ((add_comm q p).trans h) (dualFamily F f) (dualFamily F g) := by
  refine family_ext fun i j hij => ?_
  rw [entry_dualFamily, entry_compose, entry_compose, entry_comp _ _ _ _ (-(i + p)) _ (by lia),
    entry_comp _ _ _ _ (i + p) _ rfl, entry_dualFamily, entry_dualFamily, op_comp, F.map_comp]
  rfl

/-- The dual of an identity is an identity. -/
theorem dualFamily_identity (K : ChainComplex A ℤ) :
    dualFamily F (identity K) = identity (dualComplex F K) := by
  refine family_ext fun i j hij => ?_
  rw [entry_dualFamily, entry_identity, entry_identity, XIsoOfEq_dualComplex]

private theorem dualFamily_bijective [F.Full] [F.Faithful] (M N : ChainComplex A ℤ) (m : ℤ) :
    Function.Bijective (dualFamily F : Family M N m → _) := by
  let σ : ℤ ≃ ℤ := ⟨fun k => -(k + m), fun l => -(l + m), fun k => by lia, fun l => by lia⟩
  have hφ (k : ℤ) : Function.Bijective fun g : M.X (σ k) ⟶ N.X (σ k + m) =>
      F.map (g ≫ (N.XIsoOfEq (by lia : -(k + m) + m = -k)).hom).op := by
    refine ⟨fun g g' h => ?_, fun g => ?_⟩
    · exact (cancel_mono _).1 (Quiver.Hom.op_inj (F.map_injective h))
    · obtain ⟨g', hg'⟩ := F.map_surjective g
      refine ⟨g'.unop ≫ (N.XIsoOfEq (by lia : -(k + m) + m = -k)).inv, ?_⟩
      dsimp only
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hg'
  constructor
  · intro f g h
    funext l
    obtain ⟨k, rfl⟩ := σ.surjective l
    exact (hφ k).1 (congrFun h k)
  · intro g
    choose f hf using fun k => (hφ k).2 (g k)
    refine ⟨Equiv.piCongrLeft (fun l => M.X l ⟶ N.X (l + m)) σ f, funext fun k => ?_⟩
    refine Eq.trans ?_ (hf k)
    exact congrArg (fun g : M.X (σ k) ⟶ N.X (σ k + m) =>
      F.map (g ≫ (N.XIsoOfEq (by lia : -(k + m) + m = -k)).hom).op)
        (Equiv.piCongrLeft_apply_apply (fun l => M.X l ⟶ N.X (l + m)) σ f k)

private theorem dualComplex_bijective [F.Full] [F.Faithful]
    (hF : Function.Bijective fun X : A => F.obj (op X)) :
    Function.Bijective (dualComplex F) := by
  constructor
  · rintro ⟨X, d, _, _⟩ ⟨Y, d', _, _⟩ h
    obtain rfl : X = Y := funext fun i => hF.1 (by
      simpa only [dualComplex, neg_neg] using congrArg (fun K : ChainComplex B ℤ => K.X (-i)) h)
    obtain rfl : d = d' := by
      funext i j
      obtain ⟨i, rfl⟩ := neg_surjective i
      obtain ⟨j, rfl⟩ := neg_surjective j
      exact Quiver.Hom.op_inj (F.map_injective
        (congrFun₂ (eq_of_heq (HomologicalComplex.mk.inj h).2) j i))
    rfl
  · rintro ⟨Y, d, hd, hd'⟩
    obtain ⟨X, rfl⟩ : ∃ X : ℤ → A, (fun i => F.obj (op (X (-i)))) = Y := by
      choose X hX using fun i : ℤ => hF.2 (Y (-i))
      exact ⟨X, funext fun i => (hX _).trans (by rw [neg_neg])⟩
    have key (i j : ℤ) : ∃ z : X i ⟶ X j, ∀ i' j' : ℤ, i = -j' → j = -i' →
        HEq (F.map z.op) (d i' j') := by
      obtain ⟨i, rfl⟩ := neg_surjective i
      obtain ⟨j, rfl⟩ := neg_surjective j
      obtain ⟨z, hz⟩ := F.map_surjective (d j i)
      refine ⟨z.unop, fun i' j' h h' => ?_⟩
      obtain rfl := neg_injective h
      obtain rfl := neg_injective h'
      exact heq_of_eq hz
    choose z hz using key
    have hz' (i j : ℤ) : F.map (z (-j) (-i)).op = d i j := eq_of_heq (hz _ _ i j rfl rfl)
    refine ⟨⟨X, z, fun i j h => ?_, fun i j l _ _ => ?_⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := neg_surjective i
      obtain ⟨j, rfl⟩ := neg_surjective j
      refine Quiver.Hom.op_inj (F.map_injective ((hz' j i).trans ?_))
      rw [hd _ _ (fun h' => h (by simp only [ComplexShape.down_Rel] at h' ⊢; lia)), op_zero,
        F.map_zero]
    · obtain ⟨i, rfl⟩ := neg_surjective i
      obtain ⟨j, rfl⟩ := neg_surjective j
      obtain ⟨l, rfl⟩ := neg_surjective l
      refine Quiver.Hom.op_inj (F.map_injective ?_)
      rw [op_comp, F.map_comp, hz', hz', op_zero, F.map_zero]
      by_cases h₁ : (ComplexShape.down ℤ).Rel l j
      · by_cases h₂ : (ComplexShape.down ℤ).Rel j i
        · exact hd' _ _ _ h₁ h₂
        · rw [hd _ _ h₂, comp_zero]
      · rw [hd _ _ h₁, zero_comp]
    · obtain rfl : (fun i j => F.map (z (-j) (-i)).op) = d := funext₂ hz'
      rfl

/-- The dual of a complex is bounded below exactly when the complex is bounded above. -/
theorem boundedBelow_dualComplex_iff [F.Full] [F.Faithful] (K : ChainComplex A ℤ) :
    Homology.boundedBelow B (dualComplex F K) ↔ Homology.boundedAbove A K := by
  have h (X : A) : IsZero (F.obj (op X)) ↔ IsZero X := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← F.map_id, F.map_eq_zero_iff]
    exact ⟨fun h => Quiver.Hom.op_inj h, fun h => congrArg Quiver.Hom.op h⟩
  rw [Homology.boundedBelow_iff, Homology.boundedAbove_iff]
  refine ⟨fun ⟨a, ha⟩ => ⟨-a, fun n hn => ?_⟩, fun ⟨a, ha⟩ => ⟨-a, fun n hn => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := neg_surjective n
    exact (h _).1 (ha n (by lia))
  · exact (h _).2 (ha (-n) (by lia))

variable {Q : ObjectProperty (ChainComplex A ℤ)} {Q' : ObjectProperty (ChainComplex B ℤ)}

/-- The dual as a contravariant functor from the complexes with a property `Q` to the complexes with
a property `Q'`. -/
noncomputable def dualComplexFunctor (hQ : ∀ K, Q K → Q' (dualComplex F K)) :
    ContravariantDGFunctor (fullChainComplexDGCategory Q) (fullChainComplexDGCategory Q') where
  obj K := ⟨dualComplex F K.obj, hQ _ K.property⟩
  map {M N} m := AddMonoidHom.toIntLinearMap
    { toFun := fun f => (dualFamily F (f : Family M.obj N.obj m) : Family _ _ m)
      map_zero' := dualFamily_zero F _ _ _
      map_add' := dualFamily_add F }
  map_one K := dualFamily_identity F K.obj
  map_comp h _ g f := dualFamily_compose F h g f
  diff_map f := (moduleComplex_d_apply (sub_add_cancel _ 1) _).trans
    ((dualFamily_differential F f).trans (congrArg (fun g => (_ : ℤ) • dualFamily F g)
      (moduleComplex_d_apply (sub_add_cancel _ 1) f).symm))

/-- Let `F` be a fully faithful additive functor from the opposite of `A` to `B` that is bijective
on objects, and suppose that a complex in `A` has the property `Q` exactly when its dual has the
property `Q'`. Then the dual gives an isomorphism from the opposite of the nerve of the complexes
with the property `Q` to the nerve of the complexes with the property `Q'`. -/
theorem existsUnique_iso_op_nerve_dualComplex [F.Full] [F.Faithful]
    (hF : Function.Bijective fun X : A => F.obj (op X)) (hQ : ∀ K, Q' (dualComplex F K) ↔ Q K)
    (M : (fullChainComplexDGCategory Q).NerveModel)
    (N : (fullChainComplexDGCategory Q').NerveModel) :
    ∃! Φ : M.toSSet.op ≅ N.toSSet, ∀ (n : ℕ) (s : M.toSSet.op _⦋n⦌),
      (N.equiv n (Φ.hom.app (.op ⦋n⦌) s)).1 =
        (dualComplexFunctor F fun K => (hQ K).2).reverseFamily
          (M.equiv n (SSet.opObjEquiv s)).1 := by
  refine ContravariantDGFunctor.existsUnique_iso_op _ M N ⟨fun K L h => ?_, fun L => ?_⟩
    fun X Y m => dualFamily_bijective F _ _ m
  · exact ObjectProperty.FullSubcategory.ext ((dualComplex_bijective F hF).1
      (congrArg (fun K : Q'.FullSubcategory => K.obj) h))
  · obtain ⟨K, hK⟩ := (dualComplex_bijective F hF).2 L.obj
    exact ⟨⟨K, (hQ K).1 (hK ▸ L.property)⟩, ObjectProperty.FullSubcategory.ext hK⟩

section Injective

variable (A : Type u) [Category.{v} A]

/-- The functor that sends an injective object of `A` to the same object of `Aᵒᵖ`, which is
projective there. -/
def injectiveOpFunctor :
    (isInjective A).FullSubcategoryᵒᵖ ⥤ (isProjective Aᵒᵖ).FullSubcategory where
  obj X := ⟨op X.unop.obj, have := X.unop.property; inferInstanceAs (Projective (op X.unop.obj))⟩
  map f := ObjectProperty.homMk f.unop.hom.op

instance [Preadditive A] : (injectiveOpFunctor A).Additive where

instance : (injectiveOpFunctor A).Faithful where
  map_injective h := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
    (Quiver.Hom.op_inj (congrArg (fun f => f.hom) h)))

instance : (injectiveOpFunctor A).Full where
  map_surjective f := ⟨(ObjectProperty.homMk f.hom.unop).op, rfl⟩

/-- Every projective object of `Aᵒᵖ` is given by exactly one injective object of `A`. -/
theorem injectiveOpFunctor_obj_bijective :
    Function.Bijective fun X => (injectiveOpFunctor A).obj (op X) := by
  refine ⟨fun X Y h => ObjectProperty.FullSubcategory.ext (op_injective
    (congrArg (fun Z => Z.obj) h)), fun Y => ?_⟩
  have := Y.property
  exact ⟨⟨Y.obj.unop, inferInstanceAs (Injective Y.obj.unop)⟩, rfl⟩

end Injective

end HigherAlgebra
