module

public import HigherAlgebra.DGCategory.Cylinder
public import HigherAlgebra.DGCategory.Nerve.StrictOvercategories
import HigherAlgebra.DoldKan.ProductSimplexChains
import HigherAlgebra.Localization.EquivalenceCylinders
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Cylinders and elements of the presheaves of normalized families

Let `D` be a differential graded category with an underlying category `C`, and suppose that every
object `X` has a cylinder. Then the cylinders form a functor on `C`. For an object `Y`, this functor
lifts to the elements of the presheaf of normalized families of `D.Map X Y` on `Δ[n]`. The lift
sends a family `F` to a family on the cylinder that is `F` on the first copy of `X` and the constant
family of the value of `F` at the vertex `0` on the second copy. The homotopy in the cylinder
contributes the values of `F` on the cones with cone point `0`.

The two inclusions into the cylinders are natural transformations. They relate the identity and the
passage to constant families. So the elements of degree `0` and of degree `n` are equivalent after
inverting the inclusions into the cylinders.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory CartesianMonoidalCategory
open HigherAlgebra.DoldKan HigherAlgebra.Localization
open HigherAlgebra.DoldKan.ProductChains (δ_zero_shift δ_succ_shift)
open SSet.Augmented.StandardSimplex (shift)
open scoped Simplicial MonoidalCategory

universe w v u

namespace HigherAlgebra.DGCategory

section Functor

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} [Category.{v} C]
  (U : D.UnderlyingCategory) {Z : C → C} (c : ∀ X, D.Cylinder X (Z X))

namespace Cylinder

/-- The first inclusion as a morphism of the underlying category. -/
@[expose] def inl {X Z : C} (c : D.Cylinder X Z) : X ⟶ Z := U.equiv.symm ⟨c.i₀, c.d_i₀⟩

/-- The second inclusion as a morphism of the underlying category. -/
@[expose] def inr {X Z : C} (c : D.Cylinder X Z) : X ⟶ Z := U.equiv.symm ⟨c.i₁, c.d_i₁⟩

/-- The first inclusion belongs to the cycle `c.i₀`. -/
theorem equiv_inl {X Z : C} (c : D.Cylinder X Z) : (U.equiv (c.inl U)).1 = c.i₀ :=
  congrArg Subtype.val (U.equiv.apply_symm_apply _)

/-- The second inclusion belongs to the cycle `c.i₁`. -/
theorem equiv_inr {X Z : C} (c : D.Cylinder X Z) : (U.equiv (c.inr U)).1 = c.i₁ :=
  congrArg Subtype.val (U.equiv.apply_symm_apply _)

variable {X X' X'' Z Z' Z'' : C} (c : D.Cylinder X Z) (c' : D.Cylinder X' Z')
  (c'' : D.Cylinder X'' Z'')

/-- The map of cylinders of a morphism. -/
private def mapCycle (f : X ⟶ X') : (D.Map Z Z').X 0 :=
  c.desc (add_neg_cancel 1) (D.comp (add_zero 0) c'.i₀ (U.equiv f).1)
    (D.comp (add_zero 0) c'.i₁ (U.equiv f).1) (D.comp (add_zero 1) c'.h (U.equiv f).1)

private theorem d_mapCycle (f : X ⟶ X') : (D.Map Z Z').d 0 (-1) (mapCycle U c c' f) = 0 := by
  have hd {p r : ℤ} (hr : r = p - 1) (z : (D.Map X' Z').X p) :
      (D.Map X Z').d p r (D.comp (add_zero p) z (U.equiv f).1) =
        D.comp (add_zero r) ((D.Map X' Z').d p r z) (U.equiv f).1 := by
    subst hr
    exact ConcreteCategory.congr_hom ((D.cyclePrecomp (U.equiv f).2 Z').comm p (p - 1)) z
  have e₀ := hd (p := 0) (r := -1) rfl c'.i₀
  have e₁ := hd (p := 0) (r := -1) rfl c'.i₁
  have e₂ := hd (p := 1) (r := 0) rfl c'.h
  rw [mapCycle, d_desc _ _ _ _ _ (zero_add (-1)), e₀, e₁, e₂, c'.d_i₀, c'.d_i₁, c'.d_h, map_zero,
    LinearMap.zero_apply, map_sub, LinearMap.sub_apply, Int.negOnePow_zero, one_smul,
    sub_add_sub_cancel, sub_self, desc_zero]

/-- The map of cylinders of a morphism of the underlying category. -/
def map (f : X ⟶ X') : Z ⟶ Z' := U.equiv.symm ⟨mapCycle U c c' f, d_mapCycle U c c' f⟩

private theorem equiv_map (f : X ⟶ X') : (U.equiv (map U c c' f)).1 = mapCycle U c c' f :=
  congrArg Subtype.val (U.equiv.apply_symm_apply _)

/-- The composite of a map from a cylinder with the map of cylinders of `f`. -/
theorem desc_comp_map {Y : C} {p q : ℤ} (hq : q + -1 = p) (a b : (D.Map X' Y).X p)
    (e : (D.Map X' Y).X q) (f : X ⟶ X') :
    D.comp (add_zero p) (c'.desc hq a b e) (U.equiv (map U c c' f)).1 =
      c.desc hq (D.comp (add_zero p) a (U.equiv f).1) (D.comp (add_zero p) b (U.equiv f).1)
        (D.comp (add_zero q) e (U.equiv f).1) := by
  obtain rfl : p + 1 = q := by lia
  rw [equiv_map, mapCycle]
  refine c.hom_ext ?_ ?_ ?_
  · rw [D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p), desc_i₀, desc_i₀,
      ← D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p), desc_i₀]
  · rw [D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p), desc_i₁, desc_i₁,
      ← D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p), desc_i₁]
  · rw [D.assoc (add_zero p) (zero_add 1) rfl rfl, desc_h, desc_h,
      ← D.assoc rfl (add_zero 1) (add_zero (p + 1)) rfl, desc_h]

/-- The map of cylinders of an identity. -/
theorem map_id : map U c c (𝟙 X) = 𝟙 Z := by
  refine U.equiv.injective (Subtype.ext ((equiv_map U c c _).trans ?_))
  rw [mapCycle, U.equiv_id, U.equiv_id, D.comp_one, D.comp_one, D.comp_one]
  refine c.hom_ext ?_ ?_ ?_
  · rw [desc_i₀, D.one_comp]
  · rw [desc_i₁, D.one_comp]
  · rw [desc_h]; exact (D.one_comp _).symm

/-- The map of cylinders of a composite. -/
theorem map_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    map U c c'' (f ≫ g) = map U c c' f ≫ map U c' c'' g := by
  refine U.equiv.injective (Subtype.ext ?_)
  rw [U.equiv_comp, equiv_map U c' c'', mapCycle, desc_comp_map, equiv_map, mapCycle,
    U.comp_comp_right, U.comp_comp_right, U.comp_comp_right]

/-- The first inclusions are natural. -/
theorem inl_map (f : X ⟶ X') : c.inl U ≫ map U c c' f = f ≫ c'.inl U := by
  refine U.equiv.injective (Subtype.ext ?_)
  rw [U.equiv_comp, U.equiv_comp, equiv_map, equiv_inl, equiv_inl, mapCycle, desc_i₀]

/-- The second inclusions are natural. -/
theorem inr_map (f : X ⟶ X') : c.inr U ≫ map U c c' f = f ≫ c'.inr U := by
  refine U.equiv.injective (Subtype.ext ?_)
  rw [U.equiv_comp, U.equiv_comp, equiv_map, equiv_inr, equiv_inr, mapCycle, desc_i₁]

section Families

variable {Y : C} {n : ℕ}

private theorem δ_one_shift (σ : ⦋0⦌ ⟶ ⦋n⦌) : SimplexCategory.δ 1 ≫ shift σ =
    (σ ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
  ext i : 3
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The restriction of a family to the vertex `0`, as a constant family. -/
private abbrev constant (F : SimplexFamily (D.Map X Y) n) : SimplexFamily (D.Map X Y) n :=
  (F.pullback (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).pullback (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

omit [Category.{v} C] in
private theorem constant_succ {F : SimplexFamily (D.Map X Y) n} (hF : F.IsNormalized) {m : ℕ}
    (σ : ⦋m + 1⦌ ⟶ ⦋n⦌) : constant F (m + 1) σ = 0 :=
  hF.eq_zero _ fun h => absurd (h (a₁ := (0 : Fin (m + 2))) (a₂ := 1) rfl) (by simp)

/-- The family on the cylinder that belongs to a family `F` on `X`. It connects `F` with the family
that is constant at the vertex `0` of `F`. -/
private def family (F : SimplexFamily (D.Map X Y) n) : SimplexFamily (D.Map Z Y) n := fun m σ =>
  c.desc (q := (m + 1 : ℕ)) (by lia) (F m σ) (constant F m σ)
    ((m : ℤ).negOnePow • F (m + 1) (shift σ))

omit [Category.{v} C] in
private theorem isNormalized_family {F : SimplexFamily (D.Map X Y) n} (hF : F.IsNormalized) :
    (c.family F).IsNormalized where
  eq_zero σ h := by
    have hK : (constant F).IsNormalized := (hF.pullback _).pullback _
    have h' : ¬ Function.Injective (shift σ).toOrderHom := fun hi => h fun a b hab =>
      Fin.succ_injective _ (hi hab)
    rw [family, hF.eq_zero σ h, hK.eq_zero σ h, hF.eq_zero _ h', smul_zero, desc_zero]
  d_succ {m} σ := by
    have hK : (constant F).IsNormalized := (hF.pullback _).pullback _
    have hε : ((m + 1 : ℕ) : ℤ).negOnePow = -(m : ℤ).negOnePow := by
      rw [Nat.cast_succ, Int.negOnePow_succ]
    have e₀ : (D.Map X Y).d ((m + 1 + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) (F (m + 1 + 1) (shift σ)) =
        F (m + 1) σ - ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          F (m + 1) (shift (SimplexCategory.δ i ≫ σ)) := by
      rw [hF.d_succ, Fin.sum_univ_succ, δ_zero_shift, Fin.val_zero, pow_zero, one_smul,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ_succ_shift, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    have e : (D.Map X Y).d ((m + 1 + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)
        (((m + 1 : ℕ) : ℤ).negOnePow • F (m + 1 + 1) (shift σ)) +
          ((m + 1 : ℕ) : ℤ).negOnePow • (constant F (m + 1) σ - F (m + 1) σ) =
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((m : ℤ).negOnePow • F (m + 1) (shift (SimplexCategory.δ i ≫ σ))) := by
      rw [constant_succ hF, hε, Units.smul_def, map_zsmul, e₀, Units.smul_def, ← smul_add,
        zero_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub, Units.val_neg, neg_smul, smul_neg,
        neg_neg, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    refine (c.d_desc _ _ _ _ (by lia)).trans ?_
    rw [e, hF.d_succ, hK.d_succ]
    exact (c.sum_zsmul_desc _ _ _ _ _ _).symm
  d_zero σ := by
    have hK : (constant F).IsNormalized := (hF.pullback _).pullback _
    have e : (D.Map X Y).d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)
        (((0 : ℕ) : ℤ).negOnePow • F (0 + 1) (shift σ)) +
          ((0 : ℕ) : ℤ).negOnePow • (constant F 0 σ - F 0 σ) = 0 := by
      have e₀ := hF.d_succ (shift σ)
      rw [Fin.sum_univ_two, δ_zero_shift, δ_one_shift, Fin.val_zero, Fin.val_one, pow_zero,
        pow_one, one_smul, neg_one_smul] at e₀
      have h₁ : ((0 : ℕ) : ℤ).negOnePow = 1 := Int.negOnePow_zero
      rw [h₁, one_smul, one_smul]
      refine (congrArg (· + _) e₀).trans ?_
      exact (congrArg (· + _) (sub_eq_add_neg _ _).symm).trans
        ((sub_add_sub_cancel _ _ _).trans (sub_self _))
    refine (c.d_desc _ _ _ _ (by lia)).trans ?_
    rw [e, hF.d_zero, hK.d_zero]
    exact c.desc_zero _

private theorem family_map (F : SimplexFamily (D.Map X' Y) n) (f : X ⟶ X') :
    (c'.family F).map (U.precomp (map U c c' f) Y) = c.family (F.map (U.precomp f Y)) := by
  funext m σ
  refine (desc_comp_map U c c' _ _ _ _ f).trans ?_
  refine congrArg (c.desc _ _ _) ?_
  exact ((U.precomp f Y).f _ |>.hom.map_smul_of_tower _ _)

private theorem family_inl (F : SimplexFamily (D.Map X Y) n) :
    (c.family F).map (U.precomp (c.inl U) Y) = F := by
  funext m σ
  exact (congrArg (D.comp (add_zero _) (c.family F m σ)) (c.equiv_inl U)).trans
    (c.desc_i₀ _ _ _ _)

private theorem family_inr (F : SimplexFamily (D.Map X Y) n) :
    (c.family F).map (U.precomp (c.inr U) Y) = constant F := by
  funext m σ
  exact (congrArg (D.comp (add_zero _) (c.family F m σ)) (c.equiv_inr U)).trans
    (c.desc_i₁ _ _ _ _)

end Families

end Cylinder

end Functor

section Elements

variable {k : Type v} [CommRing k] {C : Type u} [SmallCategory C] {D : DGCategory.{u, u} k C}
  (U : D.UnderlyingCategory) {Z : C → C} (c : ∀ X, D.Cylinder X (Z X)) (Y : C) (n : ℕ)

/-- The presheaf of normalized families on `Δ[n]`. -/
private abbrev families : Cᵒᵖ ⥤ Type u := U.familyPresheaf Y ⋙ (evaluation _ _).obj (op ⦋n⦌)

/-- The cylinder functor on the elements of the presheaf of normalized families. -/
private def cylinderFunctor :
    (families U Y n).Elementsᵒᵖ ⥤ (families U Y n).Elementsᵒᵖ where
  obj x := op (Functor.elementsMk _ (op (Z x.unop.obj.unop))
    ⟨(c x.unop.obj.unop).family x.unop.val.1, (c _).isNormalized_family x.unop.val.2⟩)
  map {x y} f := (Functor.Elements.homMk (Cylinder.map U (c _) (c _) f.unop.hom.unop).op
    (Subtype.ext ((Cylinder.family_map U (c _) (c _) y.unop.val.1 f.unop.hom.unop).trans
      (congrArg (fun F => (c x.unop.obj.unop).family F.1) f.unop.map_val)))).op
  map_id _ := congrArg Quiver.Hom.op (Functor.Elements.hom_ext
    (congrArg Quiver.Hom.op (Cylinder.map_id U _)))
  map_comp _ _ := congrArg Quiver.Hom.op (Functor.Elements.hom_ext
    (congrArg Quiver.Hom.op (Cylinder.map_comp U _ _ _ _ _)))

/-- The constant families of the values at the vertex `0`. -/
private def constantFunctor :
    (families U Y n).Elementsᵒᵖ ⥤ (families U Y n).Elementsᵒᵖ :=
  (NatTrans.mapElements (Functor.whiskerLeft (U.familyPresheaf Y)
    ((evaluation _ _).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op))).op ⋙
  (NatTrans.mapElements (Functor.whiskerLeft (U.familyPresheaf Y)
    ((evaluation _ _).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op))).op

private def inlTrans : 𝟭 _ ⟶ cylinderFunctor U c Y n where
  app x := (Functor.Elements.homMk ((c x.unop.obj.unop).inl U).op
    (Subtype.ext ((c x.unop.obj.unop).family_inl U x.unop.val.1))).op
  naturality _ _ f := by
    exact congrArg Quiver.Hom.op (Functor.Elements.hom_ext
      (congrArg Quiver.Hom.op (Cylinder.inl_map U (c _) (c _) f.unop.hom.unop).symm))

private def inrTrans : constantFunctor U Y n ⟶ cylinderFunctor U c Y n where
  app x := (Functor.Elements.homMk ((c x.unop.obj.unop).inr U).op
    (Subtype.ext ((c x.unop.obj.unop).family_inr U x.unop.val.1))).op
  naturality _ _ f := by
    exact congrArg Quiver.Hom.op (Functor.Elements.hom_ext
      (congrArg Quiver.Hom.op (Cylinder.inr_map U (c _) (c _) f.unop.hom.unop).symm))

private theorem edge_mem {W : Set ((Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C)}
    {E : Type u} [SmallCategory E] {G H : E ⥤ E} (α : G ⟶ H) (P : E ⥤ C)
    (h : ∀ x, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (P.map (α.app x))) ∈ W)
    (t : (CategoryTheory.nerve E) _⦋0⦌) :
    lift (SSet.const t) (𝟙 Δ[1]) ≫ nerveNatTransCylinder α ≫ nerveMap P ∈ W := by
  convert h (t.obj 0) using 1
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  refine (congrArg ((nerveMap P).app (op ⦋1⦌))
    (WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder α t)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- If both inclusions of all cylinders belong to `W`, then the elements of degree `0` and of degree
`n` of the presheaf of normalized families are equivalent after inverting `W`. -/
theorem isEquivalenceAfterInverting_elementsOver_const
    {W : Set ((Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C)}
    (h₀ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inl U)) ∈ W)
    (h₁ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inr U)) ∈ W) :
    IsEquivalenceAfterInverting W
      ((elementsOver (U.familyPresheaf Y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
  refine isEquivalenceAfterInverting_of_section
    (v := (elementsOver (U.familyPresheaf Y)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) ?_
    (nerveNatTransCylinder (inlTrans U c Y n)) (nerveNatTransCylinder (inrTrans U c Y n))
    (edge_mem _ ((Functor.Elements.π _).leftOp) fun x => h₀ x.unop.obj.unop)
    (edge_mem _ ((Functor.Elements.π _).leftOp) fun x => h₁ x.unop.obj.unop)
    (ι₀_nerveNatTransCylinder _) (ι₁_nerveNatTransCylinder _) (ι₀_nerveNatTransCylinder _)
    (ι₁_nerveNatTransCylinder _)
  rw [← Functor.map_comp, ← op_comp, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ _) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]

end Elements

end HigherAlgebra.DGCategory
