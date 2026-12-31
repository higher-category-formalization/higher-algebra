module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import HigherToposTheory.Chapter1.RealizedKanComparison

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

/-!
# Translation of simplicial sets

In Higher Algebra, Notation 1.3.4.11 and Lemma 1.3.4.12 (September 2017, p. 112),
restriction to the left simplex has a section given by repeating its last vertex.
The contraction works over the discrete base, even for a nonfibrant target.

The join formula in the preceding notation is used simplexwise. For a general
test object it applies with a fixed prefix, as in `translationHomEquiv`. Without
this convention the empty test would give one map into the translation but
as many maps out of the join as there are m-simplices in the target.
-/

universe u

noncomputable section

namespace HigherAlgebra.SimplicialSet

open AugmentedSimplexCategory

variable {X Y : SSet.{u}} {m : ℕ}

/-- The translation by the simplex of degree `m`. Each degree records one map on
the whole join. Precomposition acts on its free right block. -/
@[expose] public def translation (m : ℕ) : SSet.{u} ⥤ SSet.{u} where
  obj X :=
    { obj n := (simplicialJoin Δ[m] (stdSimplex.obj n.unop) ⟶ X)
      map f := ↾fun a ↦ simplicialJoinBifunctor.map
        (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫ a
      map_id n := by
        apply ConcreteCategory.hom_ext
        intro a
        change simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map (𝟙 _)) ≫ a = a
        rw [CategoryTheory.Functor.map_id]
        exact (simplicialJoinBifunctor.map_id (Δ[m], stdSimplex.obj n.unop)) ▸ Category.id_comp a
      map_comp {a b c} f g := by
        apply ConcreteCategory.hom_ext
        intro x
        change simplicialJoinBifunctor.map
          (𝟙 Δ[m] ×ₘ stdSimplex.map (g.unop ≫ f.unop)) ≫ x = _ ≫ _ ≫ x
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
        rfl }
  map {X Y} f :=
    { app d := ↾fun (a : simplicialJoin Δ[m] (stdSimplex.obj d.unop) ⟶ X) ↦ a ≫ f
      naturality _ _ k := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Category.assoc (simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map k.unop)) x f }
  map_id _ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    exact Category.comp_id a
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    exact (Category.assoc a f g).symm

/-- The canonical restriction to the discrete simplicial set of maps from Δ[m]. -/
@[expose] public def translationRestriction (m : ℕ) (X : SSet.{u}) :
    (translation m).obj X ⟶
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj ((Δ[m] : SSet.{u}) ⟶ X) where
  app d := ↾fun a ↦ simplicialJoinInl Δ[m] (stdSimplex.obj d.unop) ≫ a
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change simplicialJoinInl Δ[m] (stdSimplex.obj e.unop) ≫ simplicialJoinBifunctor.map
      (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫ a = simplicialJoinInl Δ[m] (stdSimplex.obj d.unop) ≫ a
    exact (Category.assoc _ _ a).symm.trans
      ((congrArg (· ≫ a) (simplicialJoinInl_naturality (𝟙 Δ[m])
        (stdSimplex.map f.unop))).trans (by rw [Category.id_comp]))

private def restrictPrefix {k : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (X : SSet.{u}) :
    (translation m).obj X ⟶ (translation k).obj X where
  app d := ↾fun a ↦ simplicialJoinBifunctor.map
    (stdSimplex.map f ×ₘ 𝟙 (stdSimplex.obj d.unop)) ≫ a
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro a
    change simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X at a
    change simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 (stdSimplex.obj e.unop)) ≫
      simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map g.unop) ≫ a =
      simplicialJoinBifunctor.map (𝟙 Δ[k] ×ₘ stdSimplex.map g.unop) ≫
        simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 (stdSimplex.obj d.unop)) ≫ a
    rw [← Category.assoc, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      ← simplicialJoinBifunctor.map_comp]
    simp

/-- The restriction arrows as one simplicial diagram, with the index of translation
varying contravariantly. This is the diagram compared in HA 1.3.4.13. -/
public def translationComparison (X : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ Arrow SSet.{u} where
  obj d := Arrow.mk (translationRestriction d.unop.len X)
  map {d e} f := Arrow.homMk (restrictPrefix f.unop X)
    ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map (↾fun a ↦ stdSimplex.map f.unop ≫ a))
    (by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      exact (Category.assoc _ _ a).symm.trans
        ((congrArg (· ≫ a) (simplicialJoinInl_naturality (stdSimplex.map f.unop)
          (𝟙 (stdSimplex.obj n.unop)))).trans (Category.assoc _ _ a)))
  map_id d := by
    apply Arrow.hom_ext
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      change simplicialJoinBifunctor.map
        (stdSimplex.map (𝟙 d.unop) ×ₘ 𝟙 (stdSimplex.obj n.unop)) ≫ a = a
      rw [CategoryTheory.Functor.map_id]
      exact (simplicialJoinBifunctor.map_id (stdSimplex.obj d.unop, stdSimplex.obj n.unop)) ▸
        Category.id_comp a
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro p
      exact (congrArg (· ≫ p) (stdSimplex.map_id d.unop)).trans (Category.id_comp p)
  map_comp {d e k} f g := by
    apply Arrow.hom_ext
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      change simplicialJoin (stdSimplex.obj d.unop) (stdSimplex.obj n.unop) ⟶ X at a
      change simplicialJoinBifunctor.map
          (stdSimplex.map (g.unop ≫ f.unop) ×ₘ 𝟙 (stdSimplex.obj n.unop)) ≫ a =
        simplicialJoinBifunctor.map (stdSimplex.map g.unop ×ₘ 𝟙 (stdSimplex.obj n.unop)) ≫
          simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (stdSimplex.obj n.unop)) ≫ a
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
      rfl
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro p
      exact (congrArg (· ≫ p) (stdSimplex.map_comp g.unop f.unop)).trans (Category.assoc _ _ p)

private abbrev ExtMap (p : (Δ[m] : SSet.{u}) ⟶ X) (Y : SSet.{u}) :=
  {f : Y ⟶ (translation m).obj X //
    ∀ d (x : Y.obj d), (translationRestriction m X).app d (f.app d x) = p}

private def intoExtensions (p : (Δ[m] : SSet.{u}) ⟶ X) (a : ExtMap p Y) :
    Y ⟶ joinExtensions p where
  app d := ↾fun x ↦ Under.homMk (a.val.app d x) (a.property d x)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Under.UnderMorphism.ext
    exact a.val.naturality_apply f x

private def forgetExtensions (p : (Δ[m] : SSet.{u}) ⟶ X) (a : Y ⟶ joinExtensions p) :
    ExtMap p Y :=
  ⟨{ app d := ↾fun x ↦ (a.app d x).right
     naturality {d e} f := by
       apply ConcreteCategory.hom_ext
       intro x
       exact congrArg Under.Hom.right (a.naturality_apply f x) },
    fun d x ↦ Under.w (a.app d x)⟩

private def fiber (p : (Δ[m] : SSet.{u}) ⟶ X) (Y : SSet.{u}) :
    ExtMap p Y ≃ (Y ⟶ joinExtensions p) where
  toFun := intoExtensions p
  invFun := forgetExtensions p
  left_inv _ := rfl
  right_inv _ := rfl

/-- The join formula for an arbitrary test simplicial set with the restriction fixed
to `p`. On a standard simplex the common restriction is forced by a single simplex. -/
public def translationHomEquiv (p : (Δ[m] : SSet.{u}) ⟶ X) (Y : SSet.{u}) :
    {f : Y ⟶ (translation m).obj X //
      ∀ d (x : Y.obj d), (translationRestriction m X).app d (f.app d x) = p} ≃
      {g : simplicialJoin Δ[m] Y ⟶ X // simplicialJoinInl _ _ ≫ g = p} :=
  (fiber p Y).trans (((simplicialJoinUnderLeftAdjunction Δ[m]).homEquiv Y (Under.mk p)).symm.trans
    { toFun f := ⟨f.right, Under.w f⟩
      invFun g := Under.homMk g.val g.property
      left_inv _ := rfl
      right_inv _ := rfl })

/-- Evaluation of the join correspondence. Restriction along a simplex of the
test object takes place on the right block only. -/
public theorem translationHomEquiv_apply (p : (Δ[m] : SSet.{u}) ⟶ X) (Y : SSet.{u})
    (a : {f : Y ⟶ (translation m).obj X //
      ∀ d (x : Y.obj d), (translationRestriction m X).app d (f.app d x) = p})
    (d : SimplexCategoryᵒᵖ) (y : Y.obj d) :
    a.val.app d y = simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ SSet.yonedaEquiv.symm y) ≫
      (translationHomEquiv p Y a).val := by
  let adj := (simplicialJoinUnderLeftAdjunction Δ[m]).homEquiv Y (Under.mk p)
  have e := simplicialJoinUnderLeft_homEquiv_app_right (adj.symm (intoExtensions p a)) d y
  change ((adj (adj.symm (intoExtensions p a))).app d y).right = _ at e
  erw [adj.apply_symm_apply] at e
  exact e

private abbrev L (m : ℕ) (d : SimplexCategory) := inl' ⦋m⦌ d
private abbrev R (m : ℕ) (d : SimplexCategory) := inr' ⦋m⦌ d
private abbrev J (m : ℕ) (d : SimplexCategory) := tensorObjOf ⦋m⦌ d

private lemma L_val (m : ℕ) (d : SimplexCategory) (i : Fin (m + 1)) :
    ((L m d).toOrderHom i).val = i.val := congrArg Fin.val (inl'_eval _ _ i)

private lemma R_val (m : ℕ) (d : SimplexCategory) (i : Fin (d.len + 1)) :
    ((R m d).toOrderHom i).val = m + 1 + i.val := congrArg Fin.val (inr'_eval _ _ i)

private lemma L_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) :
    L m d ≫ tensorHomOf (𝟙 ⦋m⦌) f = L m e :=
  (inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌) (x₂ := .of d) (y₂ := .of e)
    (𝟙 _) f).trans (Category.id_comp _)

private lemma R_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) :
    R m d ≫ tensorHomOf (𝟙 ⦋m⦌) f = f ≫ R m e :=
  inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌) (x₂ := .of d) (y₂ := .of e) (𝟙 _) f

private lemma joint {d e : SimplexCategory} {a b : J m d ⟶ e}
    (hL : L m d ≫ a = L m d ≫ b) (hR : R m d ≫ a = R m d ≫ b) : a = b :=
  tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of d) (z := .of e) a b hL hR

/-- Collapse the right block onto the last vertex of the left block. -/
private def retract (m : ℕ) (d : SimplexCategory) : J m d ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨min i.val m, by change min i.val m < m + 1; omega⟩,
      fun i j h ↦ min_le_min_right _ (Fin.le_def.mp h)⟩

private lemma L_retract (m : ℕ) (d : SimplexCategory) : L m d ≫ retract m d = 𝟙 _ := by
  ext i : 3
  apply Fin.ext
  change min ((L m d).toOrderHom i).val m = i.val
  rw [L_val, min_eq_left (by omega)]

private lemma R_retract (m : ℕ) (d : SimplexCategory) :
    R m d ≫ retract m d = SimplexCategory.const d ⦋m⦌ (Fin.last m) := by
  ext i : 3
  apply Fin.ext
  change min ((R m d).toOrderHom i).val m = m
  rw [R_val, min_eq_right (by omega)]

private lemma retract_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) :
    tensorHomOf (𝟙 ⦋m⦌) f ≫ retract m e = retract m d := by
  apply joint
  · rw [← Category.assoc, L_natural, L_retract, L_retract]
  · rw [← Category.assoc, R_natural, Category.assoc, R_retract, R_retract]
    ext i : 3
    rfl

private def index (m : ℕ) (d : SimplexCategory) (i : ℕ) : Fin (d.len + 1) :=
  ⟨min (i - (m + 1)) d.len, by omega⟩

/-- Before the cut of a time simplex the suffix is constant at the last prefix
vertex. After the cut it retains its position in the joined ordinal. -/
private def sweep {d : SimplexCategory} (m : ℕ) (β : d ⟶ ⦋1⦌) : J m d ⟶ J m d :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if i.val ≤ m ∨ β.toOrderHom (index m d i.val) ≠ 0 then i
        else ⟨m, by change m < m + d.len + 1 + 1; omega⟩
      monotone' := by
        intro i j hij
        have h := Fin.le_def.mp hij
        have he : index m d i.val ≤ index m d j.val := by
          apply Fin.le_def.mpr
          change min (i.val - (m + 1)) d.len ≤ min (j.val - (m + 1)) d.len
          omega
        have hb := β.toOrderHom.monotone he
        have hz (hj : β.toOrderHom (index m d j.val) = 0) :
            β.toOrderHom (index m d i.val) = 0 := Fin.ext (by
          rw [hj] at hb
          exact Nat.eq_zero_of_le_zero (Fin.le_def.mp hb))
        dsimp only
        split_ifs <;> apply Fin.le_def.mpr <;> dsimp only <;> grind }

private lemma L_sweep {d : SimplexCategory} (m : ℕ) (β : d ⟶ ⦋1⦌) :
    L m d ≫ sweep m β = L m d := by
  ext i : 3
  change (sweep m β).toOrderHom ((L m d).toOrderHom i) = _
  have h : ((L m d).toOrderHom i).val ≤ m := by
    rw [L_val]
    have : i.val < m + 1 := i.isLt
    omega
  unfold sweep
  exact ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Or.inl h)))

private lemma R_sweep {d : SimplexCategory} (m : ℕ) (β : d ⟶ ⦋1⦌) (i : Fin (d.len + 1)) :
    (R m d ≫ sweep m β).toOrderHom i =
      if β.toOrderHom i = 0 then (L m d).toOrderHom (Fin.last m) else (R m d).toOrderHom i := by
  have hi : index m d ((R m d).toOrderHom i).val = i := by
    apply Fin.ext
    rw [R_val]
    change min (m + 1 + i.val - (m + 1)) d.len = i.val
    omega
  have ht : ¬ ((R m d).toOrderHom i).val ≤ m := by rw [R_val]; omega
  change (sweep m β).toOrderHom ((R m d).toOrderHom i) = _
  simp only [sweep, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, ht, false_or, hi]
  split_ifs <;> first | rfl | contradiction | (apply Fin.ext; rw [L_val]; rfl)

private lemma sweep_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) (β : e ⟶ ⦋1⦌) :
    sweep m (f ≫ β) ≫ tensorHomOf (𝟙 ⦋m⦌) f = tensorHomOf (𝟙 ⦋m⦌) f ≫ sweep m β := by
  apply joint
  · rw [← Category.assoc, L_sweep, L_natural, ← Category.assoc, L_natural, L_sweep]
  · rw [← Category.assoc, ← Category.assoc, R_natural, Category.assoc]
    ext i : 3
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    have hL := SimplexCategory.congr_toOrderHom_apply (L_natural m f) (Fin.last m)
    have hR := SimplexCategory.congr_toOrderHom_apply (R_natural m f) i
    have h := R_sweep m (f ≫ β) i
    have k := R_sweep m β (f.toOrderHom i)
    rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at hL hR h k
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h hR
    rw [h, k]
    split <;> assumption

private lemma sweep_zero {d : SimplexCategory} (m : ℕ) (β : d ⟶ ⦋1⦌)
    (h : ∀ i, β.toOrderHom i = 0) : sweep m β = retract m d ≫ L m d := by
  apply joint
  · rw [L_sweep, ← Category.assoc, L_retract, Category.id_comp]
  · rw [← Category.assoc, R_retract]
    ext i : 3
    simp only [R_sweep, h, ↓reduceIte]
    rfl

private lemma sweep_one {d : SimplexCategory} (m : ℕ) (β : d ⟶ ⦋1⦌)
    (h : ∀ i, β.toOrderHom i = 1) : sweep m β = 𝟙 _ := by
  apply joint
  · rw [L_sweep, Category.comp_id]
  · rw [Category.comp_id]
    ext i : 3
    rw [R_sweep, h]
    simp

private abbrev discreteBase (m : ℕ) (X : SSet.{u}) :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj ((Δ[m] : SSet.{u}) ⟶ X)

private def joinIso (m : ℕ) (d : SimplexCategory) :
    simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d) ≅ stdSimplex.obj (J m d) :=
  simplicialJoinStdIso m d.len

private lemma join_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) :
    simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ stdSimplex.map f) ≫
        (joinIso m e).hom =
      (joinIso m d).hom ≫ stdSimplex.map (tensorHomOf (𝟙 ⦋m⦌) f) := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  simpa only [CategoryTheory.Functor.map_id] using! simplicialJoinStdIso_naturality.{u} (𝟙 ⦋m⦌) f

private def sectionMap (m : ℕ) (X : SSet.{u}) : discreteBase m X ⟶ (translation m).obj X where
  app d := ↾fun p ↦ (joinIso m d.unop).hom ≫ stdSimplex.map (retract m d.unop) ≫ p
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro p
    change (joinIso m e.unop).hom ≫ stdSimplex.map (retract m e.unop) ≫ p =
      simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫
        (joinIso m d.unop).hom ≫ stdSimplex.map (retract m d.unop) ≫ p
    rw [← Category.assoc (simplicialJoinBifunctor.map _), join_natural, Category.assoc,
      ← Category.assoc (stdSimplex.map _),
      ← CategoryTheory.Functor.map_comp, retract_natural]

private lemma section_restrict (m : ℕ) (X : SSet.{u}) :
    sectionMap m X ≫ translationRestriction m X = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro p
  change simplicialJoinInl Δ[m] (stdSimplex.obj d.unop) ≫ (joinIso m d.unop).hom ≫
    stdSimplex.map (retract m d.unop) ≫ p = p
  have h : simplicialJoinInl (Δ[m] : SSet.{u}) (stdSimplex.obj d.unop) ≫
      (joinIso m d.unop).hom = stdSimplex.map (L m d.unop) :=
    simplicialJoinStdIso_inl m d.unop.len
  rw [← Category.assoc, h, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    L_retract, CategoryTheory.Functor.map_id, Category.id_comp]

private def move (m : ℕ) {d : SimplexCategory} (β : d ⟶ ⦋1⦌) :
    simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d) ⟶
      simplicialJoin Δ[m] (stdSimplex.obj d) :=
  (joinIso m d).hom ≫ stdSimplex.map (sweep m β) ≫ (joinIso m d).inv

private lemma move_natural {d e : SimplexCategory} (m : ℕ) (f : d ⟶ e) (β : e ⟶ ⦋1⦌) :
    move.{u} m (f ≫ β) ≫ simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f) =
      simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f) ≫ move m β := by
  rw [← cancel_mono (joinIso m e).hom]
  unfold move
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [join_natural, ← Category.assoc (simplicialJoinBifunctor.map _), join_natural,
    Category.assoc, ← Category.assoc (joinIso m d).inv, Iso.inv_hom_id, Category.id_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sweep_natural]

private def deformation (m : ℕ) (X : SSet.{u}) :
    (translation m).obj X ⊗ Δ[1] ⟶ (translation m).obj X where
  app _ := ↾fun x ↦ move m (stdSimplex.objEquiv x.2) ≫ x.1
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, β⟩
    change move m (f.unop ≫ stdSimplex.objEquiv β) ≫
        simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫ a =
      simplicialJoinBifunctor.map (𝟙 Δ[m] ×ₘ stdSimplex.map f.unop) ≫
        move m (stdSimplex.objEquiv β) ≫ a
    exact (Category.assoc _ _ a).symm.trans
      ((congrArg (· ≫ a) (move_natural m f.unop _)).trans (Category.assoc _ _ a))

private lemma at_zero (m : ℕ) (X : SSet.{u}) :
    ι₀ ≫ deformation m X = translationRestriction m X ≫ sectionMap m X := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X at a
  let β := stdSimplex.objEquiv (((ι₀ (X := (translation m).obj X)).app d a).2)
  have hz : ∀ i, β.toOrderHom i = 0 := by
    obtain ⟨⟨n⟩⟩ := d
    exact ι₀_app_snd_apply a
  change move m β ≫ a = (joinIso m d.unop).hom ≫ stdSimplex.map (retract m d.unop) ≫
    simplicialJoinInl Δ[m] (stdSimplex.obj d.unop) ≫ a
  have h : stdSimplex.map (L m d.unop) ≫ (joinIso.{u} m d.unop).inv =
      simplicialJoinInl Δ[m] (stdSimplex.obj d.unop) := by
    rw [← cancel_mono (joinIso m d.unop).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (simplicialJoinStdIso_inl m d.unop.len).symm
  rw [move, sweep_zero m β hz, CategoryTheory.Functor.map_comp,
    Category.assoc (stdSimplex.map _), h, Category.assoc, Category.assoc]

private lemma at_one (m : ℕ) (X : SSet.{u}) : ι₁ ≫ deformation m X = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change simplicialJoin (Δ[m] : SSet.{u}) (stdSimplex.obj d.unop) ⟶ X at a
  let β := stdSimplex.objEquiv (((ι₁ (X := (translation m).obj X)).app d a).2)
  have ho : ∀ i, β.toOrderHom i = 1 := by
    obtain ⟨⟨n⟩⟩ := d
    exact ι₁_app_snd_apply a
  change move m β ≫ a = a
  rw [move, sweep_one m β ho, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id, Category.id_comp]

/-- Higher Algebra, Lemma 1.3.4.12. Restriction admits a simplicial homotopy
inverse, with a strict section identity in the discrete base. -/
public theorem hasSimplicialHomotopyInverse_translationRestriction (m : ℕ) (X : SSet.{u}) :
    HasSimplicialHomotopyInverse (translationRestriction m X) := by
  refine ⟨sectionMap m X, ⟨?_⟩, ?_⟩
  · exact
      { h := deformation m X
        h₀ := at_zero m X
        h₁ := at_one m X
        rel := by
          apply NatTrans.ext
          funext d
          apply ConcreteCategory.hom_ext
          rintro ⟨x, _⟩
          exact x.property.elim }
  · rw [section_restrict]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- The degreewise comparison used for geometric realization in HA 1.3.4.13–14. -/
public theorem weakEquivalence_translationRestriction (m : ℕ) (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (translationRestriction m X) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_translationRestriction m X)

end HigherAlgebra.SimplicialSet

end
