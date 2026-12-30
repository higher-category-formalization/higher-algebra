module

public import HigherAlgebra.DGCategory.QuasiEquivalence
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# The mapping path category of a differential graded functor

Let `F` be a differential graded functor from `A` to `B`. The objects of the mapping path category
are the triples of an object `X` of `A`, an object `Y` of `B` and a homotopy equivalence `f` from
`F X` to `Y`. A homogeneous element of degree `n` from `(X, Y, f)` to `(X', Y', f')` is a triple of
elements `u` from `X` to `X'` and `v` from `Y` to `Y'` of degree `n` and `w` from `F X` to `Y'` of
degree `n + 1`. The triple is a cycle if `u` and `v` are cycles and the boundary of `w` is
`f' (F u) - v f`.

The projection to `B` is a fibration, the projection to `A` is a quasi-equivalence, and `F` factors
through the mapping path category. We conclude that a differential graded functor with the left
lifting property with respect to all fibrations is a quasi-equivalence.
-/

public section

open CategoryTheory

universe w u

namespace HigherAlgebra.DGCat

open DGCategory

variable {k : Type u} [CommRing k] {A B : DGCat.{w, w} k} (F : A ⟶ B)

namespace MappingPath

/-- The objects of the mapping path category. -/
private structure Obj where
  /-- The object of `A`. -/
  fst : A.carrier
  /-- The object of `B`. -/
  snd : B.carrier
  /-- The homotopy equivalence. -/
  hom : (B.str.Map (DGFunctor.obj F fst) snd).X 0
  isHomotopyEquivalence : IsHomotopyEquivalence hom

variable {F}

/-- The homogeneous elements of the mapping path category. -/
private abbrev Hom (X Y : Obj F) (n : ℤ) : Type w :=
  (A.str.Map X.fst Y.fst).X n × (B.str.Map X.snd Y.snd).X n ×
    (B.str.Map (DGFunctor.obj F X.fst) Y.snd).X (n + 1)

/-- The differential of the mapping path category. -/
private def d (X Y : Obj F) (n m : ℤ) (h : m + 1 = n) : Hom X Y n →ₗ[k] Hom X Y m where
  toFun x := ((A.str.Map _ _).d n m x.1, (B.str.Map _ _).d n m x.2.1,
    B.str.comp (by lia : 0 + n = m + 1) Y.hom (DGFunctor.mapHom F x.1) -
      B.str.comp (by lia : n + 0 = m + 1) x.2.1 X.hom - (B.str.Map _ _).d (n + 1) (m + 1) x.2.2)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) ?_)
    simp only [Prod.fst_add, Prod.snd_add, DGFunctor.mapHom_add, map_add, LinearMap.add_apply]
    abel
  map_smul' r x := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, DGFunctor.mapHom_smul, map_smul, LinearMap.smul_apply,
      smul_sub, RingHom.id_apply]

private theorem d_d (X Y : Obj F) {n m l : ℤ} (h : m + 1 = n) (h' : l + 1 = m) (x : Hom X Y n) :
    d X Y m l h' (d X Y n m h x) = 0 := by
  refine Prod.ext (A.str.d_d n m l x.1) (Prod.ext (B.str.d_d n m l x.2.1) ?_)
  have h₁ := d_comp (by lia : 0 + n = m + 1) (by lia : -1 + n = l + 1) (by lia : 0 + m = l + 1)
    Y.hom (DGFunctor.mapHom F x.1)
  have h₂ := d_comp (by lia : n + 0 = m + 1) (by lia : m + 0 = l + 1) (by lia : n + -1 = l + 1)
    x.2.1 X.hom
  rw [Y.isHomotopyEquivalence.1, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero,
    one_smul] at h₁
  rw [X.isHomotopyEquivalence.1, map_zero, smul_zero, add_zero] at h₂
  change B.str.comp _ Y.hom (DGFunctor.mapHom F ((A.str.Map _ _).d n m x.1)) -
    B.str.comp _ ((B.str.Map _ _).d n m x.2.1) X.hom -
      (B.str.Map _ _).d (m + 1) (l + 1) (_ - _ - _) = 0
  rw [map_sub, map_sub, h₁, h₂, B.str.d_d, DGFunctor.mapHom_d]
  abel

/-- The complexes of morphisms of the mapping path category. -/
private def complex (X Y : Obj F) : ChainComplex (ModuleCat.{w} k) ℤ where
  X n := ModuleCat.of k (Hom X Y n)
  d n m := if h : m + 1 = n then ModuleCat.ofHom (d X Y n m h) else 0
  shape n m h := dite_eq_right h
  d_comp_d' n m l h h' := by
    rw [dite_eq_left (show m + 1 = n from h), dite_eq_left (show l + 1 = m from h')]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => d_d X Y h h' x)

private theorem complex_d (X Y : Obj F) {n m : ℤ} (h : m + 1 = n) (x : Hom X Y n) :
    (complex X Y).d n m (x : Hom X Y n) = d X Y n m h x :=
  congrArg (fun φ => φ.hom x) (dite_eq_left h : (complex X Y).d n m = ModuleCat.ofHom (d X Y n m h))

private theorem complex_d_eq_zero (X Y : Obj F) {n m : ℤ} (h : ¬m + 1 = n) (x : Hom X Y n) :
    (complex X Y).d n m (x : Hom X Y n) = (0 : Hom X Y m) :=
  congrArg (fun φ => φ.hom x) ((complex X Y).shape n m h)

/-- The composition of the mapping path category. -/
private def comp {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (y : Hom Y Z p) (x : Hom X Y q) :
    Hom X Z n :=
  (A.str.comp h y.1 x.1, B.str.comp h y.2.1 x.2.1,
    p.negOnePow • B.str.comp (by lia : p + (q + 1) = n + 1) y.2.1 x.2.2 +
      B.str.comp (by lia : p + 1 + q = n + 1) y.2.2 (DGFunctor.mapHom F x.1))

private theorem comp_add_left {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (y y' : Hom Y Z p)
    (x : Hom X Y q) : comp h (y + y') x = comp h y x + comp h y' x := by
  refine Prod.ext (LinearMap.map_add₂ _ _ _ _) (Prod.ext (LinearMap.map_add₂ _ _ _ _) ?_)
  simp only [comp, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add]
  abel

private theorem comp_smul_left {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (r : k) (y : Hom Y Z p)
    (x : Hom X Y q) : comp h (r • y) x = r • comp h y x := by
  refine Prod.ext (LinearMap.map_smul₂ _ _ _ _) (Prod.ext (LinearMap.map_smul₂ _ _ _ _) ?_)
  simp only [comp, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Units.smul_def]
  module

private theorem comp_add_right {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (y : Hom Y Z p)
    (x x' : Hom X Y q) : comp h y (x + x') = comp h y x + comp h y x' := by
  refine Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) ?_)
  simp only [comp, Prod.fst_add, Prod.snd_add, map_add, DGFunctor.mapHom_add, smul_add]
  abel

private theorem comp_smul_right {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (r : k) (y : Hom Y Z p)
    (x : Hom X Y q) : comp h y (r • x) = r • comp h y x := by
  refine Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) ?_)
  simp only [comp, Prod.smul_fst, Prod.smul_snd, map_smul, DGFunctor.mapHom_smul, Units.smul_def]
  module

private theorem comp_assoc {W X Y Z : Obj F} {p q r a b n : ℤ} (hrq : r + q = a) (hqp : q + p = b)
    (ha : a + p = n) (hb : r + b = n) (x : Hom W X p) (y : Hom X Y q) (z : Hom Y Z r) :
    comp ha (comp hrq z y) x = comp hb z (comp hqp y x) := by
  refine Prod.ext (A.str.assoc _ _ _ _ _ _ _) (Prod.ext (B.str.assoc _ _ _ _ _ _ _) ?_)
  simp only [comp, map_add, LinearMap.add_apply, DGFunctor.mapHom_comp, Units.smul_def, map_zsmul,
    LinearMap.smul_apply]
  rw [B.str.assoc hrq (by lia : q + (p + 1) = b + 1) _ (by lia : r + (b + 1) = n + 1),
    B.str.assoc _ (by lia : q + 1 + p = b + 1) _ (by lia : r + (b + 1) = n + 1),
    B.str.assoc _ hqp _ (by lia : r + 1 + b = n + 1), ← hrq, Int.negOnePow_add, Units.val_mul,
    mul_smul, smul_add, add_assoc]

private theorem d_comp' {X Y Z : Obj F} {p q n : ℤ} (h : p + q = n) (y : Hom Y Z p)
    (x : Hom X Y q) : d X Z n (n - 1) (by lia) (comp h y x) =
      comp (by lia : p - 1 + q = n - 1) (d Y Z p (p - 1) (by lia) y) x +
        p.negOnePow • comp (by lia : p + (q - 1) = n - 1) y (d X Y q (q - 1) (by lia) x) := by
  refine Prod.ext (A.str.leibniz h _ _) (Prod.ext (B.str.leibniz h _ _) ?_)
  have h₁ := d_comp (by lia : p + (q + 1) = n + 1) (by lia : p - 1 + (q + 1) = n - 1 + 1)
    (by lia : p + (q - 1 + 1) = n - 1 + 1) y.2.1 x.2.2
  have h₂ := d_comp (by lia : p + 1 + q = n + 1) (by lia : p - 1 + 1 + q = n - 1 + 1)
    (by lia : p + 1 + (q - 1) = n - 1 + 1) y.2.2 (DGFunctor.mapHom F x.1)
  have h₃ := B.str.assoc (by lia : 0 + p = p - 1 + 1) h (by lia : p - 1 + 1 + q = n - 1 + 1)
    (by lia : 0 + n = n - 1 + 1) (DGFunctor.mapHom F x.1) (DGFunctor.mapHom F y.1) Z.hom
  have h₄ := B.str.assoc (by lia : p + 0 = p - 1 + 1) (by lia : 0 + q = q - 1 + 1)
    (by lia : p - 1 + 1 + q = n - 1 + 1) (by lia : p + (q - 1 + 1) = n - 1 + 1)
    (DGFunctor.mapHom F x.1) Y.hom y.2.1
  have h₅ := B.str.assoc h (by lia : q + 0 = q - 1 + 1) (by lia : n + 0 = n - 1 + 1)
    (by lia : p + (q - 1 + 1) = n - 1 + 1) X.hom x.2.1 y.2.1
  change B.str.comp _ Z.hom (DGFunctor.mapHom F (A.str.comp h y.1 x.1)) -
      B.str.comp _ (B.str.comp h y.2.1 x.2.1) X.hom -
        (B.str.Map _ _).d (n + 1) (n - 1 + 1) (_ • _ + _) =
    ((p - 1).negOnePow • B.str.comp _ ((B.str.Map _ _).d p (p - 1) y.2.1) x.2.2 +
      B.str.comp _ (B.str.comp _ Z.hom (DGFunctor.mapHom F y.1) - B.str.comp _ y.2.1 Y.hom -
        (B.str.Map _ _).d (p + 1) (p - 1 + 1) y.2.2) (DGFunctor.mapHom F x.1)) +
    p.negOnePow • (p.negOnePow • B.str.comp _ y.2.1 (B.str.comp _ Y.hom (DGFunctor.mapHom F x.1) -
      B.str.comp _ x.2.1 X.hom - (B.str.Map _ _).d (q + 1) (q - 1 + 1) x.2.2) +
        B.str.comp _ y.2.2 (DGFunctor.mapHom F ((A.str.Map _ _).d q (q - 1) x.1)))
  have hs : (p - 1).negOnePow = -p.negOnePow := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  rw [Units.smul_def, map_add, map_zsmul, h₁, h₂, DGFunctor.mapHom_comp, ← h₃, h₅, hs,
    Int.negOnePow_succ, DGFunctor.mapHom_d]
  simp only [map_sub, LinearMap.sub_apply, h₄]
  obtain hp | hp := Int.even_or_odd p
  · simp only [Int.negOnePow_even p hp, one_smul, Units.neg_smul, Units.val_one]
    abel
  · simp only [Int.negOnePow_odd p hp, one_smul, neg_smul, Units.neg_smul, neg_neg, Units.val_neg,
      Units.val_one]
    abel

variable (F)

/-- The mapping path category. -/
private def category : DGCategory.{w, w} k (Obj F) where
  Map := complex
  comp {X Y Z p q n} h := LinearMap.mk₂ k (comp h : Hom Y Z p → Hom X Y q → Hom X Z n)
    (comp_add_left h) (comp_smul_left h) (comp_add_right h) (fun r y x => comp_smul_right h r y x)
  one X := ((A.str.one X.fst, B.str.one X.snd, 0) : Hom X X 0)
  leibniz {X Y Z p q n} h y x := by
    refine (complex_d X Z (by lia) (comp h y x)).trans ((d_comp' h y x).trans ?_)
    exact congrArg₂ (fun a b => comp _ a x + p.negOnePow • comp _ y b)
      (complex_d Y Z (by lia) y).symm (complex_d X Y (by lia) x).symm
  comp_one {X Y p} x := by
    refine Prod.ext (A.str.comp_one x.1) (Prod.ext (B.str.comp_one x.2.1) ?_)
    change p.negOnePow • B.str.comp _ x.2.1 0 +
      B.str.comp _ x.2.2 (DGFunctor.mapHom F (A.str.one X.fst)) = x.2.2
    rw [map_zero, smul_zero, zero_add, DGFunctor.mapHom_one, B.str.comp_one]
  one_comp {X Y p} x := by
    refine Prod.ext (A.str.one_comp x.1) (Prod.ext (B.str.one_comp x.2.1) ?_)
    change Int.negOnePow 0 • B.str.comp _ (B.str.one Y.snd) x.2.2 + B.str.comp _ 0 _ = x.2.2
    rw [map_zero, LinearMap.zero_apply, add_zero, Int.negOnePow_zero, one_smul, B.str.one_comp]
  assoc hrq hqp ha hb x y z := comp_assoc hrq hqp ha hb x y z

/-- The projection of the mapping path category to the source. -/
private def fst : (⟨Obj F, category F⟩ : DGCat.{w, w} k) ⟶ A :=
  DGFunctor.ofMapHom (D₁ := category F) Obj.fst (fun x : Hom _ _ _ => x.1) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun {X Y} n m x => by
      by_cases h : m + 1 = n
      · exact congrArg Prod.fst (complex_d X Y h x)
      · rw [(A.str.Map _ _).shape n m h]
        exact congrArg Prod.fst (complex_d_eq_zero X Y h x))
    (fun _ => rfl) (fun _ _ _ => rfl)

/-- The projection of the mapping path category to the target. -/
private def snd : (⟨Obj F, category F⟩ : DGCat.{w, w} k) ⟶ B :=
  DGFunctor.ofMapHom (D₁ := category F) Obj.snd (fun x : Hom _ _ _ => x.2.1) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun {X Y} n m x => by
      by_cases h : m + 1 = n
      · exact congrArg (fun x => x.2.1) (complex_d X Y h x)
      · rw [(B.str.Map _ _).shape n m h]
        exact congrArg (fun x => x.2.1) (complex_d_eq_zero X Y h x))
    (fun _ => rfl) (fun _ _ _ => rfl)

/-- The functor from the source to the mapping path category. -/
private def lift : A ⟶ (⟨Obj F, category F⟩ : DGCat.{w, w} k) :=
  DGFunctor.ofMapHom (D₂ := category F)
    (fun X => ⟨X, DGFunctor.obj F X, B.str.one _, isHomotopyEquivalence_one _⟩)
    (fun u => ((u, DGFunctor.mapHom F u, 0) : Hom _ _ _))
    (fun u v => Prod.ext rfl (Prod.ext (DGFunctor.mapHom_add F u v) (add_zero 0).symm))
    (fun r u => Prod.ext rfl (Prod.ext (DGFunctor.mapHom_smul F r u) (smul_zero r).symm))
    (fun {X Y} n m u => by
      by_cases h : m + 1 = n
      · subst h
        refine Eq.trans ?_ (complex_d _ _ rfl _).symm
        refine Prod.ext rfl (Prod.ext (DGFunctor.mapHom_d F m u) ?_)
        change 0 = B.str.comp _ (B.str.one _) (DGFunctor.mapHom F u) -
          B.str.comp _ (DGFunctor.mapHom F u) (B.str.one _) - (B.str.Map _ _).d _ _ 0
        rw [map_zero, sub_zero, B.str.one_comp, B.str.comp_one, sub_self]
      · refine Eq.trans ?_ (complex_d_eq_zero _ _ h _).symm
        rw [(A.str.Map _ _).shape n m h]
        exact Prod.ext rfl (Prod.ext (DGFunctor.mapHom_zero F) rfl))
    (fun X => Prod.ext rfl (Prod.ext (DGFunctor.mapHom_one F X) rfl))
    (fun {X Y Z p q n} h v u => Prod.ext rfl (Prod.ext (DGFunctor.mapHom_comp F h v u) (by
      change 0 = p.negOnePow • B.str.comp _ (DGFunctor.mapHom F v) 0 +
        B.str.comp _ 0 (DGFunctor.mapHom F u)
      rw [map_zero, smul_zero, map_zero, LinearMap.zero_apply, zero_add])))

variable {F} in
private theorem exists_lift_fst (X Y : Obj F) (n : ℤ) (x : Hom X Y n)
    (hx : d X Y n (n - 1) (by lia) x = 0) (u : (A.str.Map X.fst Y.fst).X (n + 1))
    (hu : (A.str.Map _ _).d (n + 1) n u = x.1) :
    ∃ x' : Hom X Y (n + 1), d X Y (n + 1) n rfl x' = x ∧ x'.1 = u := by
  obtain ⟨_, v₀, w₀⟩ := x
  obtain rfl := hu
  have hv : (B.str.Map _ _).d n (n - 1) v₀ = 0 := congrArg (fun x => x.2.1) hx
  have hw (m : ℤ) (hm : n - 1 + 1 = m) :
      B.str.comp (by lia : 0 + n = m) Y.hom (DGFunctor.mapHom F ((A.str.Map _ _).d (n + 1) n u)) -
        B.str.comp (by lia : n + 0 = m) v₀ X.hom - (B.str.Map _ _).d (n + 1) m w₀ = 0 := by
    subst hm
    exact congrArg (fun x => x.2.2) hx
  have := X.isHomotopyEquivalence.quasiIso_precomp Y.snd
  obtain ⟨v, w, h₁, h₂⟩ := exists_d_eq_of_quasiIso (precomp X.isHomotopyEquivalence.1 Y.snd)
    rfl rfl v₀ ((isCycle_iff (j := n - 1) (by simp) _).2 hv)
    (B.str.comp (zero_add (n + 1)) Y.hom (DGFunctor.mapHom F u) - w₀) (by
      rw [map_sub, d_comp _ (by lia : -1 + (n + 1) = n) (zero_add n), Y.isHomotopyEquivalence.1,
        map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul,
        ← DGFunctor.mapHom_d, precomp_apply, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← sub_eq_zero]
      exact hw n (by lia))
  refine ⟨(u, v, -w), ?_, rfl⟩
  refine Prod.ext rfl (Prod.ext h₁ ?_)
  change B.str.comp _ Y.hom (DGFunctor.mapHom F u) - B.str.comp _ v X.hom -
    (B.str.Map _ _).d _ _ (-w) = w₀
  rw [map_neg, h₂, precomp_apply]
  abel

private theorem isQuasiEquivalence_fst : DGFunctor.IsQuasiEquivalence (fst F) := by
  refine ⟨fun X Y => ((quasiIso_and_surjective_iff (DGFunctor.map (fst F) X Y)).2 ?_).1,
    fun X => ⟨⟨X, DGFunctor.obj F X, B.str.one _, isHomotopyEquivalence_one _⟩, A.str.one X,
      isHomotopyEquivalence_one _⟩⟩
  rintro n _ rfl x hx u hu
  obtain ⟨x', h, h'⟩ := exists_lift_fst X Y n x
    ((complex_d X Y (by lia) x).symm.trans (hx (n - 1))) u hu
  exact ⟨x', (complex_d X Y rfl x').trans h, h'⟩

private theorem isFibration_snd : DGFunctor.IsFibration (snd F) := by
  refine ⟨fun X Y n v => ⟨((0, v, 0) : Hom X Y n), rfl⟩, fun X Y b hb => ?_⟩
  let Y' : Obj F := ⟨X.fst, Y, _, hb.comp X.isHomotopyEquivalence⟩
  let a : Hom X Y' 0 := (A.str.one X.fst, b, 0)
  have ha : IsCycle (K := complex X Y') a := by
    refine (isCycle_iff (j := -1) (by simp) _).2 ((complex_d X Y' (by lia) a).trans ?_)
    refine Prod.ext (A.str.d_one _) (Prod.ext (hb.1 (-1)) ?_)
    change B.str.comp _ (B.str.comp _ b X.hom) (DGFunctor.mapHom F (A.str.one X.fst)) -
      B.str.comp _ b X.hom - (B.str.Map _ _).d _ _ 0 = 0
    rw [DGFunctor.mapHom_one, map_zero, sub_zero]
    exact sub_eq_zero.2 (B.str.comp_one _)
  exact ⟨Y', a, DGFunctor.isHomotopyEquivalence_of_mapHom (fst F) (isQuasiEquivalence_fst F).1 ha
    (isHomotopyEquivalence_one X.fst), rfl⟩

end MappingPath

open MappingPath in
/-- A differential graded functor with the left lifting property with respect to all fibrations is
a quasi-equivalence. -/
theorem llp_fibrations_le_quasiEquivalences (k : Type u) [CommRing k] :
    (fibrations.{w, w} k).llp ≤ quasiEquivalences.{w, w} k := by
  intro A B F hF
  have := hF (snd F) (isFibration_snd F)
  have sq : CommSq (lift F) F (snd F) (𝟙 B) := ⟨rfl⟩
  have hs : F ≫ sq.lift = lift F := sq.fac_left
  have hs' : sq.lift ≫ snd F = 𝟙 B := sq.fac_right
  have hl : DGFunctor.IsQuasiEquivalence (lift F) :=
    (isQuasiEquivalence_fst F).of_comp_right (F := lift F) (G := fst F)
      ⟨fun X Y => inferInstanceAs (QuasiIso (𝟙 (A.str.Map X Y))),
        fun X => ⟨X, A.str.one X, isHomotopyEquivalence_one X⟩⟩
  refine ⟨fun X Y => (quasiIso_iff_isBoundary _).2 ⟨fun n u hu hb => ?_, fun n v hv => ?_⟩,
    fun Y => ?_⟩
  · refine ((quasiIso_iff_isBoundary _).1 (hl.1 X Y)).1 n u hu ?_
    have h : IsBoundary (DGFunctor.mapHom (F ≫ sq.lift) u) :=
      DGFunctor.isBoundary_mapHom sq.lift (f := DGFunctor.mapHom F u) hb
    rw [hs] at h
    exact h
  · have key (X₁ Y₁ : Obj F) (hX : DGFunctor.obj sq.lift (DGFunctor.obj F X) = X₁)
        (hY : DGFunctor.obj sq.lift (DGFunctor.obj F Y) = Y₁) :
        ∃ z : ((MappingPath.category F).Map X₁ Y₁).X n, IsCycle z ∧
          (⟨_, _, DGFunctor.mapHom (snd F) z⟩ : B.Arrow n) = ⟨_, _, v⟩ := by
      subst hX hY
      exact ⟨DGFunctor.mapHom sq.lift v, DGFunctor.isCycle_mapHom _ hv,
        congrArg (fun G => Arrow.map G ⟨_, _, v⟩) hs'⟩
    obtain ⟨z, hz, h⟩ := key (DGFunctor.obj (lift F) X) (DGFunctor.obj (lift F) Y)
      (congrArg (fun G => DGFunctor.obj G X) hs) (congrArg (fun G => DGFunctor.obj G Y) hs)
    obtain rfl := Arrow.mk_injective h
    obtain ⟨u, hu, hb⟩ := ((quasiIso_iff_isBoundary _).1 (hl.1 X Y)).2 n z hz
    have := DGFunctor.isBoundary_mapHom (snd F) hb
    rw [DGFunctor.mapHom_sub] at this
    exact ⟨u, hu, this⟩
  · have key (Y' : B.carrier) (h : DGFunctor.obj (snd F) (DGFunctor.obj sq.lift Y) = Y') :
        ∃ (X : A.carrier) (f : (B.str.Map (DGFunctor.obj F X) Y').X 0),
          IsHomotopyEquivalence f := by
      subst h
      exact ⟨_, _, (DGFunctor.obj sq.lift Y : Obj F).isHomotopyEquivalence⟩
    exact key Y (congrArg (fun G => DGFunctor.obj G Y) hs')

end HigherAlgebra.DGCat
