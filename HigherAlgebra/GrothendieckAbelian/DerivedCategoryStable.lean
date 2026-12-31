module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.Homology.MappingCone
public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.Homology.MappingConeHomology

/-!
# Stability of the derived ∞-category of a Grothendieck abelian category

Let `A` be an abelian category. We consider the property of chain complexes `M` in `A` that the
map `M ⟶ 0` has the right lifting property with respect to all monomorphisms that are
quasi-isomorphisms. When `A` is a Grothendieck abelian category, these are the fibrant objects of
the injective model structure on chain complexes, and their differential graded nerve is the
derived ∞-category `D(A)` (Higher Algebra, Definition 1.3.5.8).

We prove Proposition 1.3.5.9: this differential graded nerve is a stable ∞-category. By the general
criterion `quasicategory_and_isStable_of_isMappingCone`, it suffices to show that fibrancy holds
for a zero complex and is closed under mapping cones and desuspensions.
* A zero complex trivially has the right lifting property.
* Shifting by `±1` is an autoequivalence preserving monomorphisms and quasi-isomorphisms, hence
  preserving fibrancy in both directions.
* If `K` is a mapping cone of `f : M ⟶ N` between fibrant complexes, then for any monic
  quasi-isomorphism `u : X ⟶ Y` and chain map `g : X ⟶ K`, we first extend the `M[1]`-component of
  `g` to `h₂ : Y ⟶ M[1]` using fibrancy of `M[1]`, and then solve for the `N`-component by
  extending a map `C(u) ⟶ N[1]` along the monic quasi-isomorphism `C(u) ⟶ C(𝟙 Y)` using fibrancy
  of `N[1]`.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.DGCategory
open scoped ZeroObject

universe v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A]

private lemma rlp_zero_iff {M : ChainComplex A ℤ} :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0) ↔
    ∀ {X Y : ChainComplex A ℤ} (i : X ⟶ Y) [Mono i] [QuasiIso i] (f : X ⟶ M),
      ∃ g : Y ⟶ M, i ≫ g = f := by
  constructor
  · intro h X Y i _ _ f
    have : HasLiftingProperty i (0 : M ⟶ 0) := h i ⟨‹Mono i›, ‹QuasiIso i›⟩
    have sq : CommSq f i (0 : M ⟶ 0) 0 := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h X Y i ⟨hi, hi'⟩
    have : Mono i := hi
    have : QuasiIso i := hi'
    refine ⟨fun {f _} _ => ?_⟩
    obtain ⟨g, hg⟩ := h i f
    exact ⟨⟨{ l := g, fac_left := hg, fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩

private lemma rlp_of_iso {M N : ChainComplex A ℤ} (e : M ≅ N)
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : N ⟶ 0) := by
  rw [rlp_zero_iff] at hM ⊢
  intro X Y i _ _ f
  obtain ⟨g, hg⟩ := hM i (f ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private abbrev shiftUp (K : ChainComplex A ℤ) : ChainComplex A ℤ where
  X n := K.X (n - 1)
  d m n := -K.d (m - 1) (n - 1)
  shape m n h := by
    rw [K.shape (m - 1) (n - 1) (by simp only [ComplexShape.down_Rel] at h ⊢; lia), neg_zero]
  d_comp_d' m n p _ _ := by simp

private abbrev shiftUpMap {K L : ChainComplex A ℤ} (f : K ⟶ L) : shiftUp K ⟶ shiftUp L where
  f n := f.f (n - 1)
  comm' m n _ := by simp [f.comm]

private abbrev shiftDown (K : ChainComplex A ℤ) : ChainComplex A ℤ where
  X n := K.X (n + 1)
  d m n := -K.d (m + 1) (n + 1)
  shape m n h := by
    rw [K.shape (m + 1) (n + 1) (by simp only [ComplexShape.down_Rel] at h ⊢; lia), neg_zero]
  d_comp_d' m n p _ _ := by simp

private abbrev shiftDownMap {K L : ChainComplex A ℤ} (f : K ⟶ L) :
    shiftDown K ⟶ shiftDown L where
  f n := f.f (n + 1)
  comm' m n _ := by simp [f.comm]

private lemma mono_shiftUpMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [Mono f] :
    Mono (shiftUpMap f) :=
  HomologicalComplex.mono_of_mono_f _ fun n => inferInstanceAs (Mono (f.f (n - 1)))

private lemma mono_shiftDownMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [Mono f] :
    Mono (shiftDownMap f) :=
  HomologicalComplex.mono_of_mono_f _ fun n => inferInstanceAs (Mono (f.f (n + 1)))

private abbrev negIso (X : A) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by simp
  inv_hom_id := by simp

private lemma quasiIso_shiftUpMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [hf : QuasiIso f] :
    QuasiIso (shiftUpMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' (shiftUpMap f) (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  have hfn : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 - 1) (n - 1)
        (n - 1 - 1)).map f) := by
    rw [← quasiIsoAt_iff' f (n + 1 - 1) (n - 1) (n - 1 - 1) (by simp) (by simp)]
    exact hf.quasiIsoAt (n - 1)
  let e (M : ChainComplex A ℤ) :
      (shiftUp M).sc' (n + 1) n (n - 1) ≅ M.sc' (n + 1 - 1) (n - 1) (n - 1 - 1) :=
    ShortComplex.isoMk (Iso.refl _) (negIso _) (Iso.refl _)
      (by simp [Preadditive.comp_neg])
      (by simp [Preadditive.neg_comp])
  have hcomm :
      (HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1) n (n - 1)).map (shiftUpMap f) ≫
        (e L).hom =
      (e K).hom ≫
        (HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 - 1) (n - 1)
          (n - 1 - 1)).map f := by
    ext <;> dsimp [e, ShortComplex.isoMk] <;>
      simp [Preadditive.comp_neg, Preadditive.neg_comp]
  have : IsIso (ShortComplex.homologyMap (e K).hom) :=
    ((ShortComplex.homologyFunctor A).mapIso (e K)).isIso_hom
  have : IsIso (ShortComplex.homologyMap (e L).hom) :=
    ((ShortComplex.homologyFunctor A).mapIso (e L)).isIso_hom
  have : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 - 1) (n - 1)
        (n - 1 - 1)).map f)) :=
    (ShortComplex.quasiIso_iff _).1 hfn
  have : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1) n (n - 1)).map
        (shiftUpMap f)) ≫ ShortComplex.homologyMap (e L).hom) := by
    rw [← ShortComplex.homologyMap_comp, hcomm, ShortComplex.homologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (ShortComplex.homologyMap (e L).hom)

private lemma quasiIso_shiftDownMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [hf : QuasiIso f] :
    QuasiIso (shiftDownMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' (shiftDownMap f) (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  have hfn : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 + 1) (n + 1)
        (n - 1 + 1)).map f) := by
    rw [← quasiIsoAt_iff' f (n + 1 + 1) (n + 1) (n - 1 + 1) (by simp) (by simp)]
    exact hf.quasiIsoAt (n + 1)
  let e (M : ChainComplex A ℤ) :
      (shiftDown M).sc' (n + 1) n (n - 1) ≅ M.sc' (n + 1 + 1) (n + 1) (n - 1 + 1) :=
    ShortComplex.isoMk (Iso.refl _) (negIso _) (Iso.refl _)
      (by simp [Preadditive.comp_neg])
      (by simp [Preadditive.neg_comp])
  have hcomm :
      (HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1) n (n - 1)).map
          (shiftDownMap f) ≫ (e L).hom =
      (e K).hom ≫
        (HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 + 1) (n + 1)
          (n - 1 + 1)).map f := by
    ext <;> dsimp [e, ShortComplex.isoMk] <;>
      simp [Preadditive.comp_neg, Preadditive.neg_comp]
  have : IsIso (ShortComplex.homologyMap (e K).hom) :=
    ((ShortComplex.homologyFunctor A).mapIso (e K)).isIso_hom
  have : IsIso (ShortComplex.homologyMap (e L).hom) :=
    ((ShortComplex.homologyFunctor A).mapIso (e L)).isIso_hom
  have : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1 + 1) (n + 1)
        (n - 1 + 1)).map f)) :=
    (ShortComplex.quasiIso_iff _).1 hfn
  have : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' A (.down ℤ) (n + 1) n (n - 1)).map
        (shiftDownMap f)) ≫ ShortComplex.homologyMap (e L).hom) := by
    rw [← ShortComplex.homologyMap_comp, hcomm, ShortComplex.homologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (ShortComplex.homologyMap (e L).hom)

private def shiftDownUpIso (K : ChainComplex A ℤ) : shiftDown (shiftUp K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => K.XIsoOfEq (add_sub_cancel_right n 1))
    (fun m n _ => by
      dsimp only
      rw [neg_neg]
      have aux (a b : ℤ) (ha : a = m) (hb : b = n) :
          (K.XIsoOfEq ha).hom ≫ K.d m n = K.d a b ≫ (K.XIsoOfEq hb).hom := by
        subst ha hb
        simp
      exact aux _ _ (add_sub_cancel_right m 1) (add_sub_cancel_right n 1))

private def shiftUpDownIso (K : ChainComplex A ℤ) : shiftUp (shiftDown K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => K.XIsoOfEq (sub_add_cancel n 1))
    (fun m n _ => by
      dsimp only
      rw [neg_neg]
      have aux (a b : ℤ) (ha : a = m) (hb : b = n) :
          (K.XIsoOfEq ha).hom ≫ K.d m n = K.d a b ≫ (K.XIsoOfEq hb).hom := by
        subst ha hb
        simp
      exact aux _ _ (sub_add_cancel m 1) (sub_add_cancel n 1))

private lemma rlp_shiftUp {M : ChainComplex A ℤ}
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : shiftUp M ⟶ 0) := by
  rw [rlp_zero_iff] at hM ⊢
  intro X Y i _ _ f
  have := mono_shiftDownMap i
  have := quasiIso_shiftDownMap i
  obtain ⟨g, hg⟩ := hM (shiftDownMap i) (shiftDownMap f ≫ (shiftDownUpIso M).hom)
  refine ⟨(shiftUpDownIso Y).inv ≫ shiftUpMap g, ?_⟩
  ext n
  have aux (k : ℤ) (hk : k = n) (v : Y.X k ⟶ M.X (n - 1))
      (hgn : i.f k ≫ v = f.f k ≫ (M.XIsoOfEq (by lia : k - 1 = n - 1)).hom) :
      i.f n ≫ (Y.XIsoOfEq hk).inv ≫ v = f.f n := by
    subst hk
    simpa using hgn
  exact aux (n - 1 + 1) (sub_add_cancel n 1) (g.f (n - 1)) (HomologicalComplex.congr_hom hg (n - 1))

private lemma rlp_of_shiftUp {M : ChainComplex A ℤ}
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : shiftUp M ⟶ 0)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0) := by
  rw [rlp_zero_iff] at hM ⊢
  intro X Y i _ _ f
  have := mono_shiftUpMap i
  have := quasiIso_shiftUpMap i
  obtain ⟨g, hg⟩ := hM (shiftUpMap i) (shiftUpMap f)
  refine ⟨(shiftDownUpIso Y).inv ≫ shiftDownMap g ≫ (shiftDownUpIso M).hom, ?_⟩
  ext n
  have aux (k : ℤ) (hk : k = n) (v : Y.X k ⟶ M.X k) (hgn : i.f k ≫ v = f.f k) :
      i.f n ≫ (Y.XIsoOfEq hk).inv ≫ v ≫ (M.XIsoOfEq hk).hom = f.f n := by
    subst hk
    simpa using hgn
  exact aux (n + 1 - 1) (add_sub_cancel_right n 1) (g.f (n + 1))
    (HomologicalComplex.congr_hom hg (n + 1))

private lemma isZero_homology_of_isMappingCone_of_quasiIso {X Y K : ChainComplex A ℤ}
    {u : X ⟶ Y} {iu : Y ⟶ K} {ju : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}
    (hu : IsMappingCone u iu ju) [QuasiIso u] (n : ℤ) : IsZero (K.homology n) := by
  obtain ⟨w, δ, _, w'', _, e₂, _⟩ := hu.exists_homology_exact
  have : IsIso (HomologicalComplex.homologyMap u n) :=
    (quasiIsoAt_iff_isIso_homologyMap u n).1 inferInstance
  have : IsIso (HomologicalComplex.homologyMap u (n - 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap u (n - 1)).1 inferInstance
  have hi0 : HomologicalComplex.homologyMap iu n = 0 :=
    (cancel_epi (HomologicalComplex.homologyMap u n)).1 (by rw [w n, comp_zero])
  have hδ0 : δ n = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap u (n - 1))).1 (by rw [w'' n, zero_comp])
  exact (e₂ n).isZero_of_both_zeros hi0 hδ0

/-- If `K` is a mapping cone of the zero map from `Z` to a zero complex `O`, and `K ⟶ 0` has the
right lifting property for all monomorphisms that are quasi-isomorphisms, then so does `Z ⟶ 0`. -/
theorem rlp_of_isMappingCone_zero {Z O K : ChainComplex A ℤ} {i : O ⟶ K}
    {j : ∀ n : ℤ, Z.X (n - 1) ⟶ K.X n} (h : IsMappingCone (0 : Z ⟶ O) i j) (hO : IsZero O)
    (hK : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : K ⟶ 0)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : Z ⟶ 0) := by
  let hom : shiftUp Z ⟶ K :=
    { f := j
      comm' := fun m n hmn => by
        obtain rfl : n = m - 1 := by simp only [ComplexShape.down_Rel] at hmn; lia
        rw [(h m).2]
        simp }
  obtain ⟨inv, -, hinv_j⟩ :=
    h.exists_desc (0 : O ⟶ shiftUp Z) (fun n => 𝟙 (Z.X (n - 1))) (fun n => by simp)
  let e : shiftUp Z ≅ K :=
    { hom := hom
      inv := inv
      hom_inv_id := HomologicalComplex.hom_ext _ _ fun n => hinv_j n
      inv_hom_id := h.hom_ext (hO.eq_of_src _ _) fun n => by
        change j n ≫ inv.f n ≫ j n = j n ≫ 𝟙 _
        rw [← Category.assoc, hinv_j n, Category.id_comp, Category.comp_id] }
  exact rlp_of_shiftUp (rlp_of_iso e.symm hK)

/-- If `K` is a mapping cone of a map `f : M ⟶ N` between complexes whose maps to zero have the
right lifting property for all monomorphisms that are quasi-isomorphisms, then `K ⟶ 0` also has
this lifting property. -/
theorem rlp_of_isMappingCone {M N K : ChainComplex A ℤ} {f : M ⟶ N} {i : N ⟶ K}
    {j : ∀ n : ℤ, M.X (n - 1) ⟶ K.X n} (h : IsMappingCone f i j)
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0))
    (hN : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : N ⟶ 0)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : K ⟶ 0) := by
  let p₁ (n : ℤ) : K.X n ⟶ N.X n := (h n).1.some.desc (BinaryCofan.mk (𝟙 _) 0)
  have hi_p₁ (n : ℤ) : i.f n ≫ p₁ n = 𝟙 _ := (h n).1.some.fac _ ⟨.left⟩
  have hj_p₁ (n : ℤ) : j n ≫ p₁ n = 0 := (h n).1.some.fac _ ⟨.right⟩
  obtain ⟨p₂, hi_p₂, hj_p₂⟩ :=
    h.exists_desc (0 : N ⟶ shiftUp M) (fun n => 𝟙 (M.X (n - 1))) (fun n => by simp)
  have hi_p₂_f (n : ℤ) : i.f n ≫ p₂.f n = 0 := HomologicalComplex.congr_hom hi_p₂ n
  have p_total (n : ℤ) : p₁ n ≫ i.f n + p₂.f n ≫ j n = 𝟙 (K.X n) := by
    refine h.hom_ext_f ?_ ?_
    · rw [Preadditive.comp_add, ← Category.assoc, hi_p₁, Category.id_comp, ← Category.assoc,
        hi_p₂_f, zero_comp, add_zero, Category.comp_id]
    · rw [Preadditive.comp_add, ← Category.assoc, hj_p₁, zero_comp, zero_add, ← Category.assoc,
        hj_p₂, Category.id_comp, Category.comp_id]
  have d_p₁ (n : ℤ) :
      K.d n (n - 1) ≫ p₁ (n - 1) = p₁ n ≫ N.d n (n - 1) + p₂.f n ≫ f.f (n - 1) := by
    refine h.hom_ext_f ?_ ?_
    · rw [← Category.assoc, i.comm, Category.assoc, hi_p₁, Category.comp_id,
        Preadditive.comp_add, ← Category.assoc, hi_p₁, Category.id_comp, ← Category.assoc,
        hi_p₂_f, zero_comp, add_zero]
    · rw [← Category.assoc, (h n).2, Preadditive.sub_comp, Category.assoc, hi_p₁, Category.comp_id,
        Category.assoc, hj_p₁, comp_zero, sub_zero, Preadditive.comp_add, ← Category.assoc, hj_p₁,
        zero_comp, zero_add, ← Category.assoc, hj_p₂, Category.id_comp]
  rw [rlp_zero_iff]
  intro X Y u _ _ g
  obtain ⟨h₂, hh₂⟩ := (rlp_zero_iff.1 (rlp_shiftUp hM)) u (g ≫ p₂)
  obtain ⟨Cu, iu, ju, hu⟩ := exists_isMappingCone u
  obtain ⟨CY, iY, jY, hY⟩ := exists_isMappingCone (𝟙 Y)
  obtain ⟨ψ, hi_ψ, hj_ψ⟩ := hu.exists_desc iY (fun n => u.f (n - 1) ≫ jY n) fun n => by
    rw [Category.assoc, (hY n).2, Preadditive.comp_sub, HomologicalComplex.id_f, Category.id_comp,
      ← u.comm_assoc]
  have hψ_mono : Mono ψ := by
    refine HomologicalComplex.mono_of_mono_f ψ fun n => ⟨fun {T} α β hαβ => ?_⟩
    let r₁ : Cu.X n ⟶ Y.X n := (hu n).1.some.desc (BinaryCofan.mk (𝟙 _) 0)
    let r₂ : Cu.X n ⟶ X.X (n - 1) := (hu n).1.some.desc (BinaryCofan.mk 0 (𝟙 _))
    let q₁ : CY.X n ⟶ Y.X n := (hY n).1.some.desc (BinaryCofan.mk (𝟙 _) 0)
    let q₂ : CY.X n ⟶ Y.X (n - 1) := (hY n).1.some.desc (BinaryCofan.mk 0 (𝟙 _))
    have hir₁ : iu.f n ≫ r₁ = 𝟙 _ := (hu n).1.some.fac _ ⟨.left⟩
    have hjr₁ : ju n ≫ r₁ = 0 := (hu n).1.some.fac _ ⟨.right⟩
    have hir₂ : iu.f n ≫ r₂ = 0 := (hu n).1.some.fac _ ⟨.left⟩
    have hjr₂ : ju n ≫ r₂ = 𝟙 _ := (hu n).1.some.fac _ ⟨.right⟩
    have hiq₁ : iY.f n ≫ q₁ = 𝟙 _ := (hY n).1.some.fac _ ⟨.left⟩
    have hjq₁ : jY n ≫ q₁ = 0 := (hY n).1.some.fac _ ⟨.right⟩
    have hiq₂ : iY.f n ≫ q₂ = 0 := (hY n).1.some.fac _ ⟨.left⟩
    have hjq₂ : jY n ≫ q₂ = 𝟙 _ := (hY n).1.some.fac _ ⟨.right⟩
    have hr_total : r₁ ≫ iu.f n + r₂ ≫ ju n = 𝟙 _ := by
      refine hu.hom_ext_f ?_ ?_
      · rw [Preadditive.comp_add, ← Category.assoc, hir₁, Category.id_comp, ← Category.assoc,
          hir₂, zero_comp, add_zero, Category.comp_id]
      · rw [Preadditive.comp_add, ← Category.assoc, hjr₁, zero_comp, zero_add, ← Category.assoc,
          hjr₂, Category.id_comp, Category.comp_id]
    have hψq₁ : ψ.f n ≫ q₁ = r₁ := by
      refine hu.hom_ext_f ?_ ?_
      · rw [← Category.assoc, ← HomologicalComplex.comp_f, hi_ψ, hiq₁, hir₁]
      · rw [← Category.assoc, hj_ψ, Category.assoc, hjq₁, comp_zero, hjr₁]
    have hψq₂ : ψ.f n ≫ q₂ = r₂ ≫ u.f (n - 1) := by
      refine hu.hom_ext_f ?_ ?_
      · rw [← Category.assoc, ← HomologicalComplex.comp_f, hi_ψ, hiq₂, ← Category.assoc, hir₂,
          zero_comp]
      · rw [← Category.assoc, hj_ψ, Category.assoc, hjq₂, Category.comp_id, ← Category.assoc, hjr₂,
          Category.id_comp]
    have h₁ : α ≫ r₁ = β ≫ r₁ := by
      simpa [Category.assoc, hψq₁] using hαβ =≫ q₁
    have h₂ : α ≫ r₂ = β ≫ r₂ := by
      refine (cancel_mono (u.f (n - 1))).1 ?_
      simpa [Category.assoc, hψq₂] using hαβ =≫ q₂
    calc α = α ≫ (r₁ ≫ iu.f n + r₂ ≫ ju n) := by rw [hr_total, Category.comp_id]
      _ = (α ≫ r₁) ≫ iu.f n + (α ≫ r₂) ≫ ju n := by simp [Preadditive.comp_add]
      _ = (β ≫ r₁) ≫ iu.f n + (β ≫ r₂) ≫ ju n := by rw [h₁, h₂]
      _ = β ≫ (r₁ ≫ iu.f n + r₂ ≫ ju n) := by simp [Preadditive.comp_add]
      _ = β := by rw [hr_total, Category.comp_id]
  have hψ_qi : QuasiIso ψ := (quasiIso_iff ψ).2 fun n =>
    (quasiIsoAt_iff_isIso_homologyMap ψ n).2
      ⟨⟨0, (isZero_homology_of_isMappingCone_of_quasiIso hu n).eq_of_src _ _,
        (isZero_homology_of_isMappingCone_of_quasiIso hY n).eq_of_src _ _⟩⟩
  obtain ⟨θ, hi_θ, hj_θ⟩ := hu.exists_desc (h₂ ≫ shiftUpMap f)
      (fun n => g.f (n - 1) ≫ p₁ (n - 1)) fun n => by
    have hcomm := g.comm (n - 1) (n - 1 - 1) =≫ p₁ (n - 1 - 1)
    rw [Category.assoc, Category.assoc, d_p₁ (n - 1), Preadditive.comp_add] at hcomm
    have hu₂ : u.f (n - 1) ≫ h₂.f (n - 1) = g.f (n - 1) ≫ p₂.f (n - 1) := by
      rw [← HomologicalComplex.comp_f, hh₂, HomologicalComplex.comp_f]
    change (g.f (n - 1) ≫ p₁ (n - 1)) ≫ (-N.d (n - 1) (n - 1 - 1)) =
      u.f (n - 1) ≫ (h₂.f (n - 1) ≫ f.f (n - 1 - 1)) -
        X.d (n - 1) (n - 1 - 1) ≫ g.f (n - 1 - 1) ≫ p₁ (n - 1 - 1)
    rw [← Category.assoc (u.f (n - 1)), hu₂, Preadditive.comp_neg, Category.assoc, Category.assoc,
      ← hcomm]
    abel
  obtain ⟨Φ, hΦ⟩ := (rlp_zero_iff.1 (rlp_shiftUp hN)) ψ θ
  have hiY_Φ : iY ≫ Φ = h₂ ≫ shiftUpMap f := by
    rw [← hi_ψ, Category.assoc, hΦ, hi_θ]
  let h₁ (m : ℤ) : Y.X m ⟶ N.X m :=
    (Y.XIsoOfEq (add_sub_cancel_right m 1).symm).hom ≫ jY (m + 1) ≫ Φ.f (m + 1) ≫
      (N.XIsoOfEq (add_sub_cancel_right m 1)).hom
  have h₁_sub (n : ℤ) : h₁ (n - 1) = jY n ≫ Φ.f n := by
    have aux (k : ℤ) (hk : k = n) (e₁ : n - 1 = k - 1) (e₂ : k - 1 = n - 1) :
        (Y.XIsoOfEq e₁).hom ≫ jY k ≫ Φ.f k ≫ (N.XIsoOfEq e₂).hom = jY n ≫ Φ.f n := by
      subst hk
      simp
    exact aux (n - 1 + 1) (sub_add_cancel n 1) _ _
  have hh₁_u_sub (n : ℤ) : u.f (n - 1) ≫ h₁ (n - 1) = g.f (n - 1) ≫ p₁ (n - 1) := by
    rw [h₁_sub n, ← Category.assoc, ← hj_ψ, Category.assoc, ← HomologicalComplex.comp_f, hΦ, hj_θ]
  have hh₁_u (m : ℤ) : u.f m ≫ h₁ m = g.f m ≫ p₁ m := by
    have := hh₁_u_sub (m + 1)
    rwa [add_sub_cancel_right m 1] at this
  have hh₁_d_sub (n : ℤ) :
      h₁ (n - 1) ≫ N.d (n - 1) (n - 1 - 1) + h₂.f (n - 1) ≫ f.f (n - 1 - 1) =
        Y.d (n - 1) (n - 1 - 1) ≫ h₁ (n - 1 - 1) := by
    rw [h₁_sub n, h₁_sub (n - 1)]
    have hΦn := jY n ≫= Φ.comm n (n - 1)
    rw [← Category.assoc (jY n) (CY.d n (n - 1)), (hY n).2, Preadditive.sub_comp,
      HomologicalComplex.id_f, Category.id_comp, ← HomologicalComplex.comp_f, hiY_Φ,
      HomologicalComplex.comp_f, Category.assoc] at hΦn
    change jY n ≫ Φ.f n ≫ (-N.d (n - 1) (n - 1 - 1)) =
      h₂.f (n - 1) ≫ f.f (n - 1 - 1) - Y.d (n - 1) (n - 1 - 1) ≫ jY (n - 1) ≫ Φ.f (n - 1) at hΦn
    rw [Preadditive.comp_neg, Preadditive.comp_neg] at hΦn
    rw [Category.assoc]
    exact add_eq_of_eq_sub ((neg_neg _).symm.trans ((congrArg Neg.neg hΦn).trans (neg_sub _ _)))
  have hh₁_d (m : ℤ) :
      h₁ m ≫ N.d m (m - 1) + h₂.f m ≫ f.f (m - 1) = Y.d m (m - 1) ≫ h₁ (m - 1) := by
    have := hh₁_d_sub (m + 1)
    rwa [add_sub_cancel_right m 1] at this
  refine ⟨{ f := fun m => h₁ m ≫ i.f m + h₂.f m ≫ j m, comm' := ?_ }, ?_⟩
  · intro m k hmk
    obtain rfl : k = m - 1 := by simp only [ComplexShape.down_Rel] at hmk; lia
    have hh₂m : h₂.f m ≫ (-M.d (m - 1) (m - 1 - 1)) = Y.d m (m - 1) ≫ h₂.f (m - 1) :=
      h₂.comm m (m - 1)
    rw [Preadditive.add_comp, Category.assoc (h₁ m), i.comm, Category.assoc (h₂.f m), (h m).2,
      Preadditive.comp_sub, ← Category.assoc (h₁ m), ← Category.assoc (h₂.f m),
      ← Category.assoc (h₂.f m), ← add_sub_assoc, ← Preadditive.add_comp, hh₁_d m,
      sub_eq_add_neg ((Y.d m (m - 1) ≫ h₁ (m - 1)) ≫ i.f (m - 1)),
      ← Preadditive.neg_comp, ← Preadditive.comp_neg, hh₂m,
      Category.assoc (Y.d m (m - 1)) (h₁ (m - 1)),
      Category.assoc (Y.d m (m - 1)) (h₂.f (m - 1)), ← Preadditive.comp_add]
  · ext m
    change u.f m ≫ (h₁ m ≫ i.f m + h₂.f m ≫ j m) = g.f m
    rw [Preadditive.comp_add, ← Category.assoc, hh₁_u m, ← Category.assoc,
      ← HomologicalComplex.comp_f u h₂, hh₂, HomologicalComplex.comp_f, Category.assoc,
      Category.assoc, ← Preadditive.comp_add, p_total m, Category.comp_id]

/-- Higher Algebra, Proposition 1.3.5.9 (generalized to any abelian category). The differential
graded nerve of the chain complexes `M` such that `M ⟶ 0` has the right lifting property for all
monomorphisms that are quasi-isomorphisms is a stable quasicategory. -/
theorem quasicategory_and_isStable_of_fibrant
    (N : (fullChainComplexDGCategory (fun M : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : M ⟶ 0))).NerveModel) :
    N.toSSet.Quasicategory ∧ Stable.IsStable N.toSSet := by
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  refine quasicategory_and_isStable_of_isMappingCone _ ?_
    (fun h hX hY => rlp_of_isMappingCone h hX hY)
    (fun h hO hK => rlp_of_isMappingCone_zero h hO hK) N
  refine ⟨0, isZero_zero _, rlp_zero_iff.2 fun i _ _ _ => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩⟩

end HigherAlgebra.GrothendieckAbelian
