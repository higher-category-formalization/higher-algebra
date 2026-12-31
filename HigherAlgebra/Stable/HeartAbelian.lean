module

public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
public import Mathlib.CategoryTheory.Abelian.Basic
import HigherAlgebra.Additive.AbelianFullSubcategory
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationSequence
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# The heart of a t-structure is abelian

Let `P` and `Q` be the two halves `C≥0` and `C≤0` of a t-structure on a stable quasicategory `C`,
and let `f : x ⟶ y` be an edge between objects of the heart. Let `a` be the fiber and `z` the
cofiber of `f`. Then `a` is in `C≤0` and `z` is in `C≥0`. So the truncations of `a` to `C≥0` and of
`z` to `C≤0` are in the heart, and they are the kernel and the cokernel of `f`.

If `f` is a monomorphism in the homotopy category of the heart, then its kernel is zero. So `a` is
in degrees `≤ -1`, and `z` is in the heart. Then `f` is the kernel of `y ⟶ z`. In the same way an
epimorphism is the cokernel of a map from its fiber. Hence the homotopy category of the heart is
abelian. We also obtain that `f` is a monomorphism if and only if its cofiber is in `C≤0`, and an
epimorphism if and only if its fiber is in `C≥0`.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Pointed
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

namespace IsTStructure

variable {a x y z : C _⦋0⦌}

private theorem right_iff_of_isSuspension (hC : IsStable C) (h : IsTStructure P Q)
    (hs : IsSuspension x y) : Q (mk y) ↔ shift Q (-1) (mk x) := by
  rw [← hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.2.1 _), shift_shift hC h.2.1,
    neg_add_cancel, shift_zero hC h.2.1]

/-- The fiber of a map between objects of `C≤0` is in `C≤0`. -/
theorem right_fiber (hC : IsStable C) (h : IsTStructure P Q) {f : Edge a x} {g : Edge x y}
    (hfg : HasFiberSequence f g) (hx : Q (mk x)) (hy : Q (mk y)) : Q (mk a) :=
  (h.isTruncationPair_right hC).right_of_hasFiberSequence_left hC hfg hx hy

/-- The cofiber of a map between objects of `C≥0` is in `C≥0`. -/
theorem left_cofiber (hC : IsStable C) (h : IsTStructure P Q) {f : Edge x y} {g : Edge y z}
    (hfg : HasFiberSequence f g) (hx : P (mk x)) (hy : P (mk y)) : P (mk z) := by
  have hp := h.isTruncationPair_left hC
  obtain ⟨c, k, hk, hc⟩ := hfg.exists_rotate hC
  exact hp.left_of_hasFiberSequence hC hk hy (hp.left_of_isSuspension hc hx)

/-- The truncation of an object of `C≤0` to `C≥0` is in the heart. -/
private theorem exists_heart_fiberSequence_right (hC : IsStable C) (h : IsTStructure P Q)
    (ha : Q (mk a)) : ∃ (k b : C _⦋0⦌) (i : Edge k a) (j : Edge a b), HasFiberSequence i j ∧
      (P ⊓ Q) (mk k) ∧ shift Q (-1) (mk b) := by
  obtain ⟨k, b, i, j, hij, hk, hb⟩ := (h.isTruncationPair_left hC).exists_hasFiberSequence a
  exact ⟨k, b, i, j, hij, ⟨hk, h.right_fiber hC hij ha (h.2.2.2.1.2 _ hb)⟩, hb⟩

/-- The truncation of an object of `C≥0` to `C≤0` is in the heart. -/
private theorem exists_heart_fiberSequence_left (hC : IsStable C) (h : IsTStructure P Q)
    (hz : P (mk z)) : ∃ (t c : C _⦋0⦌) (i : Edge t z) (j : Edge z c), HasFiberSequence i j ∧
      shift P 1 (mk t) ∧ (P ⊓ Q) (mk c) := by
  obtain ⟨t, c, i, j, hij, ht, hc⟩ := (h.isTruncationPair_right hC).exists_hasFiberSequence z
  exact ⟨t, c, i, j, hij, ht, h.left_cofiber hC hij (h.2.2.2.1.1 _ ht) hz, hc⟩

section Preadditive

variable [Preadditive C.HomotopyCategory]

/-- Let `a ⟶ x ⟶ y` be a fiber sequence with `y` in `C≤0`. A map from an object of `C≥0` to `a` is
zero if its composite with `a ⟶ x` is zero. -/
private theorem eq_zero_of_left (hC : IsStable C) (h : IsTStructure P Q) {f : Edge a x}
    {g : Edge x y} (hfg : HasFiberSequence f g) (hy : Q (mk y)) {w : C _⦋0⦌} (hw : P (mk w))
    {φ : mk w ⟶ mk a} (hφ : φ ≫ homMk f = 0) : φ = 0 :=
  hfg.eq_zero_of_comp_homMk_eq_zero hC (fun _ hd => (h.isTruncationPair_left hC).subsingleton_hom hw
    ((h.right_iff_of_isSuspension hC hd).1 hy)) hφ

/-- Let `x ⟶ y ⟶ z` be a fiber sequence with `x` in `C≥0`. A map from `z` to an object of `C≤0` is
zero if its composite with `y ⟶ z` is zero. -/
private theorem eq_zero_of_right (hC : IsStable C) (h : IsTStructure P Q) {f : Edge x y}
    {g : Edge y z} (hfg : HasFiberSequence f g) (hx : P (mk x)) {w : C _⦋0⦌} (hw : Q (mk w))
    {φ : mk z ⟶ mk w} (hφ : homMk g ≫ φ = 0) : φ = 0 :=
  hfg.eq_zero_of_homMk_comp_eq_zero hC (fun _ hc => (h.isTruncationPair_right hC).subsingleton_hom
    ((hc.shift_one_iff hC h.1).2 hx) hw) hφ

/-- A map between objects of the heart has a kernel in the heart. -/
theorem exists_kernel (hC : IsStable C) (h : IsTStructure P Q) (hx : Q (mk x)) (hy : Q (mk y))
    (f : mk x ⟶ mk y) : ∃ (k : C _⦋0⦌) (i : mk k ⟶ mk x), (P ⊓ Q) (mk k) ∧ i ≫ f = 0 ∧
      ∀ w : C _⦋0⦌, P (mk w) → ∀ φ : mk w ⟶ mk x, φ ≫ f = 0 → ∃! χ : mk w ⟶ mk k, χ ≫ i = φ := by
  obtain ⟨f, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
  obtain ⟨a, e, he⟩ := hC.exists_hasFiberSequence_left f
  obtain ⟨k, b, i, j, hij, hk, hb⟩ := h.exists_heart_fiberSequence_right hC
    (h.right_fiber hC he hx hy)
  refine ⟨k, homMk i ≫ homMk e, hk, ?_, fun w hw φ hφ => ?_⟩
  · rw [Category.assoc, he.comp_eq_zero, Limits.comp_zero]
  obtain ⟨ψ, rfl⟩ := he.exists_comp_eq hφ
  have hb' := (h.isTruncationPair_left hC).bijective_comp_homMk hC hij hk.1 hb hw
  obtain ⟨χ, rfl⟩ := hb'.2 ψ
  refine ⟨χ, (Category.assoc _ _ _).symm, fun χ' hχ' => hb'.1 (sub_eq_zero.1 ?_)⟩
  refine h.eq_zero_of_left hC he hy hw ?_
  rw [Preadditive.sub_comp, Category.assoc, hχ', sub_self]

/-- A map between objects of the heart has a cokernel in the heart. -/
theorem exists_cokernel (hC : IsStable C) (h : IsTStructure P Q) (hx : P (mk x)) (hy : P (mk y))
    (f : mk x ⟶ mk y) : ∃ (c : C _⦋0⦌) (p : mk y ⟶ mk c), (P ⊓ Q) (mk c) ∧ f ≫ p = 0 ∧
      ∀ w : C _⦋0⦌, Q (mk w) → ∀ φ : mk y ⟶ mk w, f ≫ φ = 0 → ∃! χ : mk c ⟶ mk w, p ≫ χ = φ := by
  obtain ⟨f, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
  obtain ⟨z, e, he⟩ := hC.exists_hasFiberSequence_right f
  obtain ⟨t, c, i, j, hij, ht, hc⟩ := h.exists_heart_fiberSequence_left hC
    (h.left_cofiber hC he hx hy)
  refine ⟨c, homMk e ≫ homMk j, hc, ?_, fun w hw φ hφ => ?_⟩
  · rw [← Category.assoc, he.comp_eq_zero, Limits.zero_comp]
  obtain ⟨ψ, rfl⟩ := he.exists_eq_comp hC hφ
  have hb := (h.isTruncationPair_right hC).bijective_homMk_comp hC hij ht hc.2 hw
  obtain ⟨χ, rfl⟩ := hb.2 ψ
  refine ⟨χ, Category.assoc _ _ _, fun χ' hχ' => hb.1 (sub_eq_zero.1 ?_)⟩
  refine h.eq_zero_of_right hC he hx hw ?_
  rw [Preadditive.comp_sub, ← Category.assoc, hχ', sub_self]

/-- Let `x ⟶ y ⟶ z` be a fiber sequence with `x` and `y` in the heart. Then `z` is in `C≤0` if and
only if a map from an object of the heart to `x` is zero as soon as its composite with `x ⟶ y` is
zero. -/
theorem right_cofiber_iff (hC : IsStable C) (h : IsTStructure P Q) {f : Edge x y} {g : Edge y z}
    (hfg : HasFiberSequence f g) (hx : Q (mk x)) (hy : Q (mk y)) :
    Q (mk z) ↔ ∀ w : C _⦋0⦌, (P ⊓ Q) (mk w) → ∀ φ : mk w ⟶ mk x, φ ≫ homMk f = 0 → φ = 0 := by
  refine ⟨fun hz w hw φ hφ => h.eq_zero_of_left hC hfg hz hw.1 hφ, fun H => ?_⟩
  obtain ⟨a, e, he, ha⟩ := hfg.exists_rotate_back hC
  obtain ⟨k, b, i, j, hij, hk, hb⟩ := h.exists_heart_fiberSequence_right hC
    (h.right_fiber hC he hx hy)
  have h₀ : homMk i = 0 := h.eq_zero_of_left hC he hy hk.1
    (H k hk _ (by rw [Category.assoc, he.comp_eq_zero, Limits.comp_zero]))
  have h₁ : 𝟙 (mk k) = 0 :=
    ((h.isTruncationPair_left hC).bijective_comp_homMk hC hij hk.1 hb hk.1).1 (by simp [h₀])
  have hk₀ : IsZero C k := hC.isZero_of_subsingleton
    ⟨fun p q => by rw [← Category.comp_id p, ← Category.comp_id q, h₁, Limits.comp_zero,
      Limits.comp_zero]⟩
  obtain ⟨s⟩ := hij.nonempty_iso_of_isZero_left hC hk₀
  exact (h.right_iff_of_isSuspension hC ha).2
    ((isClosedUnderIsomorphisms_shift hC h.2.1 _).of_iso s.symm hb)

/-- Let `x ⟶ y ⟶ z` be a fiber sequence with `y` and `z` in the heart. Then `x` is in `C≥0` if and
only if a map from `z` to an object of the heart is zero as soon as its composite with `y ⟶ z` is
zero. -/
theorem left_fiber_iff (hC : IsStable C) (h : IsTStructure P Q) {f : Edge x y} {g : Edge y z}
    (hfg : HasFiberSequence f g) (hy : P (mk y)) (hz : P (mk z)) :
    P (mk x) ↔ ∀ w : C _⦋0⦌, (P ⊓ Q) (mk w) → ∀ φ : mk z ⟶ mk w, homMk g ≫ φ = 0 → φ = 0 := by
  refine ⟨fun hx w hw φ hφ => h.eq_zero_of_right hC hfg hx hw.2 hφ, fun H => ?_⟩
  obtain ⟨a, e, he, ha⟩ := hfg.exists_rotate hC
  obtain ⟨t, c, i, j, hij, ht, hc⟩ := h.exists_heart_fiberSequence_left hC
    (h.left_cofiber hC he hy hz)
  have h₀ : homMk j = 0 := h.eq_zero_of_right hC he hy hc.2
    (H c hc _ (by rw [← Category.assoc, he.comp_eq_zero, Limits.zero_comp]))
  have h₁ : 𝟙 (mk c) = 0 :=
    ((h.isTruncationPair_right hC).bijective_homMk_comp hC hij ht hc.2 hc.2).1 (by simp [h₀])
  have hc₀ : IsZero C c := hC.isZero_of_subsingleton
    ⟨fun p q => by rw [← Category.comp_id p, ← Category.comp_id q, h₁, Limits.comp_zero,
      Limits.comp_zero]⟩
  obtain ⟨s⟩ := hij.nonempty_iso_of_isZero_right hc₀
  exact (ha.shift_one_iff hC h.1).1 ((isClosedUnderIsomorphisms_shift hC h.1 _).of_iso s ht)

/-- The heart is closed under finite products in the homotopy category. -/
private theorem isClosedUnderFiniteProducts (hC : IsStable C) (h : IsTStructure P Q)
    [Limits.HasFiniteProducts C.HomotopyCategory] :
    (P ⊓ Q).IsClosedUnderFiniteProducts := by
  have hp := h.isTruncationPair_left hC
  have hq := h.isTruncationPair_right hC
  have := h.1
  have := h.2.1
  have : Limits.HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  have hz : (P ⊓ Q).ContainsZero := by
    obtain ⟨z, hz⟩ := hC.1
    exact ⟨mk z, (Limits.IsZero.iff_id_eq_zero _).2 (hom_ext_of_isZero_left hz _ _),
      (hp.left_iff hC).2 fun _ _ => ⟨hom_ext_of_isZero_left hz⟩,
      (hq.right_iff hC).2 fun _ _ => ⟨hom_ext_of_isZero_right hz⟩⟩
  have hb (X Y : C.HomotopyCategory) (hX : (P ⊓ Q) X) (hY : (P ⊓ Q) Y) :
      (P ⊓ Q) (Limits.biprod X Y) := by
    generalize hZ : Limits.biprod X Y = Z
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    induction Z using SSet.HomotopyCategory.rec with | mk z => ?_
    refine ⟨(hp.left_iff hC).2 fun w hw => ?_, (hq.right_iff hC).2 fun w hw => ?_⟩
    · have := hp.subsingleton_hom hX.1 hw
      have := hp.subsingleton_hom hY.1 hw
      rw [← hZ]
      exact ⟨fun _ _ => Limits.biprod.hom_ext' _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    · have := hq.subsingleton_hom hw hX.2
      have := hq.subsingleton_hom hw hY.2
      rw [← hZ]
      exact ⟨fun _ _ => Limits.biprod.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have : (P ⊓ Q).IsClosedUnderBinaryProducts := .mk' (by
    rintro _ ⟨F, hF⟩
    exact (P ⊓ Q).prop_of_iso (Limits.biprod.isoProd _ _ ≪≫
      (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm)
        (hb _ _ (hF ⟨.left⟩) (hF ⟨.right⟩)))
  exact .mk'

/-- The full subcategory of the homotopy category on the objects of the heart is abelian. -/
private theorem nonempty_abelian_fullSubcategory (hC : IsStable C) (h : IsTStructure P Q)
    [Limits.HasFiniteProducts C.HomotopyCategory] : Nonempty (Abelian (P ⊓ Q).FullSubcategory) := by
  have := h.isClosedUnderFiniteProducts hC
  refine Additive.nonempty_abelian_fullSubcategory (fun X Y hX hY f => ?_) (fun X Y hX hY f => ?_)
    (fun X Y hX hY f hf => ?_) (fun X Y hX hY f hf => ?_) <;>
  · induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    first
    | obtain ⟨k, i, hk, hi, H⟩ := h.exists_kernel hC hX.2 hY.2 f
      refine ⟨mk k, i, hk, hi, fun W hW => ?_⟩
      induction W using SSet.HomotopyCategory.rec with | mk w => exact H w hW.1
    | obtain ⟨k, i, hk, hi, H⟩ := h.exists_cokernel hC hX.1 hY.1 f
      refine ⟨mk k, i, hk, hi, fun W hW => ?_⟩
      induction W using SSet.HomotopyCategory.rec with | mk w => exact H w hW.2
    | obtain ⟨f, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
      obtain ⟨z, g, hg⟩ := hC.exists_hasFiberSequence_right f
      refine ⟨mk z, homMk g, ⟨h.left_cofiber hC hg hX.1 hY.1,
        (h.right_cofiber_iff hC hg hX.2 hY.2).2 fun w hw => hf _ hw⟩,
        hg.comp_eq_zero, fun W hW φ hφ => ?_⟩
      induction W using SSet.HomotopyCategory.rec with | mk w => exact hg.exists_comp_eq hφ
    | obtain ⟨f, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
      obtain ⟨z, g, hg⟩ := hC.exists_hasFiberSequence_left f
      refine ⟨mk z, homMk g, ⟨(h.left_fiber_iff hC hg hX.1 hY.1).2 fun w hw => hf _ hw,
        h.right_fiber hC hg hX.2 hY.2⟩, hg.comp_eq_zero, fun W hW φ hφ => ?_⟩
      induction W using SSet.HomotopyCategory.rec with | mk w => exact hg.exists_eq_comp hC hφ

end Preadditive

/-- The homotopy category of the heart of a t-structure is abelian. -/
theorem nonempty_abelian_heart (hC : IsStable C) (h : IsTStructure P Q) :
    Nonempty (Abelian (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory) := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨_⟩ := h.nonempty_abelian_fullSubcategory hC
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  have := hι.full
  have := hι.faithful
  let F := (P ⊓ Q).lift (SSet.mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) fun X => by
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact (mem_fullSubcategory_obj_zero _ _).1 x.2
  have : F.EssSurj := ⟨fun ⟨X, hX⟩ => by
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact ⟨mk ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hX⟩, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  let := Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful F)
  have : Limits.HasFiniteProducts (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  exact ⟨abelianOfEquivalence F⟩

section Criteria

variable {x y : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌}

/-- **Monomorphisms of the heart.** Let `x ⟶ y ⟶ z` be a fiber sequence with `x` and `y` in the
heart. The map from `x` to `y` is a monomorphism in the homotopy category of the heart if and only
if `z` is in `C≤0`. -/
theorem mono_iff (hC : IsStable C) (h : IsTStructure P Q) {z : C _⦋0⦌} {f : Edge x.1 y.1}
    {g : Edge y.1 z} (hfg : HasFiberSequence f g) {φ : mk x ⟶ mk y}
    (hφ : (SSet.mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map φ = homMk f) :
    Mono φ ↔ Q (mk z) := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
  have hy := (mem_fullSubcategory_obj_zero _ _).1 y.2
  rw [h.right_cofiber_iff hC hfg hx.2 hy.2]
  constructor
  · intro _ w hw ψ hψ
    let w' : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌ :=
      ⟨w, (mem_fullSubcategory_obj_zero _ _).2 hw⟩
    obtain ⟨α, hα⟩ := (hι.map_bijective (mk w') (mk x)).2 ψ
    obtain ⟨β, hβ⟩ := (hι.map_bijective (mk w') (mk x)).2 0
    have : α = β := (cancel_mono φ).1 (hι.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hφ, hα, hβ]
      exact hψ.trans Limits.zero_comp.symm))
    exact hα.symm.trans ((congrArg _ this).trans hβ)
  · refine fun H => ⟨fun {W} α β hαβ => hι.map_injective (sub_eq_zero.1 ?_)⟩
    induction W using SSet.HomotopyCategory.rec with | mk w => ?_
    refine H w.1 ((mem_fullSubcategory_obj_zero _ _).1 w.2) _ ?_
    have := congrArg (SSet.mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map hαβ
    rw [Functor.map_comp, Functor.map_comp, hφ] at this
    exact (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 this)

/-- **Epimorphisms of the heart.** Let `z ⟶ x ⟶ y` be a fiber sequence with `x` and `y` in the
heart. The map from `x` to `y` is an epimorphism in the homotopy category of the heart if and only
if `z` is in `C≥0`. -/
theorem epi_iff (hC : IsStable C) (h : IsTStructure P Q) {z : C _⦋0⦌} {f : Edge z x.1}
    {g : Edge x.1 y.1} (hfg : HasFiberSequence f g) {φ : mk x ⟶ mk y}
    (hφ : (SSet.mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map φ = homMk g) :
    Epi φ ↔ P (mk z) := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
  have hy := (mem_fullSubcategory_obj_zero _ _).1 y.2
  rw [h.left_fiber_iff hC hfg hx.1 hy.1]
  constructor
  · intro _ w hw ψ hψ
    let w' : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌ :=
      ⟨w, (mem_fullSubcategory_obj_zero _ _).2 hw⟩
    obtain ⟨α, hα⟩ := (hι.map_bijective (mk y) (mk w')).2 ψ
    obtain ⟨β, hβ⟩ := (hι.map_bijective (mk y) (mk w')).2 0
    have : α = β := (cancel_epi φ).1 (hι.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hφ, hα, hβ]
      exact hψ.trans Limits.comp_zero.symm))
    exact hα.symm.trans ((congrArg _ this).trans hβ)
  · refine fun H => ⟨fun {W} α β hαβ => hι.map_injective (sub_eq_zero.1 ?_)⟩
    induction W using SSet.HomotopyCategory.rec with | mk w => ?_
    refine H w.1 ((mem_fullSubcategory_obj_zero _ _).1 w.2) _ ?_
    have := congrArg (SSet.mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map hαβ
    rw [Functor.map_comp, Functor.map_comp, hφ] at this
    exact (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 this)

end Criteria

end IsTStructure

end HigherAlgebra.Stable
