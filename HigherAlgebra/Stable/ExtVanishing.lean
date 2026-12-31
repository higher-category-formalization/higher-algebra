module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TStructure
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.CategoryTheory.BijectiveOnMaps
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.ExactFunctorSuspension
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.SuspensionExtension
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Stable.TriangulatedTStructure
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Vanishing of extensions in a stable quasicategory

Let `C` be a stable quasicategory. The extensions of degree `n` of an object `X` by an object `Y`
are the maps in the homotopy category from the `n`-fold loop object of `X` to `Y`. We say that they
vanish if there is only one such map.

Suspension is an equivalence, so it is bijective on maps, and an exact functor commutes with these
bijections. So a statement about the maps from `x` to `y` is equivalent to the same statement for
the suspensions of `x` and `y`, and extensions can be computed with suspension families of `X` and
of `Y`.

Suppose that `C` has a t-structure and let `X` be a projective object of the heart. If each object
of the heart has a monomorphism to an object `Z` of the heart such that all extensions of positive
degree of `X` by `Z` vanish, then the extensions of positive degree of `X` by every object of the
heart vanish. The proof is by induction on the degree.

## Main definitions and results

* `HigherAlgebra.Stable.ExtVanishes`: the extensions of a given degree vanish.
* `HigherAlgebra.Stable.IsExact.bijective_map_iff_of_isSuspension`
* `HigherAlgebra.Stable.IsTStructure.extVanishes_of_exists_mono`
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

section Suspension

/-- An exact functor is bijective on the maps between two objects if and only if it is bijective on
the maps between their suspensions. -/
theorem IsExact.bijective_map_iff_of_isSuspension (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D}
    (hF : IsExact F) {x x' y y' : C _⦋0⦌} (h : IsSuspension x y) (h' : IsSuspension x' y') :
    Function.Bijective ((mapHomotopyCategory F).map : (mk x ⟶ mk x') → _) ↔
      Function.Bijective ((mapHomotopyCategory F).map : (mk y ⟶ mk y') → _) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 fun _ ↦ hC.hasCofiber _
  obtain ⟨τ, hτ⟩ := exists_isSuspensionSection hD.1 fun _ ↦ hD.hasCofiber _
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  have := hD.isEquivalence_mapHomotopyCategory_suspension hτ
  obtain ⟨i⟩ := (hσ.isSuspension x).nonempty_iso_right hC h (Iso.refl _)
  obtain ⟨i'⟩ := (hσ.isSuspension x').nonempty_iso_right hC h' (Iso.refl _)
  obtain ⟨e⟩ := (hF.areHomotopic_suspension_comp hC hD hσ hτ).nonempty_mapHomotopyCategory_iso
  rw [mapHomotopyCategory_comp_eq_comp, mapHomotopyCategory_comp_eq_comp] at e
  rw [← bijective_map_iff_of_iso _ i i']
  exact bijective_map_iff_of_comp_iso e (mk x) (mk x')

omit [C.Quasicategory] in
/-- A property of pairs of objects that is invariant under suspension has the same value on all
pairs of terms of two suspension families with a given difference of the indices. -/
private theorem iff_of_isSuspensionFamily {R : C _⦋0⦌ → C _⦋0⦌ → Prop}
    (hR : ∀ {x x' y y'}, IsSuspension x y → IsSuspension x' y' → (R x x' ↔ R y y'))
    {s t : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) (ht : IsSuspensionFamily t) (m n k : ℤ) :
    R (s m) (t n) ↔ R (s (m + k)) (t (n + k)) := by
  have key (i : ℤ) : R (s (m + i)) (t (n + i)) ↔ R (s (m + (i + 1))) (t (n + (i + 1))) := by
    rw [← add_assoc, ← add_assoc]
    exact hR (hs _) (ht _)
  induction k using Int.induction_on with
  | zero => rw [add_zero, add_zero]
  | succ i ih => exact ih.trans (key i)
  | pred i ih => exact ih.trans (by simpa using (key (-(i : ℤ) - 1)).symm)

/-- The maps between two terms of suspension families are trivial if and only if this holds for all
terms with the same difference of the indices. -/
theorem IsSuspensionFamily.subsingleton_iff (hC : IsStable C) {s t : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) (ht : IsSuspensionFamily t) (m n k : ℤ) :
    Subsingleton (mk (s m) ⟶ mk (t n)) ↔ Subsingleton (mk (s (m + k)) ⟶ mk (t (n + k))) :=
  iff_of_isSuspensionFamily (R := fun x y ↦ Subsingleton (mk x ⟶ mk y))
    (fun h h' ↦ (h.subsingleton_hom_iff hC h').symm) hs ht m n k

/-- An exact functor is bijective on the maps between two terms of suspension families if and only
if this holds for all terms with the same difference of the indices. -/
theorem IsExact.bijective_map_iff_of_isSuspensionFamily (hC : IsStable C) (hD : IsStable D)
    {F : C ⟶ D} (hF : IsExact F) {s t : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s)
    (ht : IsSuspensionFamily t) (m n k : ℤ) :
    Function.Bijective ((mapHomotopyCategory F).map : (mk (s m) ⟶ mk (t n)) → _) ↔
      Function.Bijective
        ((mapHomotopyCategory F).map : (mk (s (m + k)) ⟶ mk (t (n + k))) → _) :=
  iff_of_isSuspensionFamily
    (R := fun x y ↦ Function.Bijective ((mapHomotopyCategory F).map : (mk x ⟶ mk y) → _))
    (fun h h' ↦ hF.bijective_map_iff_of_isSuspension hC hD h h') hs ht m n k

omit [C.Quasicategory] [D.Quasicategory] in
/-- An exact functor preserves suspension families. -/
theorem IsSuspensionFamily.map (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D} (hF : IsExact F)
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) : IsSuspensionFamily fun k ↦ F.app _ (s k) :=
  fun k ↦ (hs k).map hC hD hF

end Suspension

section Ext

/-- The extensions of degree `n` of `X` by `Y` are zero: there is only one map from the `n`-fold
loop object of `X` to `Y` in the homotopy category. -/
@[expose] def ExtVanishes (n : ℤ) (X Y : C.HomotopyCategory) : Prop :=
  ∀ s : ℤ → C _⦋0⦌, IsSuspensionFamily s → mk (s 0) = X → Subsingleton (mk (s (-n)) ⟶ Y)

/-- The extensions can be computed with a suspension family of each of the two objects. -/
theorem extVanishes_iff (hC : IsStable C) {s t : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s)
    (ht : IsSuspensionFamily t) {m n k : ℤ} {X Y : C.HomotopyCategory}
    (hX : Nonempty (mk (s m) ≅ X)) (hY : Nonempty (mk (t n) ≅ Y)) :
    ExtVanishes k X Y ↔ Subsingleton (mk (s m) ⟶ mk (t (n + k))) := by
  have h₁ (s' : ℤ → C _⦋0⦌) (hs' : IsSuspensionFamily s') (h₀ : mk (s' 0) = X) :
      Subsingleton (mk (s' (-k)) ⟶ Y) ↔ Subsingleton (mk (s m) ⟶ mk (t (n + k))) := by
    obtain ⟨i⟩ := hs'.nonempty_iso hC hs (m := 0) (n := m) (hX.map (eqToIso h₀ ≪≫ ·.symm)) (-k)
    rw [zero_add] at i
    rw [hs.subsingleton_iff hC ht m (n + k) (-k), add_neg_cancel_right]
    exact (i.homCongr hY.some.symm).subsingleton_congr
  refine ⟨fun h ↦ ?_, fun h s' hs' h₀ ↦ (h₁ s' hs' h₀).2 h⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    obtain ⟨s', hs', rfl⟩ := hC.exists_isSuspensionFamily x 0
    exact (h₁ s' hs' rfl).1 (h s' hs' rfl)

end Ext

section Heart

/-- A part of the long exact sequence of a triangle: if all maps from `X` to `T.obj₂⟦n + 1⟧` are
zero and each map from `X` to `T.obj₃⟦n⟧` factors through `T.obj₂⟦n⟧`, then all maps from `X` to
`T.obj₁⟦n + 1⟧` are zero. -/
private theorem subsingleton_of_distTriang {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated D] {T : Triangle D} (hT : T ∈ distTriang D) {X : D} {n : ℤ}
    (h₂ : Subsingleton (X ⟶ T.obj₂⟦n + 1⟧))
    (h₃ : ∀ f : X ⟶ T.obj₃⟦n⟧, ∃ g, g ≫ T.mor₂⟦n⟧' = f) : Subsingleton (X ⟶ T.obj₁⟦n + 1⟧) := by
  let G := preadditiveCoyoneda.obj (op X)
  let : G.ShiftSequence ℤ := Functor.ShiftSequence.tautological G ℤ
  have h : Mono ((G.shift (n + 1)).map T.mor₁) :=
    (G.homologySequence_mono_shift_map_mor₁_iff T hT n (n + 1) rfl).2
      ((G.homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).1
        ((AddCommGrpCat.epi_iff_surjective _).2 h₃))
  have : Subsingleton ((G.shift (n + 1)).obj T.obj₂) := h₂
  exact ((AddCommGrpCat.mono_iff_injective _).1 h).subsingleton

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `x` be a projective object of the heart of a t-structure. Suppose that every object of the
heart has a monomorphism to an object `z` of the heart such that the extensions of positive degree
of `x` by `z` vanish. Then the extensions of positive degree of `x` by all objects of the heart
vanish. -/
theorem IsTStructure.extVanishes_of_exists_mono (hC : IsStable C) (h : IsTStructure P Q)
    {x : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌} [Projective (mk x)]
    (hx : ∀ y : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌,
      ∃ (z : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌) (φ : mk y ⟶ mk z), Mono φ ∧
        ∀ n > 0, ExtVanishes n (mk x.1) (mk z.1))
    (y : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌) {n : ℤ} (hn : 0 < n) :
    ExtVanishes n (mk x.1) (mk y.1) := by
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, H⟩ := hC.exists_isSuspensionTriangulation_hasShift
  have key (n : ℤ) (y : C _⦋0⦌) : ExtVanishes n (mk x.1) (mk y) ↔
      Subsingleton (mk x.1 ⟶ (mk y)⟦n⟧) := by
    obtain ⟨s, hs, hs₀⟩ := hC.exists_isSuspensionFamily x.1 0
    obtain ⟨t, ht, rfl⟩ := hC.exists_isSuspensionFamily y 0
    obtain ⟨i⟩ := ht.nonempty_iso_shift (fun _ _ h ↦ h.nonempty_iso_shift hC hσ e) 0 n
    rw [← hs₀, extVanishes_iff hC hs ht ⟨Iso.refl _⟩ ⟨Iso.refl _⟩]
    exact ((Iso.refl _).homCongr i).subsingleton_congr
  let J := mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι
  obtain ⟨hJ⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by lia⟩
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    have hy := (mem_fullSubcategory_obj_zero _ _).1 y.2
    obtain ⟨z, φ, hφ, hz'⟩ := hx y
    have hz := (mem_fullSubcategory_obj_zero _ _).1 z.2
    obtain ⟨f, hf⟩ : ∃ f : Edge y.1 z.1, homMk f = J.map φ :=
      exists_edge_of_homotopyCategory_hom (J.map φ)
    obtain ⟨w, g, hfg⟩ := hC.exists_hasFiberSequence_right f
    have hw : (P ⊓ Q) (mk w) :=
      ⟨h.left_cofiber hC hfg hy.1 hz.1, (h.mono_iff hC hfg hf.symm).1 hφ⟩
    let w' : (fullSubcategory C (P ⊓ Q) : SSet.{u}) _⦋0⦌ :=
      ⟨w, (mem_fullSubcategory_obj_zero _ _).2 hw⟩
    obtain ⟨δ, hT⟩ := (H.exists_distinguished_iff hC hσ _ _).2 ⟨f, g, hfg, rfl, rfl⟩
    refine (key _ _).2 (subsingleton_of_distTriang hT ((key _ _).1 (hz' _ (by lia))) fun a ↦ ?_)
    obtain _ | m := n
    · -- In degree zero the map lifts because `x` is projective and `z ⟶ w` is an epimorphism.
      let j := CategoryTheory.shiftFunctorZero' C.HomotopyCategory ((0 : ℕ) : ℤ) rfl
      let ψ : mk z ⟶ mk w' := hJ.preimage (homMk g)
      have : Epi ψ := (h.epi_iff (y := w') hC hfg (hJ.map_preimage _)).2 hy.1
      let p : mk x ⟶ mk w' := hJ.preimage (a ≫ j.hom.app _)
      refine ⟨J.map (Projective.factorThru p ψ) ≫ j.inv.app (mk z.1), ?_⟩
      have hp : J.map (Projective.factorThru p ψ) ≫ homMk g = a ≫ j.hom.app (mk w) :=
        calc
          _ = J.map (Projective.factorThru p ψ) ≫ J.map ψ :=
            congrArg _ (hJ.map_preimage _).symm
          _ = J.map (Projective.factorThru p ψ ≫ ψ) := (J.map_comp _ _).symm
          _ = J.map p := congrArg J.map (Projective.factorThru_comp p ψ)
          _ = _ := hJ.map_preimage _
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (j.inv.naturality (homMk g)).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.inv.app (mk w)) hp).trans ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (j.hom_inv_id_app _)).trans (Category.comp_id a))
    · have := (key _ _).1 (ih m (by lia) w' (by lia))
      rw [← Nat.cast_add_one] at this
      exact ⟨0, this.elim _ _⟩

end Heart

end HigherAlgebra.Stable
