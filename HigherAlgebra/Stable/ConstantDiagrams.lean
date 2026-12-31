module

public import HigherAlgebra.Stable.CompletenessCriterion
import HigherAlgebra.Stable.CoreflectiveSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.TruncationSequence

/-!
# Constant diagrams and limits of sequences

Let `C` be a stable quasicategory. We study maps from constant diagrams to a diagram `F` indexed by
the integers. Such a map is called universal if every map from a constant diagram to `F` factors
uniquely through it in the homotopy category. Its source is the constant diagram on the limit of
`F`.

The functor that sends an object to its constant diagram is exact and fully faithful. If every
diagram has a universal map, then a map from a constant diagram is universal exactly when its
cofiber has no nonzero maps from constant diagrams, and the limits commute with suspension. As an
application we shift a bound for limits: if the limit of `F` lies in `P[-1]` whenever `F m` lies in
`P` for all small `m`, then it lies in `P[k-1]` whenever `F m` lies in `P[k]` for all small `m`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- A map from a constant diagram to a diagram `F` indexed by the integers is universal if every
map from a constant diagram to `F` factors uniquely through it in the homotopy category. -/
@[expose] def IsUniversalConstant {x : C _⦋0⦌} {F : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F) : Prop :=
  ∀ z : C _⦋0⦌, Function.Bijective
    fun φ : mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶
      mk ((constantDiagrams intNerve C).app (op ⦋0⦌) x) ↦ φ ≫ homMk e

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- The functor that sends an object to its constant diagram of shape `K` is exact. -/
theorem isExact_constantDiagrams (K : SSet.{u}) (hC : IsStable C) :
    IsExact (constantDiagrams K C) := by
  have hz (x : C _⦋0⦌) (hx : IsZero C x) :
      IsZero _ ((constantDiagrams K C).app (op ⦋0⦌) x) := by
    rw [constantDiagrams_app]
    exact isZero_functionSpaceVertexEquiv_const _ hx
  refine ⟨hz, fun σ hσ ↦ ⟨hz _ hσ.1, (isPullbackSquare_functionSpace_iff hC _).2 fun k ↦ ?_⟩⟩
  rw [Category.assoc, constantDiagrams_comp_evalAtVertex, Category.comp_id]
  exact hσ.2

namespace IsUniversalConstant

variable {x y : C _⦋0⦌} {F G : ((ihom intNerve.{u}).obj C) _⦋0⦌}
  {e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F}

/-- Universal maps from constant diagrams to equivalent diagrams have equivalent sources. -/
theorem nonempty_iso {e' : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) y) G}
    (he : IsUniversalConstant e) (he' : IsUniversalConstant e') (i : mk F ≅ mk G) :
    Nonempty (mk x ≅ mk y) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨hff⟩ := (isFullyFaithful_constantDiagrams (C := C)).ordinary
  obtain ⟨α, hα⟩ := (he' x).2 (homMk e ≫ i.hom)
  obtain ⟨β, hβ⟩ := (he y).2 (homMk e' ≫ i.inv)
  replace hα : α ≫ homMk e' = homMk e ≫ i.hom := hα
  replace hβ : β ≫ homMk e = homMk e' ≫ i.inv := hβ
  refine ⟨hff.preimageIso ⟨α, β, (he x).1 ?_, (he' y).1 ?_⟩⟩
  · change (α ≫ β) ≫ homMk e = 𝟙 _ ≫ homMk e
    rw [Category.assoc, hβ, ← Category.assoc, hα, Category.assoc, i.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · change (β ≫ α) ≫ homMk e' = 𝟙 _ ≫ homMk e'
    rw [Category.assoc, hα, ← Category.assoc, hβ, Category.assoc, i.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- If every diagram has a universal map from a constant diagram, then the cofiber of a universal
map has no nonzero maps from constant diagrams. -/
theorem subsingleton_hom (hC : IsStable C)
    (H : ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
        IsUniversalConstant e)
    (he : IsUniversalConstant e) {g : Edge F G} (hg : HasFiberSequence e g) (z : C _⦋0⦌) :
    Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk G) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isExact_constantDiagrams _ hC).subsingleton_hom_of_hasFiberSequence hC
    (hC.functorCategory _) isFullyFaithful_constantDiagrams.ordinary H hg he z

/-- The diagrams equivalent to constant diagrams, and the diagrams without nonzero maps from
constant diagrams. -/
private theorem isTruncationPair (hC : IsStable C)
    (H : ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
        IsUniversalConstant e) :
    IsTruncationPair (C := (ihom intNerve.{u}).obj C)
      (fun X ↦ ∃ c, Nonempty (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) c) ≅ X))
      (fun X ↦ ∀ z, Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ X)) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isExact_constantDiagrams _ hC).isTruncationPair hC (hC.functorCategory _)
    isFullyFaithful_constantDiagrams.ordinary H

/-- Suppose that every diagram has a universal map from a constant diagram. The first map of a fiber
sequence from a constant diagram is universal if the last term has no nonzero maps from constant
diagrams. -/
theorem of_hasFiberSequence (hC : IsStable C)
    (H : ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
        IsUniversalConstant e)
    {g : Edge F G} (hg : HasFiberSequence e g)
    (hG : ∀ z, Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk G)) :
    IsUniversalConstant e := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fun z ↦ (isTruncationPair hC H).bijective_comp_homMk (hC.functorCategory _) hg
    ⟨_, ⟨Iso.refl _⟩⟩ hG ⟨z, ⟨Iso.refl _⟩⟩

/-- Suppose that every diagram has a universal map from a constant diagram. If `G` is a suspension
of `F`, then the constant value of the universal map to `G` is a suspension of the one of the
universal map to `F`. -/
theorem isSuspension (hC : IsStable C)
    (H : ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
        IsUniversalConstant e)
    {e' : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) y) G} (he : IsUniversalConstant e)
    (he' : IsUniversalConstant e') (hFG : IsSuspension F G) : IsSuspension x y := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hE := hC.functorCategory intNerve.{u}
  obtain ⟨w, g, hg⟩ := hE.exists_hasFiberSequence_right e
  obtain ⟨a, k, hk, hs⟩ := hg.exists_rotate hE
  obtain ⟨F', l, hl, hs'⟩ := hk.exists_rotate hE
  obtain ⟨w', m, hm, hs''⟩ := hl.exists_rotate hE
  obtain ⟨y', hy'⟩ := hC.exists_isSuspension x
  obtain ⟨l', m', hm'⟩ := hm.exists_replace_ends
    (hs.nonempty_iso_right hE (hy'.map hC hE (isExact_constantDiagrams _ hC)) (Iso.refl _))
    ⟨Iso.refl _⟩
  have hl' : IsUniversalConstant l' := of_hasFiberSequence hC H hm' fun z ↦ by
    obtain ⟨z', hz'⟩ := hC.exists_isSuspension_left z
    exact (IsSuspension.subsingleton_hom_iff hE (hz'.map hC hE (isExact_constantDiagrams _ hC))
      hs'').2 (he.subsingleton_hom hC H hg z')
  obtain ⟨i⟩ := hs'.nonempty_iso_right hE hFG (Iso.refl _)
  exact hy'.congr ⟨Iso.refl _⟩ (hl'.nonempty_iso he' i)

/-- **Connectivity of limits.** Suppose that every diagram `F` has a universal map from
a constant diagram, whose value lies in `P[-1]` if `F m` lies in `P` for all small `m`. If `F m`
lies in `P[k]` for all small `m`, then the value for `F` lies in `P[k-1]`. -/
theorem shift_of_le (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (H : ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
        IsUniversalConstant e ∧
        ∀ N : ℤ, (∀ m, m ≤ N → P (mk (towerValue F m))) → shift P (-1) (mk x))
    (he : IsUniversalConstant e) {k N : ℤ} (hF : ∀ m, m ≤ N → shift P k (mk (towerValue F m))) :
    shift P (k - 1) (mk x) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hE := hC.functorCategory intNerve.{u}
  obtain ⟨s, hs, hs₀⟩ := hE.exists_isSuspensionFamily F 0
  choose X E hX hX' using H
  have hXs : IsSuspensionFamily fun j ↦ X (s j) := fun j ↦
    isSuspension hC (fun F ↦ ⟨X F, E F, hX F⟩) (hX _) (hX _) (hs j)
  have h₁ (m : ℤ) (hm : m ≤ N) : P (mk (towerValue (s (-k)) m)) := by
    have ht : IsSuspensionFamily fun j ↦ towerValue (s j) m := fun j ↦ by
      have h := (hs j).map hE hC (isExact_evalAtVertex hC (intVertex m))
      rwa [evalAtVertex_app_eq_towerValue, evalAtVertex_app_eq_towerValue] at h
    refine (ht.shift_iff hC hP (-k) k).1 ?_
    rw [neg_add_cancel, hs₀]
    exact hF m hm
  have h₂ := (hXs.shift_iff hC (isClosedUnderIsomorphisms_shift hC hP (-1)) (-k) k).2
    (hX' _ N h₁)
  rw [neg_add_cancel, hs₀, shift_shift hC hP] at h₂
  obtain ⟨i⟩ := (hX F).nonempty_iso he (Iso.refl _)
  rw [show k - 1 = -1 + k by ring]
  exact (isClosedUnderIsomorphisms_shift hC hP _).of_iso i h₂

end IsUniversalConstant

end HigherAlgebra.Stable
