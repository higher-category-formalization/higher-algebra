module

public import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.FiberPasting
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Fiber sequences of edges and sets of maps in the homotopy category

`HasFiberSequence f g` states that the edges `f` and `g` form a fiber sequence. This is a relation
between edges with given end points; the square is not part of the data. In a stable quasicategory
such a sequence continues on both sides: `a ⟶ x ⟶ b` gives fiber sequences
`x ⟶ b ⟶ c` and `d ⟶ a ⟶ x`, where `c` is a suspension of `a` and `b` is a suspension of `d`.

This gives statements about objects `t` and `w` with only one map `t ⟶ w` in the homotopy category.
If this holds for maps from `t` to the outer terms of a fiber sequence, then it holds for maps to
the middle term. It holds for `t` and `w` exactly when it holds for their suspensions. For this
last fact, let `f : t ⟶ w` have cofiber `i : w ⟶ k`. The next two edges are `j : k ⟶ a` and a map
`a ⟶ b` between suspensions of `t` and `w`. If this map is zero, then `k` is a product of `w` and
`a`, so that `i` has a retraction. Since `f` followed by `i` is zero, `f` is zero.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} {a x b t w : C _⦋0⦌}

/-- The edges `f` and `g` form a fiber sequence. -/
@[expose] def HasFiberSequence (f : Edge a x) (g : Edge x b) : Prop :=
  ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (z : C _⦋0⦌) (p : Edge a z) (q : Edge z b),
    IsFiberSequence σ ∧ IsSquareWithSides σ f p g q

/-- The top edge and the right edge of a fiber sequence form a fiber sequence. -/
theorem _root_.HigherAlgebra.Pointed.IsFiberSequence.exists_hasFiberSequence
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsFiberSequence σ) :
    ∃ (f : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))),
        HasFiberSequence f g := by
  obtain ⟨f, p, g, q, h⟩ := exists_isSquareWithSides σ
  exact ⟨f, g, σ, _, p, q, hσ, h⟩

variable [C.Quasicategory]

omit [C.Quasicategory] in
/-- Every edge of a stable quasicategory is the first edge of a fiber sequence. -/
theorem IsStable.exists_hasFiberSequence_right (hC : IsStable C) (f : Edge a x) :
    ∃ (b : C _⦋0⦌) (g : Edge x b), HasFiberSequence f g := by
  obtain ⟨σ, hσ, h⟩ := hC.hasCofiber (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨f', p, g, q, hs⟩ := exists_isSquareWithSides σ
  have e : f.edge = f'.edge := SSet.yonedaEquiv.symm.injective (h.symm.trans hs.left.symm)
  obtain rfl : _ = a := (f'.src_eq.symm.trans (congrArg _ e.symm)).trans f.src_eq
  obtain rfl : _ = x := (f'.tgt_eq.symm.trans (congrArg _ e.symm)).trans f.tgt_eq
  exact ⟨_, g, σ, _, p, q, (hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ,
    hs.of_edge_eq e rfl rfl rfl⟩

omit [C.Quasicategory] in
/-- Every edge of a stable quasicategory is the last edge of a fiber sequence. -/
theorem IsStable.exists_hasFiberSequence_left (hC : IsStable C) (g : Edge x b) :
    ∃ (a : C _⦋0⦌) (f : Edge a x), HasFiberSequence f g := by
  obtain ⟨σ, hσ, h⟩ := hC.hasFiber (SSet.yonedaEquiv.symm g.edge)
  obtain ⟨f, p, g', q, hs⟩ := exists_isSquareWithSides σ
  have e : g.edge = g'.edge := SSet.yonedaEquiv.symm.injective (h.symm.trans hs.bottom.symm)
  obtain rfl : _ = x := (g'.src_eq.symm.trans (congrArg _ e.symm)).trans g.src_eq
  obtain rfl : _ = b := (g'.tgt_eq.symm.trans (congrArg _ e.symm)).trans g.tgt_eq
  exact ⟨_, f, σ, _, p, q, hσ, hs.of_edge_eq rfl rfl e rfl⟩

namespace HasFiberSequence

variable {f : Edge a x} {g : Edge x b}

/-- Adjacent fiber sequences `a ⟶ x ⟶ b` and `x ⟶ b ⟶ c` exhibit `c` as a suspension of `a`. -/
theorem isSuspension (hC : IsStable C) (h : HasFiberSequence f g) {c : C _⦋0⦌} {k : Edge b c}
    (h' : HasFiberSequence g k) : IsSuspension a c := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  obtain ⟨τ, z', p', q', hτ, ht⟩ := h'
  obtain ⟨ρ, hρ, h₀, h₁, h₂⟩ := hσ.exists_paste hτ (ht.left.symm.trans hs.bottom)
  exact ⟨ρ, (hC.isFiberSequence_iff_isCofiberSequence ρ).1 hρ, h₁ ▸ hσ.1,
    h₀.trans hs.corners.1, h₂.trans ht.corners.2.2.2⟩

/-- A fiber sequence `a ⟶ x ⟶ b` in a stable quasicategory gives a fiber sequence `x ⟶ b ⟶ c` in
which `c` is a suspension of `a`. -/
theorem exists_rotate (hC : IsStable C) (h : HasFiberSequence f g) :
    ∃ (c : C _⦋0⦌) (k : Edge b c), HasFiberSequence g k ∧ IsSuspension a c := by
  obtain ⟨c, k, hk⟩ := hC.exists_hasFiberSequence_right g
  exact ⟨c, k, hk, h.isSuspension hC hk⟩

/-- A fiber sequence `a ⟶ x ⟶ b` in a stable quasicategory gives a fiber sequence `d ⟶ a ⟶ x` in
which `b` is a suspension of `d`. -/
theorem exists_rotate_back (hC : IsStable C) (h : HasFiberSequence f g) :
    ∃ (d : C _⦋0⦌) (k : Edge d a), HasFiberSequence k f ∧ IsSuspension d b := by
  obtain ⟨d, k, hk⟩ := hC.exists_hasFiberSequence_left f
  exact ⟨d, k, hk, hk.isSuspension hC h⟩

/-- The composite of the two maps of a fiber sequence is the zero map: it agrees with every map
that factors through a zero object. -/
theorem homMk_comp_homMk (h : HasFiberSequence f g) {z : C _⦋0⦌} (hz : IsZero C z)
    (p : mk a ⟶ mk z) (q : mk z ⟶ mk b) : homMk f ≫ homMk g = p ≫ q := by
  obtain ⟨σ, z', p', q', hσ, hs⟩ := h
  have hz' : IsZero C z' := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz' hz
  rw [homMk_comp_eq_of_square hs.left hs.top hs.bottom hs.right,
    hom_ext_of_isZero_right hz p (homMk p' ≫ i.hom), Category.assoc,
    hom_ext_of_isZero_left hz' (i.hom ≫ q) (homMk q')]

/-- If there is only one map from `t` to each of the outer terms of a fiber sequence, then there is
only one map from `t` to the middle term. -/
theorem subsingleton_hom (h : HasFiberSequence f g) (h₀ : Subsingleton (mk t ⟶ mk a))
    (h₁ : Subsingleton (mk t ⟶ mk b)) : Subsingleton (mk t ⟶ mk x) := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  have hz : IsZero C z := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz t
  have key (φ : mk t ⟶ mk x) : ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
    obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right φ
      (homMk e) (Subsingleton.elim _ _)
    exact ⟨χ, hχ⟩
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := key φ
  obtain ⟨χ', rfl⟩ := key ψ
  rw [Subsingleton.elim χ χ']

/-- If the last term of a fiber sequence is a zero object, then its first map is an equivalence. -/
theorem nonempty_iso_of_isZero_right (h : HasFiberSequence f g) (hb : IsZero C b) :
    Nonempty (mk a ≅ mk x) := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  obtain ⟨τ, hτ, h₀, h₁, h₂⟩ := exists_isFiberSequence_of_iso_left hb (Iso.refl (mk x))
  obtain ⟨f', p', g', q', ht⟩ := exists_isSquareWithSides τ
  obtain ⟨i⟩ := nonempty_iso_of_isFiberSequence hσ hτ hs ht (eqToIso (congrArg mk h₁.symm))
    (eqToIso (congrArg mk h₂.symm)) (hom_ext_of_isZero_right (h₂ ▸ hb) _ _)
  exact ⟨i ≪≫ eqToIso (congrArg mk h₀)⟩

end HasFiberSequence

/-- A suspension of a zero object is a zero object. -/
theorem IsSuspension.isZero (hC : IsStable C) (h : IsSuspension t w) (ht : IsZero C t) :
    IsZero C w := by
  obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := exists_isCofiberSequence_of_iso_right ht (Iso.refl (mk t))
  exact isZero_of_nonempty_iso ht
    (nonempty_iso_right hC ⟨σ, hσ, h₁ ▸ ht, h₀, h₂⟩ h (Iso.refl _))

/-- If the first term of a fiber sequence is a zero object, then its second map is an
equivalence. -/
theorem HasFiberSequence.nonempty_iso_of_isZero_left (hC : IsStable C) {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) (ha : IsZero C a) : Nonempty (mk x ≅ mk b) := by
  obtain ⟨c, k, hk, hc⟩ := h.exists_rotate hC
  exact hk.nonempty_iso_of_isZero_right (hc.isZero hC ha)

/-- An object with only one endomorphism in the homotopy category is a zero object. -/
theorem IsStable.isZero_of_subsingleton (hC : IsStable C) (h : Subsingleton (mk t ⟶ mk t)) :
    IsZero C t := by
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_left hz t
  obtain ⟨e'⟩ := nonempty_edge_of_isZero_right hz t
  exact isZero_of_nonempty_iso hz ⟨⟨homMk e, homMk e',
    hom_ext_of_isZero_left hz _ _, Subsingleton.elim _ _⟩⟩

private theorem lift_leftSquareInclusion :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        leftSquareInclusion.{u} =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        outerSquareInclusion := by
  rw [leftSquareInclusion, outerSquareInclusion, CartesianMonoidalCategory.lift_map,
    CartesianMonoidalCategory.lift_map, SSet.const_comp, SSet.const_comp]
  rfl

/-- If there is only one map between suspensions of two objects, then there is only one map between
the objects. -/
theorem IsSuspension.subsingleton_hom_left (hC : IsStable C) {t' w' : C _⦋0⦌}
    (ht : IsSuspension t t') (hw : IsSuspension w w') (h : Subsingleton (mk t' ⟶ mk w')) :
    Subsingleton (mk t ⟶ mk w) := by
  obtain ⟨z₀, hz₀⟩ := hC.1
  obtain ⟨e₀⟩ := nonempty_edge_of_isZero_right hz₀ t
  obtain ⟨e₁⟩ := nonempty_edge_of_isZero_left hz₀ w
  suffices key : ∀ f : Edge t w, homMk f = homMk e₀ ≫ homMk e₁ by
    refine ⟨fun φ ψ ↦ ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f : Edge t w, homMk f = φ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨f', rfl⟩ : ∃ f : Edge t w, homMk f = ψ := exists_edge_of_homotopyCategory_hom ψ
    exact (key f).trans (key f').symm
  intro f
  obtain ⟨k, i, hi⟩ := hC.exists_hasFiberSequence_right f
  obtain ⟨a, j, hj, ha⟩ := hi.exists_rotate hC
  obtain ⟨b, l, hl, hb⟩ := hj.exists_rotate hC
  have hab : Subsingleton (mk a ⟶ mk b) := by
    obtain ⟨α⟩ := ha.nonempty_iso_right hC ht (Iso.refl _)
    obtain ⟨β⟩ := hb.nonempty_iso_right hC hw (Iso.refl _)
    exact (α.homCongr β).subsingleton
  -- It is enough to find a retraction `m` of `i`, up to an equivalence.
  suffices ∃ (w₂ : C _⦋0⦌) (m : Edge k w₂), IsIso (homMk i ≫ homMk m) by
    obtain ⟨w₂, m, hm⟩ := this
    have h₀ := hi.homMk_comp_homMk hz₀ (homMk e₀) (homMk e₁ ≫ homMk i)
    refine (cancel_mono (homMk i ≫ homMk m)).1 ?_
    rw [← Category.assoc, h₀]
    simp only [Category.assoc]
  -- Since `l : a ⟶ b` is zero, `k` is the pullback of `a` and a loop object `w₂` of `b`.
  obtain ⟨O, z, p, q, hO, hOs⟩ := hl
  obtain ⟨w₂, r, R, z', p', q', hR, hRs⟩ := hC.exists_hasFiberSequence_left q
  have hz' : IsZero C z' := hRs.corners.2.2.1 ▸ hR.1
  obtain ⟨u⟩ := nonempty_edge_of_isZero_right hz' a
  obtain ⟨P, -, hP, hP', h₁, h₂⟩ :=
    exists_prism_of_isPullbackSquare hOs.swap hRs hR.2 (Subsingleton.elim (homMk u ≫ homMk q') _)
  obtain ⟨k', m, j', hLs⟩ := exists_isSquareWithSides_of_cospan h₁.symm h₂.symm
  have hj' : j.edge = j'.edge := SSet.yonedaEquiv.symm.injective <| by
    rw [hLs.top, hOs.swap.top, ← hP, ← Category.assoc, ← Category.assoc, lift_leftSquareInclusion]
  obtain rfl : k' = k := (j'.src_eq.symm.trans (congrArg _ hj'.symm)).trans j.src_eq
  obtain ⟨J, z₂, p₂, q₂, hJ, hJs⟩ := hj
  have hz₂ : IsZero C z₂ := hJs.corners.2.2.1 ▸ hJ.1
  refine ⟨w₂, m, ((isPullbackSquare_swap J).2 hJ.2).isIso_homMk_comp
    ((isPullbackSquare_swap _).2 (hP'.2 ((isPullbackSquare_swap O).2 hO.2))) hJs.swap
    (hLs.of_edge_eq rfl hj' rfl rfl).swap ?_⟩
  obtain ⟨i⟩ := nonempty_iso_of_isZero hz₂ hz'
  rw [hom_ext_of_isZero_left hz₂ (homMk q₂ ≫ homMk u) i.hom]
  infer_instance

/-- There is only one map between two objects exactly when there is only one map between their
suspensions. -/
theorem IsSuspension.subsingleton_hom_iff (hC : IsStable C) {t' w' : C _⦋0⦌}
    (ht : IsSuspension t t') (hw : IsSuspension w w') :
    Subsingleton (mk t' ⟶ mk w') ↔ Subsingleton (mk t ⟶ mk w) := by
  refine ⟨ht.subsingleton_hom_left hC hw, fun h ↦ ?_⟩
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have := subsingleton_hom_left (C := C.op) (isStable_op_iff.2 hC)
    ((isSuspension_op_iff hC).2 hw) ((isSuspension_op_iff hC).2 ht)
    (subsingleton_hom_op_iff.2 h)
  exact subsingleton_hom_op_iff.1 this

end HigherAlgebra.Stable
