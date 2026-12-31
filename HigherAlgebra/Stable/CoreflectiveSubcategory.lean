module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-!
# Truncation pairs from exact fully faithful functors

Let `F : C ⟶ E` be an exact and fully faithful functor between stable quasicategories. Suppose that
every object `x` of `E` has a map `F c ⟶ x` through which each map `F z ⟶ x` factors uniquely in
the homotopy category. We show that the image of `F` and the objects without nonzero maps from it
are a truncation pair.

The point is that the cofiber `w` of `F c ⟶ x` has no nonzero maps from the image of `F`. Take the
map `F y ⟶ w` with the factorization property and form the pullback `p` of `x ⟶ w ⟵ F y`. It is the
middle term of a fiber sequence `F c ⟶ p ⟶ F y`, so it is in the image of `F` up to equivalence.
Hence `p ⟶ x` factors through `F c`, and `p ⟶ F y` is zero. So `F c ⟶ p` is an equivalence, and its
cofiber `F y` is zero.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory] {F : C ⟶ E}

/-- The cofiber of an equivalence is zero. -/
private theorem isZero_of_isIso (hC : IsStable C) {a x b : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (hfg : HasFiberSequence f g) (hf : IsIso (homMk f)) : IsZero C b := by
  have hf : IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) :=
    isIso_homMk_of_edge_eq f (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge)))
      (Equiv.apply_symm_apply _ _).symm hf
  obtain ⟨σ, o, p, q, hσ, hs⟩ := hfg
  have ho : IsZero C o := hs.corners.2.2.1 ▸ hσ.1
  have h : IsEquivalenceEdge (SSet.ι₁ ≫ σ) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ (hs.left ▸ hf)).1
      ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2
  have : IsIso (homMk q) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))) q
      ((congrArg SSet.yonedaEquiv hs.right).symm.trans (Equiv.apply_symm_apply _ _)) h
  exact isZero_of_nonempty_iso ho ⟨asIso (homMk q)⟩

/-- The pullback of a fiber sequence `a ⟶ x ⟶ b` along a map `y ⟶ b` is a fiber sequence
`a ⟶ p ⟶ y`, and the composite `a ⟶ p ⟶ x` is the given map. -/
theorem HasFiberSequence.exists_pullback (hC : IsStable C) {a x b y : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) (e : Edge y b) :
    ∃ (p : C _⦋0⦌) (i : Edge a p) (q : Edge p y) (r : Edge p x), HasFiberSequence i q ∧
      homMk i ≫ homMk r = homMk f ∧ homMk r ≫ homMk g = homMk q ≫ homMk e := by
  obtain ⟨O, o, s, t, hO, hO'⟩ := h
  have ho : IsZero C o := hO'.corners.2.2.1 ▸ hO.1
  obtain ⟨p, r, q, R, hR, hR'⟩ := hC.exists_isPullbackSquare g e
  obtain ⟨k⟩ := nonempty_edge_of_isZero_left ho y
  obtain ⟨P, h₁, h₂, h₃, h₄, h₅⟩ := exists_prism_of_isPullbackSquare (bc := k) hO' hR' hR
    (hom_ext_of_isZero_left ho _ _)
  obtain ⟨x', i, j, hs⟩ := exists_isSquareWithSides_of_cospan h₄.symm h₅.symm
  have hx : x' = a := by
    rw [← hs.corners.1, ← hO'.corners.1, ← h₂]
    rfl
  subst hx
  refine ⟨p, i, q, r, ⟨_, o, j, k, ⟨hs.corners.2.2.1.symm ▸ ho, h₃.2 hO.2⟩, hs⟩, ?_, ?_⟩
  · let T : (Δ[2] : SSet.{u}) ⟶ C :=
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P
    refine SSet.HomotopyCategory.homMk_comp_homMk (.mk (SSet.yonedaEquiv T) ?_ ?_ ?_)
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply, hs.left]
      rfl
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply, hR'.left, ← h₁]
      rfl
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply, hO'.left, ← h₂]
      rfl
  · exact hR'.homMk_comp_eq

/-- A map whose composition with the second map of a fiber sequence is zero factors through the
first map. -/
private theorem HasFiberSequence.exists_comp_homMk_eq {a x b t z : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) (φ : mk t ⟶ mk x) (hz : IsZero C z)
    (p : mk t ⟶ mk z) (q : mk z ⟶ mk b) (hφ : φ ≫ homMk g = p ≫ q) :
    ∃ χ : mk t ⟶ mk a, χ ≫ homMk f = φ := by
  obtain ⟨σ, o, r, s, hσ, hs⟩ := h
  have ho : IsZero C o := hs.corners.2.2.1 ▸ hσ.1
  obtain ⟨i⟩ := nonempty_edge_of_isZero_left hz o
  have e : φ ≫ homMk g = (p ≫ homMk i) ≫ homMk s := by
    rw [hφ, Category.assoc]
    exact congrArg _ (hom_ext_of_isZero_left hz _ _)
  obtain ⟨χ, hχ, -⟩ := hσ.2.exists_hom hs.left hs.top hs.bottom hs.right φ _ e
  exact ⟨χ, hχ⟩

/-- The middle term of a fiber sequence is in the image of an exact fully faithful functor if the
other two terms are. -/
private theorem exists_iso_middle (hC : IsStable C) (hE : IsStable E) (hF : IsExact F)
    (hff : (mapHomotopyCategory F).Full) {x y : C _⦋0⦌} {p : E _⦋0⦌}
    {f : Edge (F.app (op ⦋0⦌) x) p} {g : Edge p (F.app (op ⦋0⦌) y)} (h : HasFiberSequence f g) :
    ∃ z, Nonempty (mk (F.app (op ⦋0⦌) z) ≅ mk p) := by
  obtain ⟨c, k, hk, hs⟩ := h.exists_rotate hE
  obtain ⟨w, hw⟩ := hC.exists_isSuspension x
  obtain ⟨g', k', h'⟩ := hk.exists_replace_ends ⟨Iso.refl _⟩
    (hs.nonempty_iso_right hE (hw.map hC hE hF) (Iso.refl _))
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory F).map_surjective (X := mk y) (Y := mk w) (homMk k')
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨z, j, hj⟩ := hC.exists_hasFiberSequence_left φ
  obtain ⟨σ, _, _, _, hσ, hσ'⟩ := hj.map hF
  obtain ⟨τ, _, _, _, hτ, hτ'⟩ := h'
  exact ⟨z, nonempty_iso_of_isFiberSequence hσ hτ hσ' hτ' (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (hφ.trans (Category.id_comp _).symm))⟩

/-- Let `F` be an exact and fully faithful functor between stable quasicategories. Suppose that
every object `x` has a map `F c ⟶ x` through which every map `F z ⟶ x` factors uniquely in the
homotopy category. Then the cofiber of such a map has no nonzero maps from the image of `F`. -/
theorem IsExact.subsingleton_hom_of_hasFiberSequence (hC : IsStable C) (hE : IsStable E)
    (hF : IsExact F) (hff : Nonempty (mapHomotopyCategory F).FullyFaithful)
    (h : ∀ x : E _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) c) x), ∀ z : C _⦋0⦌,
      Function.Bijective
        fun φ : mk (F.app (op ⦋0⦌) z) ⟶ mk (F.app (op ⦋0⦌) c) ↦ φ ≫ homMk e)
    {c : C _⦋0⦌} {x w : E _⦋0⦌} {e : Edge (F.app (op ⦋0⦌) c) x} {g : Edge x w}
    (hg : HasFiberSequence e g) (he : ∀ z : C _⦋0⦌, Function.Bijective
      fun φ : mk (F.app (op ⦋0⦌) z) ⟶ mk (F.app (op ⦋0⦌) c) ↦ φ ≫ homMk e) (z : C _⦋0⦌) :
    Subsingleton (mk (F.app (op ⦋0⦌) z) ⟶ mk w) := by
  obtain ⟨hff⟩ := hff
  have := hff.full
  obtain ⟨y, e', he'⟩ := h w
  obtain ⟨p, i, q, r, hiq, hir, hrq⟩ := hg.exists_pullback hE e'
  obtain ⟨o, ho⟩ := hE.1
  obtain ⟨d, ⟨j⟩⟩ := exists_iso_middle hC hE hF this hiq
  obtain ⟨s⟩ := nonempty_edge_of_isZero_right ho (F.app (op ⦋0⦌) c)
  obtain ⟨t⟩ := nonempty_edge_of_isZero_left ho w
  have hz : homMk e ≫ homMk g = homMk s ≫ homMk t := hg.homMk_comp_homMk ho _ _
  -- The map `r` factors through `e`.
  obtain ⟨χ, hχ⟩ := (he d).2 (j.hom ≫ homMk r)
  have hχ' : (j.inv ≫ χ) ≫ homMk e = homMk r := by
    rw [Category.assoc, show χ ≫ homMk e = _ from hχ, Iso.inv_hom_id_assoc]
  -- Hence the map `q` is zero.
  obtain ⟨v⟩ := nonempty_edge_of_isZero_left ho (F.app (op ⦋0⦌) y)
  have hq : homMk q = (j.inv ≫ χ ≫ homMk s) ≫ homMk v := by
    rw [← cancel_epi j.hom]
    refine (he' d).1 ?_
    change (j.hom ≫ homMk q) ≫ homMk e' = (j.hom ≫ (j.inv ≫ χ ≫ homMk s) ≫ homMk v) ≫ homMk e'
    rw [Category.assoc, ← hrq, ← hχ']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hz]
    exact congrArg (fun m ↦ χ ≫ homMk s ≫ m) (hom_ext_of_isZero_left ho _ _)
  -- Hence `i` has a right inverse on the other side, and it is an isomorphism.
  obtain ⟨μ, hμ⟩ := hiq.exists_comp_homMk_eq (𝟙 _) ho _ _ ((Category.id_comp _).trans hq)
  have hμ' : homMk i ≫ μ = 𝟙 _ := by
    refine (he c).1 ?_
    change (homMk i ≫ μ) ≫ homMk e = 𝟙 _ ≫ homMk e
    rw [Category.id_comp, ← hir, Category.assoc, ← Category.assoc μ, hμ, Category.id_comp]
  have hy : IsZero E (F.app (op ⦋0⦌) y) := isZero_of_isIso hE hiq ⟨μ, hμ', hμ⟩
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (he' z).2 φ
  obtain ⟨ψ, rfl⟩ := (he' z).2 ψ
  exact congrArg (· ≫ homMk e') (hom_ext_of_isZero_right hy φ ψ)

/-- Let `F` be an exact and fully faithful functor between stable quasicategories. Suppose that
every object `x` has a map `F c ⟶ x` through which every map `F z ⟶ x` factors uniquely in the
homotopy category. Then the image of `F` and the objects without nonzero maps from it are a
truncation pair. -/
theorem IsExact.isTruncationPair (hC : IsStable C) (hE : IsStable E) (hF : IsExact F)
    (hff : Nonempty (mapHomotopyCategory F).FullyFaithful)
    (h : ∀ x : E _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) c) x), ∀ z : C _⦋0⦌,
      Function.Bijective
        fun φ : mk (F.app (op ⦋0⦌) z) ⟶ mk (F.app (op ⦋0⦌) c) ↦ φ ≫ homMk e) :
    IsTruncationPair (fun x ↦ ∃ c, Nonempty (mk (F.app (op ⦋0⦌) c) ≅ x))
      (fun x ↦ ∀ z, Subsingleton (mk (F.app (op ⦋0⦌) z) ⟶ x)) where
  isClosedUnderIsomorphisms_left := ⟨fun i ⟨c, ⟨j⟩⟩ ↦ ⟨c, ⟨j ≪≫ i⟩⟩⟩
  isClosedUnderIsomorphisms_right := ⟨fun i hx z ↦
    have := hx z
    (Iso.homCongr (Iso.refl _) i.symm).subsingleton⟩
  left_of_isSuspension {x y} hs := by
    rintro ⟨c, i⟩
    obtain ⟨d, hd⟩ := hC.exists_isSuspension c
    exact ⟨d, IsSuspension.nonempty_iso_right hE (hd.map hC hE hF) hs i.some⟩
  right_of_isSuspension {x y} hs hy z := by
    obtain ⟨d, hd⟩ := hC.exists_isSuspension z
    exact IsSuspension.subsingleton_hom_left hE (hd.map hC hE hF) hs (hy d)
  subsingleton_hom {x y} := by
    rintro ⟨c, ⟨i⟩⟩ hy
    have := hy c
    exact (Iso.homCongr i.symm (Iso.refl _)).subsingleton
  exists_hasFiberSequence x := by
    obtain ⟨c, e, he⟩ := h x
    obtain ⟨w, g, hg⟩ := hE.exists_hasFiberSequence_right e
    exact ⟨_, w, e, g, hg, ⟨c, ⟨Iso.refl _⟩⟩,
      hF.subsingleton_hom_of_hasFiberSequence hC hE hff h hg he⟩

end HigherAlgebra.Stable
