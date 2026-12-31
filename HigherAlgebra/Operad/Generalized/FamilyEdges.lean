module

public import HigherAlgebra.Operad.Generalized.Families
public import HigherAlgebra.Operad.Generalized.InertProducts
public import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter5.FactorizationLocalization

/-!
# Inert edges in families of ∞-operads

Let `p : O ⟶ C ⊗ N(Fin∗)` be a categorical fibration. We express the conditions on `p` in the
definition of a `C`-family of ∞-operads through the projection `q : O ⟶ N(Fin∗)`.

* Inert morphisms have `p`-coCartesian lifts inside the fibers over `C` if and only if they have
  `q`-coCartesian lifts and `p` preserves inert edges (`hasFiberwiseInertLifts_iff`). In this case
  the inert edges of the family are the inert edges for `q` (`isFamilyInertEdge_iff`).
* The condition on relative products of a family says that every object is a product relative to `p`
  along its `q`-coCartesian edges over the morphisms `ρ N i`
  (`hasInertRelativeProducts_iff_hasInertProducts`).
* If `p` preserves inert edges, then squares of `q`-coCartesian edges over inert squares are limits
  relative to `p` if and only if they are limits relative to `q`
  (`hasRelativeLimitSquares_iff_of_isOperadMap`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherAlgebra.Localization (isEquivalenceEdge_yonedaEquiv_symm_comp_iff)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge horn22LeftConeIsoSquare nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareTopEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open SSet.HomotopyCategory (homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {C O : SSet.{u}} [C.Quasicategory] {p : O ⟶ C ⊗ FinitePointed.nerve.{u}}

/-- An edge of `C ⊗ N(Fin∗)` is inert for the projection to `N(Fin∗)` if and only if its component
in `N(Fin∗)` is inert and its component in `C` is an equivalence. -/
theorem isInertEdge_snd_iff (e : (Δ[1] : SSet.{u}) ⟶ C ⊗ FinitePointed.nerve.{u}) :
    IsInertEdge (snd C FinitePointed.nerve.{u}) e ↔
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        e ≫ snd C FinitePointed.nerve.{u} = nerveEdge f ∧ IsInert f) ∧
      IsEquivalenceEdge (e ≫ fst C FinitePointed.nerve.{u}) :=
  and_congr_right fun _ ↦ isCocartesianEdge_snd_iff e

/-- The inert edges of a family are inert for the projection to `N(Fin∗)`. -/
theorem IsFamilyInertEdge.isInertEdge [InnerFibration p] {e : (Δ[1] : SSet.{u}) ⟶ O}
    (h : IsFamilyInertEdge p e) : IsInertEdge (p ≫ snd C FinitePointed.nerve.{u}) e :=
  ⟨h.2.1, (isCocartesianEdge_comp_iff_of_image p _ e ((isCocartesianEdge_snd_iff _).2 (by
    rw [Category.assoc]; exact h.2.2))).2 h.1⟩

/-- If `p` preserves inert edges, then the inert edges of the family are the edges that are inert
for the projection to `N(Fin∗)`. For fibrations of ∞-operads there is a similar statement,
`IsOperadFibration.isInertEdge_iff`. -/
theorem isFamilyInertEdge_iff [InnerFibration p] (hp : IsOperadMap
    (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p)
    {e : (Δ[1] : SSet.{u}) ⟶ O} :
    IsFamilyInertEdge p e ↔ IsInertEdge (p ≫ snd C FinitePointed.nerve.{u}) e := by
  refine ⟨fun h ↦ h.isInertEdge, fun h ↦ ?_⟩
  have h' := hp.2 e h
  refine ⟨(isCocartesianEdge_comp_iff_of_image p _ e h'.2).1 h.2, h.1, ?_⟩
  have := ((isInertEdge_snd_iff _).1 h').2
  rwa [Category.assoc] at this

omit [C.Quasicategory] in
private theorem exists_edge_eq (f : (Δ[1] : SSet.{u}) ⟶ O) :
    ∃ (x y : O _⦋0⦌) (e : Edge x y), SSet.yonedaEquiv.symm e.edge = f :=
  ⟨_, _, Quasicategories.exists_edge_yonedaEquiv_symm f rfl rfl⟩

/-- Inert morphisms have coCartesian lifts inside the fibers over `C`, considered as edges. -/
theorem HasFiberwiseInertLifts.exists_edge [InnerFibration p] (h : HasFiberwiseInertLifts p)
    {M N : FinitePointed.{u}} {α : M ⟶ N} (hα : IsInert α) {x : O _⦋0⦌}
    (hx : (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ (y : O _⦋0⦌) (e : Edge x y),
      IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) e α ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ∧
        SSet.yonedaEquiv.symm e.edge ≫ p ≫ fst C FinitePointed.nerve.{u} =
          SSet.const ((p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x) := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := h _ M N α hα x rfl hx
  obtain ⟨x', y, e, rfl⟩ := exists_edge_eq f
  obtain rfl : x' = x := const_vertex_injective (by
    rw [← hf, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  have h' : IsFamilyInertEdge p (SSet.yonedaEquiv.symm e.edge) :=
    ⟨h₃, ⟨M, N, α, h₂, hα⟩, by rw [h₁]; exact HigherToposTheory.isEquivalenceEdge_const _⟩
  exact ⟨_, e, ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 h₂, h'.isInertEdge.2⟩, h₃, h₁⟩

variable [O.Quasicategory]

/-- Let `p` be a categorical fibration. Inert morphisms have coCartesian lifts inside the fibers
over `C` if and only if they have coCartesian lifts for the projection to `N(Fin∗)` and `p`
preserves inert edges. -/
theorem hasFiberwiseInertLifts_iff (hp : IsCategoricalFibration p) : HasFiberwiseInertLifts p ↔
    HasInertLifts (p ≫ snd C FinitePointed.nerve.{u}) ∧ IsOperadMap
      (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  constructor
  · intro h
    refine ⟨fun M N f hf x hx ↦ ?_, rfl, fun e he ↦ ?_⟩
    · obtain ⟨y, e, he, -⟩ := h.exists_edge hf hx
      exact ⟨y, e, he⟩
    · obtain ⟨x, y, e, rfl⟩ := exists_edge_eq e
      obtain ⟨M, N, f, hf, he⟩ := isInertEdge_iff.1 he
      obtain ⟨y', d, hd, hd', hdC⟩ := h.exists_edge hf he.1.source
      obtain ⟨k, hk, ⟨τ⟩, -⟩ := hd.exists_invStruct he
      refine (isInertEdge_snd_iff _).2 ⟨⟨M, N, f, (symm_edge_comp_eq_nerveEdge_iff _ _).2 he.1, hf⟩,
        ?_⟩
      rw [Category.assoc, isEquivalenceEdge_yonedaEquiv_symm_comp_iff, ← homMk_comp_homMk (τ.map _)]
      have h₁ := (isEquivalenceEdge_yonedaEquiv_symm_comp_iff d
        (p ≫ fst C FinitePointed.nerve.{u})).1 (by
        rw [hdC]
        exact HigherToposTheory.isEquivalenceEdge_const _)
      have h₂ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct
        (k.map (p ≫ fst C FinitePointed.nerve.{u}))).2 (hk.map fun I ↦ I.map _)
      infer_instance
  · rintro ⟨h, h'⟩ c₀ M N α hα x rfl hM
    let g : (Δ[1] : SSet.{u}) ⟶ C ⊗ FinitePointed.nerve.{u} :=
      lift (SSet.const ((p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x)) (nerveEdge α)
    obtain ⟨x', y, d, hd⟩ := exists_edge_eq g
    obtain rfl : x' = p.app _ x := const_vertex_injective (by
      rw [← SSet.yonedaEquiv_symm_zero x', ← d.δ_one_yonedaEquiv_symm, hd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.const_comp]
        rfl
      · rw [Category.assoc, lift_snd, δ_one_nerveEdge, SSet.const_comp]
        exact congrArg _ hM.symm)
    obtain ⟨y', e, he, he'⟩ := IsOperadFibration.exists_inertLift ⟨h', hp⟩ h x d (by
      rw [hd]
      refine (isInertEdge_snd_iff _).2 ⟨⟨M, N, α, lift_snd _ _, hα⟩, ?_⟩
      rw [lift_fst]
      exact HigherToposTheory.isEquivalenceEdge_const _)
    have he₁ : SSet.yonedaEquiv.symm e.edge ≫ p = g := by
      rw [SSet.yonedaEquiv_symm_comp, he', hd]
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, ?_, ((isFamilyInertEdge_iff h').2 he).1⟩
    · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · rw [reassoc_of% he₁, lift_fst]
    · rw [reassoc_of% he₁, lift_snd]

/-- The product condition for a family, in terms of the projection to `N(Fin∗)`. Suppose that inert
morphisms have coCartesian lifts inside the fibers over `C`. Then inert edges over the morphisms
`ρ N i` inside the fibers form products relative to `p` if and only if all coCartesian edges over
these morphisms do. -/
theorem hasInertRelativeProducts_iff_hasInertProducts [InnerFibration p]
    (h : HasFiberwiseInertLifts p) (hp : IsOperadMap
      (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p) :
    HasInertRelativeProducts p ↔ HasInertProducts p (p ≫ snd C FinitePointed.nerve.{u}) := by
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  rw [hasInertRelativeProducts_iff]
  constructor
  · intro h' N x hx z e he
    choose y d hd hd' hdC using fun i ↦ h.exists_edge (FinitePointed.isInert_ρ N i) hx
    refine (isRelativeProduct_iff_of_isCocartesianLift hd he).1 (h' _ N x _ rfl hx fun i ↦
      ⟨by rw [(d i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero], hdC i,
        (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hd i).1, (isFamilyInertEdge_iff hp).2
          (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hd i⟩)⟩)
  · intro h' c₀ N x f _ hN hf
    have key (i) : ∃ (z : O _⦋0⦌) (e : Edge x z), SSet.yonedaEquiv.symm e.edge = f i := by
      obtain ⟨x', z, e, he⟩ := exists_edge_eq (f i)
      obtain rfl : x' = x := const_vertex_injective (by
        rw [← (hf i).1, ← he, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
      exact ⟨z, e, he⟩
    choose z e he using key
    obtain rfl : (fun i ↦ SSet.yonedaEquiv.symm (e i).edge) = f := funext he
    exact h' N x hN z e fun i ↦ ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (hf i).2.2.1,
      ((isFamilyInertEdge_iff hp).1 (hf i).2.2.2).2⟩

omit [O.Quasicategory] in
private theorem isRelativeLimitDiagram_iff_of_isInert [InnerFibration p] (hp : IsOperadMap
    (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O}
    (h₀ : IsInertEdge (p ≫ snd C FinitePointed.nerve.{u}) (squareTopEdge σ))
    (h₁ : IsInertEdge (p ≫ snd C FinitePointed.nerve.{u}) (squareBottomEdge σ)) :
    IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ σ) ↔
      IsRelativeLimitDiagram (p ≫ snd C FinitePointed.nerve.{u})
        (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have e : (horn22LeftConeIsoSquare.hom ≫ σ) ≫ p = horn22LeftConeIsoSquare.hom ≫ σ ≫ p :=
    Category.assoc _ _ _
  have h : IsRelativeLimitDiagram (snd C FinitePointed.nerve.{u})
      (horn22LeftConeIsoSquare.hom ≫ σ ≫ p) := by
    apply isRelativeLimitDiagram_snd_of_isEquivalenceEdge
    · rw [Category.assoc]
      exact ((isFamilyInertEdge_iff hp).2 h₀).2.2
    · rw [Category.assoc]
      exact ((isFamilyInertEdge_iff hp).2 h₁).2.2
  exact isRelativeLimitDiagram_iff_comp p _
    ((congrArg (IsRelativeLimitDiagram (snd C FinitePointed.nerve.{u})) e).mpr h)

omit [O.Quasicategory] in
/-- If `p` preserves inert edges, then inert squares are limits relative to `p` if and only if they
are limits relative to the projection to `N(Fin∗)`. -/
theorem hasRelativeLimitSquares_iff_of_isOperadMap [InnerFibration p] (hp : IsOperadMap
    (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p) :
    HasRelativeLimitSquares p (p ≫ snd C FinitePointed.nerve.{u}) ↔ HasRelativeLimitSquares
      (p ≫ snd C FinitePointed.nerve.{u}) (p ≫ snd C FinitePointed.nerve.{u}) := by
  have key {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'}
      (H : FinitePointed.IsInertPushoutSquare f g h k)
      {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}} {σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O}
      (hσ : IsSquareOf f g h k σ) (hσ' : σ' ≫ p ≫ snd C FinitePointed.nerve.{u} = σ)
      (h₁ : IsCocartesianEdge (p ≫ snd C FinitePointed.nerve.{u}) (squareTopEdge σ'))
      (h₄ : IsCocartesianEdge (p ≫ snd C FinitePointed.nerve.{u}) (squareBottomEdge σ')) :=
    isRelativeLimitDiagram_iff_of_isInert hp (σ := σ')
      ⟨⟨M, N, f, by rw [← hσ.1, ← hσ']; exact Category.assoc _ _ _, H.2.1⟩, h₁⟩
      ⟨⟨M', N', k, by rw [← hσ.2.2.2, ← hσ']; exact Category.assoc _ _ _, H.2.2.2.2.1⟩, h₄⟩
  constructor
  · intro h M N M' N' f g h' k H σ σ' hσ hσ' h₁ h₂ h₃ h₄
    exact (key H hσ hσ' h₁ h₄).1 (h M N M' N' f g h' k H σ σ' hσ hσ' h₁ h₂ h₃ h₄)
  · intro h M N M' N' f g h' k H σ σ' hσ hσ' h₁ h₂ h₃ h₄
    exact (key H hσ hσ' h₁ h₄).2 (h M N M' N' f g h' k H σ σ' hσ hσ' h₁ h₂ h₃ h₄)

end HigherAlgebra.Operad
