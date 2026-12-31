module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.LocalizedCofibers
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter6.TruncationFiniteProducts

/-!
# Exact functors and truncations

Let `(A, B)` and `(A', B')` be truncation pairs on stable quasicategories `C` and `D`, with
truncation functors `L` and `L'` onto the full subcategories on `B` and `B'`. Let `F : C ⟶ D` be an
exact functor that carries the objects of `A` to objects of `A'`. We show that `F` carries the edges
inverted by `L` to edges inverted by `L'` (`IsExact.isEquivalenceEdge_comp_leftAdjoint`). It is not
necessary that `F` carries `B` to `B'`.

By naturality of the unit it is enough to consider the edges `x ⟶ L x`. Such an edge is the second
map of a fiber sequence `a ⟶ x ⟶ b` with `a` in `A`. The functor `F` preserves this fiber sequence,
and `F a` belongs to `A'`. In a fiber sequence whose first term belongs to `A'` the second map is
inverted by all objects of `B'`.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {A B : ObjectProperty C.HomotopyCategory} {A' B' : ObjectProperty D.HomotopyCategory}
  {L : C ⟶ (fullSubcategory C B : SSet.{u})} {L' : D ⟶ (fullSubcategory D B' : SSet.{u})}

/-- An exact functor that carries the first class of a truncation pair to the first class of another
one carries the edges inverted by the truncation functor to edges inverted by the truncation
functor. -/
theorem IsExact.isEquivalenceEdge_comp_leftAdjoint (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D}
    (hF : IsExact F) (h : IsTruncationPair A B) (h' : IsTruncationPair A' B')
    (hA : ∀ x : C _⦋0⦌, A (mk x) → A' (mk (F.app (op ⦋0⦌) x)))
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι)
    (hL' : IsQuasicategoryLeftAdjoint L' (fullSubcategory D B').ι) {e : (Δ[1] : SSet.{u}) ⟶ C}
    (he : IsEquivalenceEdge (e ≫ L ≫ (fullSubcategory C B).ι)) :
    IsEquivalenceEdge ((e ≫ F) ≫ L' ≫ (fullSubcategory D B').ι) := by
  have := h.isClosedUnderIsomorphisms_right
  have := h'.isClosedUnderIsomorphisms_right
  have hl := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL
  have hl' := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL'
  have hB := essentialImageProperty_of_leftAdjoint_fullSubcategory hL
  have hB' := essentialImageProperty_of_leftAdjoint_fullSubcategory hL'
  let M := F ≫ L' ≫ (fullSubcategory D B').ι
  -- It is enough to consider localization morphisms.
  suffices H : ∀ k : (Δ[1] : SSet.{u}) ⟶ C, IsLocalizationMorphism B k →
      IsEquivalenceEdge (k ≫ M) by
    have key := (Localization.invertsFamilies_iff_units (J := PUnit.{u + 1}) (C := fun _ ↦ C)
      (fun _ ↦ L ≫ (fullSubcategory C B).ι) (fun _ ↦ hl) (Pi.π _ PUnit.unit ≫ M)).2
        fun g hg ↦ by
          rw [Pi.lift_comp_π_assoc]
          exact H _ (hB ▸ hg PUnit.unit)
    have := key (fun _ ↦ e) fun _ ↦ he
    rwa [Pi.lift_comp_π_assoc] at this
  intro k hk
  obtain ⟨x, y, k, rfl⟩ : ∃ (x y : C _⦋0⦌) (k' : Edge x y), SSet.yonedaEquiv.symm k'.edge = k :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv k), Equiv.symm_apply_apply _ _⟩
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x
  have hg := h.isLocalizationMorphism hC hfg ha hb
  have hy : B (mk y) := ((isLocalizationMorphism_iff_isIso_precompose_edge B k).1 hk).1
  -- The two localizations of `x` differ by an isomorphism.
  obtain ⟨φ, hφ : homMk g ≫ φ = homMk k⟩ := (hg.bijective_homMk_comp hy).2 (homMk k)
  obtain ⟨ψ, hψ : homMk k ≫ ψ = homMk g⟩ := (hk.bijective_homMk_comp hb).2 (homMk g)
  have : IsIso φ := ⟨ψ, (hg.bijective_homMk_comp hb).1 (by
      change homMk g ≫ φ ≫ ψ = homMk g ≫ 𝟙 _
      rw [reassoc_of% hφ, hψ, Category.comp_id]), (hk.bijective_homMk_comp hy).1 (by
      change homMk k ≫ ψ ≫ φ = homMk k ≫ 𝟙 _
      rw [reassoc_of% hψ, hφ, Category.comp_id])⟩
  have hgF : IsEquivalenceEdge (SSet.yonedaEquiv.symm (g.map F).edge ≫
      L' ≫ (fullSubcategory D B').ι) := by
    rw [Localization.isEquivalenceEdge_iff_invertedBy_essentialImage hl', hB']
    exact (hfg.map hF).mem_arrowsInvertedBy hD fun _ hz ↦
      h'.isWeaklyContractible_leftMappingSpace hD (hA _ ha) hz
  have hg' : IsIso (homMk (g.map M)) := by
    refine isIso_homMk_of_edge_eq _ _ ?_ hgF
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  have hk' : IsIso (homMk (k.map M)) := by
    have : homMk (k.map M) = homMk (g.map M) ≫ (mapHomotopyCategory M).map φ :=
      (congrArg (mapHomotopyCategory M).map hφ).symm.trans (Functor.map_comp _ _ _)
    exact this ▸ IsIso.comp_isIso' hg' ((mapHomotopyCategory M).map_isIso φ)
  have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫ M) = (k.map M).edge :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  exact isIso_homMk_of_edge_eq _ _ e.symm hk'

end HigherAlgebra.Stable
