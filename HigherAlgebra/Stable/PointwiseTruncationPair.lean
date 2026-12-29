module

import HigherAlgebra.Stable.Evaluation
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Quasicategories.LocalizationFamilies
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter6.LocalizationIntersection

/-!
# Pointwise truncation of functors

Let `C` be a stable quasicategory and `K` a quasicategory. Let `(A k, B k)` be a truncation pair on
`C` for each object `k` of `K`, such that `B l ≤ B k` whenever there is a map `k ⟶ l`. We show that
the functors `F : K ⟶ C` with `F k` in `A k` for all `k` and those with `F k` in `B k` for all `k`
form a truncation pair on `Fun(K, C)`.

The localizations `x ⟶ L k x` with respect to `B k` are natural in `k` and `x`. This gives a
functor `F ↦ L F` on `Fun(K, C)` with `(L F) k = L k (F k)` and a natural transformation `F ⟶ L F`.
The fiber of `F ⟶ L F` lies in the first class. If `F` is in the first class, then `L F` is zero. If
`G` is in the second class, then `G ⟶ L G` is an isomorphism. So each map `F ⟶ G` factors through
zero, by naturality.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C K : SSet.{u}} [C.Quasicategory]

/-- The first term of a fiber sequence is in the first class of a truncation pair if the second map
is a localization with respect to the second class. -/
theorem IsTruncationPair.left_of_isLocalizationMorphism (hC : IsStable C)
    {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B) {a x b : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g)
    (hg : IsLocalizationMorphism B (SSet.yonedaEquiv.symm g.edge)) : A (mk a) := by
  obtain ⟨a', b', f', g', hfg', ha', hb'⟩ := h.exists_hasFiberSequence x
  obtain ⟨m, hm, hgm⟩ := (h.isLocalizationMorphism hC hfg' ha' hb').exists_isIso_comp hg
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg'
  obtain ⟨τ, z', p', q', hτ, ht⟩ := hfg
  obtain ⟨i⟩ := nonempty_iso_of_isFiberSequence hσ hτ hs ht (Iso.refl _) (asIso (homMk m))
    (by rw [asIso_hom, hgm, Iso.refl_hom, Category.id_comp])
  exact h.isClosedUnderIsomorphisms_left.of_iso i ha'

/-- The functors whose value at each vertex `k` lies in the class `A k`. -/
@[expose] def pointwiseProperty (A : K _⦋0⦌ → ObjectProperty C.HomotopyCategory) :
    ObjectProperty ((ihom K).obj C).HomotopyCategory := fun X ↦
  ∀ k, A k ((SSet.mapHomotopyCategory (evalAtVertex k C)).obj X)

/-- A natural transformation from the identity of `C` in a parameter `k` acts on functors. -/
private noncomputable def action (h : (K ⊗ C) ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    (ihom K).obj C ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry ((α_ _ _ _).inv ≫ lift (fst K _) ((ihom.ev K).app C) ▷ _ ≫ h)

omit [C.Quasicategory] in
private theorem ι₀_action {L : K ⊗ C ⟶ C} (η : SSet.Homotopy (snd K C) L) :
    SSet.ι₀ ≫ action η.h = 𝟙 _ := by
  apply uncurry_injective
  have h : K ◁ SSet.ι₀ ≫ (α_ K ((ihom K).obj C) (Δ[1] : SSet.{u})).inv ≫
      lift (fst K _) ((ihom.ev K).app C) ▷ _ = lift (fst K _) ((ihom.ev K).app C) ≫ SSet.ι₀ := rfl
  rw [uncurry_natural_left, action, uncurry_curry, uncurry_id_eq_ev, reassoc_of% h]
  exact (congrArg (lift (fst K _) ((ihom.ev K).app C) ≫ ·) η.h₀).trans
    (CartesianMonoidalCategory.lift_snd _ _)

omit [C.Quasicategory] in
private theorem lift_action (h : (K ⊗ C) ⊗ (Δ[1] : SSet.{u}) ⟶ C) (F : ((ihom K).obj C) _⦋0⦌)
    (k : K _⦋0⦌) : (lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u})) ≫ action h) ≫ evalAtVertex k C =
      lift (SSet.const (k, (evalAtVertex k C).app (op ⦋0⦌) F)) (𝟙 _) ≫ h := by
  have h' : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ K ◁ lift (SSet.const F) (𝟙 _) ≫
      (α_ K ((ihom K).obj C) (Δ[1] : SSet.{u})).inv ≫ lift (fst K _) ((ihom.ev K).app C) ▷ _ =
        lift (SSet.const (k, (evalAtVertex k C).app (op ⦋0⦌) F)) (𝟙 _) := by
    have h₁ : lift (SSet.const k) (SSet.const F) ≫ (ihom.ev K).app C =
        (SSet.const ((evalAtVertex k C).app (op ⦋0⦌) F) : (Δ[1] : SSet.{u}) ⟶ C) := by
      rw [← SSet.const_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
    refine Eq.trans (b := lift (lift (SSet.const k)
      (lift (SSet.const k) (SSet.const F) ≫ (ihom.ev K).app C)) (𝟙 _)) rfl ?_
    rw [h₁]
    rfl
  rw [comp_evalAtVertex, uncurry_natural_left, action, uncurry_curry]
  simp only [← Category.assoc] at h' ⊢
  rw [h']

variable [K.Quasicategory] {A B : K _⦋0⦌ → ObjectProperty C.HomotopyCategory}

/-- The transformation from a functor to its pointwise truncation. -/
private theorem exists_transformation (hC : IsStable C) (h : ∀ k, IsTruncationPair (A k) (B k))
    (hB : ∀ {k l : K _⦋0⦌}, Edge k l → B l ≤ B k) :
    ∃ (T : (ihom K).obj C ⟶ (ihom K).obj C) (η : SSet.Homotopy (𝟙 _) T),
      ∀ (F : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌), IsLocalizationMorphism (B k)
        (SSet.yonedaEquiv.symm ((homEdge η F).map (evalAtVertex k C)).edge) := by
  obtain ⟨L, η, hη⟩ := exists_homotopy_isLocalizationMorphism (B := B)
    (fun k ↦ (h k).isClosedUnderIsomorphisms_right) hB fun k ↦ (h k).isReflectiveSubcategory hC
  let ζ : SSet.Homotopy (𝟙 ((ihom K).obj C)) (SSet.ι₁ ≫ action η.h) :=
    ⟨action η.h, ι₀_action η, rfl,
      ((SSet.Subcomplex.isInitialBot (X := (ihom K).obj C)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  refine ⟨_, ζ, fun F k ↦ ?_⟩
  have e : SSet.yonedaEquiv.symm ((homEdge ζ F).map (evalAtVertex k C)).edge =
      SSet.yonedaEquiv.symm (homEdge η (k, (evalAtVertex k C).app (op ⦋0⦌) F)).edge :=
    (yonedaEquiv_symm_edge_map _ _).trans ((congrArg (· ≫ evalAtVertex k C)
      (homEdge_yoneda ζ F)).trans ((lift_action η.h F k).trans (homEdge_yoneda η _).symm))
  exact e ▸ hη k ((evalAtVertex k C).app (op ⦋0⦌) F)

/-- **Pointwise truncation of functors.** Let `(A k, B k)` be truncation pairs on a stable
quasicategory `C` for the objects `k` of a quasicategory `K`, with `B l ≤ B k` for each map
`k ⟶ l`. The functors with values in the classes `A k` and those with values in the classes `B k`
form a truncation pair on the functor quasicategory. -/
theorem isTruncationPair_pointwiseProperty (hC : IsStable C)
    (h : ∀ k, IsTruncationPair (A k) (B k)) (hB : ∀ {k l : K _⦋0⦌}, Edge k l → B l ≤ B k) :
    IsTruncationPair (C := (ihom K).obj C) (pointwiseProperty A) (pointwiseProperty B) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  have hE : IsStable ((ihom K).obj C) := hC.functorCategory K
  have hev (k : K _⦋0⦌) := isExact_evalAtVertex hC k
  obtain ⟨T, η, hη⟩ := exists_transformation hC h hB
  refine ⟨⟨fun i hX k ↦ ?_⟩, ⟨fun i hX k ↦ ?_⟩, fun hs hx k ↦ ?_, fun hs hx k ↦ ?_,
    fun {x y} hx hy ↦ ?_, fun x ↦ ?_⟩
  · exact (h k).isClosedUnderIsomorphisms_left.of_iso ((SSet.mapHomotopyCategory _).mapIso i) (hX k)
  · exact (h k).isClosedUnderIsomorphisms_right.of_iso ((SSet.mapHomotopyCategory _).mapIso i)
      (hX k)
  · exact (h k).left_of_isSuspension (hs.map hE hC (hev k)) (hx k)
  · exact (h k).right_of_isSuspension (hs.map hE hC (hev k)) (hx k)
  · have hyi : IsIso (homMk (homEdge η y)) :=
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦
        (hη y k).isIso_homMk_of_mem (hy k)
    have hxz : IsZero ((ihom K).obj C) (T.app (op ⦋0⦌) x) :=
      (isZero_functionSpace_iff hC _).2 fun k ↦ by
        have := (h k).subsingleton_hom (hx k) (hη x k).prop_target
        exact hC.isZero_of_subsingleton
          ⟨fun _ _ ↦ ((hη x k).bijective_homMk_comp (hη x k).prop_target).1 (this.elim _ _)⟩
    refine ⟨fun φ ψ ↦ ?_⟩
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    refine (cancel_mono (homMk (homEdge η y))).1 ?_
    exact (homEdge_naturality η e).trans ((congrArg (homMk (homEdge η x) ≫ ·)
      (hom_ext_of_isZero_left hxz _ _)).trans (homEdge_naturality η e').symm)
  · obtain ⟨a, f, hf⟩ := hE.exists_hasFiberSequence_left (homEdge η x)
    exact ⟨a, _, f, _, hf,
      fun k ↦ (h k).left_of_isLocalizationMorphism hC (hf.map (hev k)) (hη x k),
      fun k ↦ (hη x k).prop_target⟩

omit [K.Quasicategory] in
/-- Let `F ⟶ G` be a natural transformation whose components are localizations with respect to the
classes `B k`. Then the values of its fiber lie in the classes `A k`. -/
theorem pointwiseProperty_of_isLocalizationMorphism (hC : IsStable C)
    (h : ∀ k, IsTruncationPair (A k) (B k)) {E F G : ((ihom K).obj C) _⦋0⦌} {f : Edge E F}
    {g : Edge F G} (hfg : HasFiberSequence f g)
    (hg : ∀ k, IsLocalizationMorphism (B k)
      (SSet.yonedaEquiv.symm (g.map (evalAtVertex k C)).edge)) :
    pointwiseProperty A (mk E) := fun k ↦
  (h k).left_of_isLocalizationMorphism hC (hfg.map (isExact_evalAtVertex hC k)) (hg k)

/-- A natural transformation whose components are localizations with respect to the classes `B k` is
a localization with respect to the functors with values in the classes `B k`. -/
theorem isLocalizationMorphism_pointwiseProperty (hC : IsStable C)
    (h : ∀ k, IsTruncationPair (A k) (B k)) (hB : ∀ {k l : K _⦋0⦌}, Edge k l → B l ≤ B k)
    {F G : ((ihom K).obj C) _⦋0⦌} (g : Edge F G)
    (hg : ∀ k, IsLocalizationMorphism (B k)
      (SSet.yonedaEquiv.symm (g.map (evalAtVertex k C)).edge)) :
    IsLocalizationMorphism (pointwiseProperty B) (SSet.yonedaEquiv.symm g.edge) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  have hE : IsStable ((ihom K).obj C) := hC.functorCategory K
  obtain ⟨E, f, hf⟩ := hE.exists_hasFiberSequence_left g
  exact (isTruncationPair_pointwiseProperty hC h hB).isLocalizationMorphism hE hf
    (pointwiseProperty_of_isLocalizationMorphism hC h hf hg) fun k ↦ (hg k).prop_target

end HigherAlgebra.Stable
