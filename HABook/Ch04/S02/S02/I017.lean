module

public import HASpec.Ch04.S02.S02.I017
import HigherToposTheory.Chapter2.CovariantSimplicialModel

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd lift_snd lift_whiskerRight)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory (mem_fullSubcategory_obj_zero nerveEdge
  range_le_fullSubcategory_of_vertices sliceSimplicialProductAdjunction)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- Pull back the map on arrow objects along the transpose of γ. The two naturality
identities of the adjunction turn the pullback equation into the equation over LM. -/
private def moduleFamilyOfMap (q : O ⟶ lmNerve.{u}) : ModuleFamily q := by
  let I := (Δ[1] : SSet.{u})
  let a := sliceSimplicialProductAdjunction I
  let γ := a.homEquiv _ _ γMap.{u}
  let p := (ihom I).map q
  refine { obj := pullback γ p
           proj := pullback.fst γ p
           equiv := fun {K} k ↦ ?_
           natural := ?_ }
  · refine
      { toFun := fun g ↦ ⟨(a.homEquiv K O).symm (g.1 ≫ pullback.snd γ p), ?_⟩
        invFun := fun f ↦ ⟨pullback.lift k (a.homEquiv K O f.1) ?_, pullback.lift_fst ..⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [← a.homEquiv_naturality_right_symm]
      change (a.homEquiv K _).symm ((g.1 ≫ pullback.snd γ p) ≫ p) = _
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, g.2,
        a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      rfl
    · exact ((a.homEquiv_naturality_left k γMap.{u}).symm.trans
        (congrArg (a.homEquiv _ _) f.2.symm)).trans (a.homEquiv_naturality_right f.1 q)
    · intro g
      apply Subtype.ext
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans g.2.symm
      · exact (pullback.lift_snd ..).trans (Equiv.apply_symm_apply _ _)
    · intro f
      apply Subtype.ext
      dsimp only
      rw [pullback.lift_snd, Equiv.symm_apply_apply]
  · intro K L l k g
    change (a.homEquiv L O).symm ((l ≫ g.1) ≫ pullback.snd γ p) = _
    rw [Category.assoc]
    exact a.homEquiv_naturality_left_symm l _

variable (F G : ModuleFamily q) {K : SSet.{u}}

private theorem toMap_comp (f : K ⟶ F.obj) :
    F.toMap f ≫ q = ((f ≫ F.proj) ▷ (Δ[1] : SSet.{u})) ≫ γMap.{u} :=
  (F.equiv (f ≫ F.proj) ⟨f, rfl⟩).2

private theorem toMap_of_over {k : K ⟶ deltaOpNerve.{u}} (f : K ⟶ F.obj)
    (h : f ≫ F.proj = k) : F.toMap f = (F.equiv k ⟨f, h⟩).1 := by
  subst k
  rfl

private theorem toMap_ext {f g : K ⟶ F.obj} (h : f ≫ F.proj = g ≫ F.proj)
    (he : F.toMap f = F.toMap g) : f = g := by
  rw [toMap_of_over F f h] at he
  exact congrArg Subtype.val ((F.equiv (g ≫ F.proj)).injective
    (Subtype.ext he : F.equiv _ ⟨f, h⟩ = F.equiv _ ⟨g, rfl⟩))

/-- Transfer the universal interval of F across the bijection for G. -/
private theorem comparisonExists : ∃ f : F.obj ⟶ G.obj, f ≫ G.proj = F.proj ∧
    ∀ (K : SSet.{u}) (g : K ⟶ F.obj), G.toMap (g ≫ f) = F.toMap g := by
  let x := F.equiv F.proj ⟨𝟙 _, Category.id_comp _⟩
  let y := (G.equiv F.proj).symm x
  refine ⟨y.1, y.2, fun K g ↦ ?_⟩
  rw [toMap_of_over G (g ≫ y.1) (show (g ≫ y.1) ≫ G.proj = g ≫ F.proj by
    rw [Category.assoc, y.2]), G.natural,
    show G.equiv F.proj y = x from Equiv.apply_symm_apply _ _]
  rw [toMap_of_over F g rfl]
  simpa only [Category.comp_id] using
    (F.natural g F.proj ⟨𝟙 _, Category.id_comp _⟩).symm

private theorem uniqueComparison : ∃! e : F.obj ≅ G.obj, e.hom ≫ G.proj = F.proj ∧
    ∀ (K : SSet.{u}) (g : K ⟶ F.obj), G.toMap (g ≫ e.hom) = F.toMap g := by
  obtain ⟨f, hf, h⟩ := comparisonExists F G
  obtain ⟨g, hg, k⟩ := comparisonExists G F
  have hfg : f ≫ g = 𝟙 _ := by
    apply toMap_ext F (by rw [Category.assoc, hg, hf, Category.id_comp])
    rw [k, ← h _ (𝟙 _), Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply toMap_ext G (by rw [Category.assoc, hf, hg, Category.id_comp])
    rw [h, ← k _ (𝟙 _), Category.id_comp]
  refine ⟨⟨f, g, hfg, hgf⟩, ⟨hf, h⟩, ?_⟩
  rintro e ⟨he, h'⟩
  exact Iso.ext (toMap_ext G (he.trans hf.symm) (by
    simpa only [Category.id_comp] using (h' _ (𝟙 _)).trans (h _ (𝟙 _)).symm))

/-- Evaluation of the universal property at a point uses Δ⁰ × Δ¹ ≅ Δ¹. -/
private def intervalIso : (Δ[1] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) ⊗ Δ[1] where
  hom := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)
  inv := snd _ _
  hom_inv_id := lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]

private def ordinalVertex (n : ℕ) : deltaOpNerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌))

/-- On the interval over the constant ordinal, γ is the inert projection θ. -/
private theorem gammaOverOrdinal (n : ℕ) :
    intervalIso.{u}.hom ≫ ((SSet.const (ordinalVertex.{u} n)) ▷ (Δ[1] : SSet.{u})) ≫
      γMap.{u} = nerveEdge (thetaLMHom.{u} n) := by
  rw [← Category.assoc]
  change (lift _ _ ≫ _ ▷ _) ≫ _ = _
  rw [lift_whiskerRight]
  apply SSet.yonedaEquiv.injective
  have hy : SSet.yonedaEquiv (nerveEdge (thetaLMHom.{u} n)) =
      ComposableArrows.mk₁ (thetaLMHom.{u} n) := Equiv.apply_symm_apply _ _
  rw [hy]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change lcutHom.{u} (𝟙 ⦋n⦌) ≫ thetaLMHom.{u} n = 𝟙 _ ≫ thetaLMHom.{u} n ≫ 𝟙 _
  rw [lcutHom_id, Category.comp_id]

private theorem verticesOver (n : ℕ) : Set.BijOn F.edge
    {v | F.proj.app (op ⦋0⦌) v = ordinalVertex.{u} n}
    {α | α ≫ q = nerveEdge (thetaLMHom.{u} n)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    change F.proj.app (op ⦋0⦌) v = ordinalVertex.{u} n at hv
    change (intervalIso.hom ≫ F.toMap (SSet.const v)) ≫ q = _
    rw [Category.assoc, toMap_comp, SSet.const_comp, hv, gammaOverOrdinal]
  · intro v hv w hw h
    change intervalIso.hom ≫ F.toMap (SSet.const v) =
      intervalIso.hom ≫ F.toMap (SSet.const w) at h
    have h' := toMap_ext F (by rw [SSet.const_comp, SSet.const_comp, hv, hw])
      ((cancel_epi intervalIso.hom).1 h)
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h'
  · intro α hα
    change α ≫ q = nerveEdge (thetaLMHom.{u} n) at hα
    let k : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u} := SSet.const (ordinalVertex n)
    have h : (intervalIso.inv ≫ α) ≫ q = (k ▷ (Δ[1] : SSet.{u})) ≫ γMap.{u} := by
      rw [Category.assoc, hα, ← gammaOverOrdinal, Iso.inv_hom_id_assoc]
    let g := (F.equiv k).symm ⟨intervalIso.inv ≫ α, h⟩
    refine ⟨SSet.yonedaEquiv g.1, ?_, ?_⟩
    · change F.proj.app _ (SSet.yonedaEquiv g.1) = ordinalVertex.{u} n
      rw [← SSet.yonedaEquiv_comp, g.2]
      exact SSet.yonedaEquiv_const _
    · change intervalIso.hom ≫ F.toMap (SSet.const (SSet.yonedaEquiv g.1)) = α
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, toMap_of_over F g.1 g.2]
      change intervalIso.hom ≫ (F.equiv k g).1 = α
      rw [show F.equiv k g = ⟨intervalIso.inv ≫ α, h⟩ from Equiv.apply_symm_apply _ _]
      exact intervalIso.hom_inv_id_assoc _

end

/-- Higher Algebra, Notation 4.2.2.17. -/
public theorem enrichedModuleFamily : HASpec.enrichedModuleFamily.{u} := by
  intro O _ q _
  refine ⟨(IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _),
    ⟨moduleFamilyOfMap q⟩, uniqueComparison, fun F ↦ ⟨verticesOver F, ?_⟩⟩
  intro K g
  constructor
  · rintro ⟨g', rfl⟩ v
    exact (mem_fullSubcategory_obj_zero _ _).1 (g'.app (op ⦋0⦌) v).2
  · intro h
    have hr : Subcomplex.range g ≤ F.inertPart := range_le_fullSubcategory_of_vertices _ g h
    exact ⟨Subcomplex.lift g hr, Subcomplex.lift_ι _ _⟩

end HABook
