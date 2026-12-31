module

public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Operads.CocartesianLifts
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# The trivial ∞-operad

The trivial ∞-operad `trivialOperad` is the nerve of the category of finite pointed sets and inert
morphisms. It is a simplicial subset of the nerve `N(Fin∗)` of the category of finite pointed sets,
and all its edges are cocartesian over `N(Fin∗)`.

Let `r : O ⟶ N(Fin∗)` be an ∞-operad. The fiber product `Z` of `O` and the trivial ∞-operad over
`N(Fin∗)` is an ∞-operad, and its projection to the trivial ∞-operad is a cocartesian fibration
(`IsInfinityOperad.of_isPullback_trivialOperad`,
`HasInertLifts.isCocartesianFibration_of_isPullback`). An edge of `Z` is inert if and only if its
image in `O` is inert. So the algebras over the trivial ∞-operad with values in `O` are the sections
of `Z` that are maps of ∞-operads (`HasInertLifts.exists_algebraSubcomplex_iso_of_isPullback`).

If `O` maps to the trivial ∞-operad over `N(Fin∗)`, then `Z` is `O`. So every map of ∞-operads to
the trivial ∞-operad is a cocartesian fibration (`HasInertLifts.isCocartesianFibration`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert inert ρ)

/-- The structure map of the trivial ∞-operad, which is the nerve of the category of finite pointed
sets and inert morphisms. -/
abbrev trivialOperad : nerve (WideSubcategory inert.{u}) ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion inert.{u})

/-- The trivial ∞-operad is a simplicial subset of the nerve of the category of finite pointed
sets. -/
instance mono_trivialOperad : Mono trivialOperad.{u} :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M N h ↦ by
    cases M; cases N; exact congrArg _ h

variable {O X Z : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}

/-- If the image of `r` is contained in the trivial ∞-operad, then all edges lie over inert
morphisms. -/
theorem exists_isInert_of_range_le (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
    (e : (Δ[1] : SSet.{u}) ⟶ O) :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ r = nerveEdge f ∧ IsInert f := by
  obtain ⟨s, hs⟩ := hr (op ⦋1⦌) ⟨SSet.yonedaEquiv e, rfl⟩
  let s' : ComposableArrows (WideSubcategory inert.{u}) 1 := s
  refine ⟨_, _, s'.hom.1, SSet.yonedaEquiv.injective ?_, s'.hom.2⟩
  rw [SSet.yonedaEquiv_comp, ← hs]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Cocartesian edges -/

/-- Let `a` and `d` be cocartesian edges with the same source and the same image in the base. If a
map `F` sends `a` to a cocartesian edge, then it sends `d` to a cocartesian edge. -/
theorem isCocartesianEdge_comp_of_comp_eq [O.Quasicategory] [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} (F : O ⟶ X) {a d : (Δ[1] : SSet.{u}) ⟶ O}
    (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d) (h : a ≫ r = d ≫ r)
    (ha : IsCocartesianEdge r a) (hd : IsCocartesianEdge r d) (hF : IsCocartesianEdge q (a ≫ F)) :
    IsCocartesianEdge q (d ≫ F) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at hs
  rw [SSet.yonedaEquiv_symm_comp] at hF ⊢
  let a' : Edge (O.δ 1 d) (O.δ 0 a) := Edge.mk a (SSet.yonedaEquiv.symm.injective hs) rfl
  obtain ⟨k, ⟨hk⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge a' (Edge.mk' d) ha hd
    (SSet.yonedaEquiv.symm.injective (by
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      exact h))
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k.map F)).2 ⟨hk.map F⟩
  exact (isCocartesianEdge_iff_of_compStruct (τ.map F) hF).1
    (isCocartesianEdge_of_isIso_homMk q (k.map F))

/-- Inert morphisms have cocartesian lifts with prescribed source, stated for maps from the
standard simplex. -/
private theorem HasInertLifts.exists_edge (h : HasInertLifts r) {M N : FinitePointed.{u}}
    {f : M ⟶ N} (hf : IsInert f) {x : (Δ[0] : SSet.{u}) ⟶ O}
    (hx : x ≫ r = stdSimplex.δ 1 ≫ nerveEdge f) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ O, stdSimplex.δ 1 ≫ e = x ∧ e ≫ r = nerveEdge f ∧
      IsCocartesianEdge r e := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, δ_one_nerveEdge] at hx
  obtain ⟨y, e, he, hc⟩ := h M N f hf x (const_vertex_injective hx)
  exact ⟨SSet.yonedaEquiv.symm e.edge, e.δ_one_yonedaEquiv_symm,
    (symm_edge_comp_eq_nerveEdge_iff _ _).2 he, hc⟩

/-- Every edge of the trivial ∞-operad is cocartesian. -/
theorem isCocartesianEdge_trivialOperad
    (e : (Δ[1] : SSet.{u}) ⟶ nerve (WideSubcategory inert.{u})) :
    IsCocartesianEdge trivialOperad e := by
  obtain ⟨M, N, f, he, hf⟩ := exists_isInert_of_range_le (r := trivialOperad.{u}) le_rfl e
  obtain ⟨e', -, he', hc⟩ := isInfinityOperad_inert.{u}.1.exists_edge hf
    (x := stdSimplex.δ 1 ≫ e) (by rw [Category.assoc, he])
  rwa [(cancel_mono trivialOperad).1 (he.trans he'.symm)]

/-! ### Fiber products with the trivial ∞-operad -/

section IsPullback

variable [O.Quasicategory] {k : Z ⟶ O} {t : Z ⟶ nerve (WideSubcategory inert.{u})}

/-- The fiber product of a quasicategory over the nerve of the category of finite pointed sets with
the trivial ∞-operad is a quasicategory. -/
theorem quasicategory_of_isPullback_trivialOperad (sq : IsPullback k t r trivialOperad) :
    Z.Quasicategory := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations r))
  exact quasicategory_of_innerFibration t

/-- If inert morphisms have cocartesian lifts, then the projection from the fiber product with the
trivial ∞-operad to the trivial ∞-operad is a cocartesian fibration. -/
theorem HasInertLifts.isCocartesianFibration_of_isPullback (h : HasInertLifts r)
    (sq : IsPullback k t r trivialOperad) : IsCocartesianFibration t := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge t).2
    ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations r)),
      fun g x hx ↦ ?_⟩
  obtain ⟨M, N, f, hg, hf⟩ := exists_isInert_of_range_le (r := trivialOperad.{u}) le_rfl g
  obtain ⟨e, he, he', hc⟩ := h.exists_edge hf (x := x ≫ k)
    (by rw [Category.assoc, sq.w, reassoc_of% hx, hg])
  have hl := sq.lift_fst e g (he'.trans hg.symm)
  refine ⟨sq.lift e g (he'.trans hg.symm), sq.hom_ext ?_ ?_, sq.lift_snd _ _ _,
    HigherToposTheory.isCocartesianEdge_of_isPullback sq _ (hl.symm ▸ hc)⟩
  · rw [Category.assoc, hl, he]
  · rw [Category.assoc, sq.lift_snd, hx]

/-- An edge of the fiber product with the trivial ∞-operad is cocartesian if and only if its image
is cocartesian. -/
theorem HasInertLifts.isCocartesianEdge_iff_of_isPullback (h : HasInertLifts r)
    (sq : IsPullback k t r trivialOperad) (e : (Δ[1] : SSet.{u}) ⟶ Z) :
    IsCocartesianEdge (t ≫ trivialOperad) e ↔ IsCocartesianEdge r (e ≫ k) := by
  have := quasicategory_of_isPullback_trivialOperad sq
  have hc (e : (Δ[1] : SSet.{u}) ⟶ Z) (he : IsCocartesianEdge r (e ≫ k)) :
      IsCocartesianEdge (t ≫ trivialOperad) e :=
    Operads.isCocartesianEdge_comp t trivialOperad e
      (HigherToposTheory.isCocartesianEdge_of_isPullback sq e he)
      (isCocartesianEdge_trivialOperad _)
  refine ⟨fun he ↦ ?_, hc e⟩
  obtain ⟨M, N, f, hg, hf⟩ :=
    exists_isInert_of_range_le (r := trivialOperad.{u}) le_rfl (e ≫ t)
  obtain ⟨a, ha, ha', hac⟩ := h.exists_edge hf (x := stdSimplex.δ 1 ≫ e ≫ k)
    (by rw [Category.assoc, Category.assoc, sq.w, ← hg, Category.assoc])
  -- compare `e` with the lift of `a`
  let l := sq.lift a (e ≫ t) (ha'.trans hg.symm)
  have hl : l ≫ k = a := sq.lift_fst _ _ _
  have hl' : l ≫ t = e ≫ t := sq.lift_snd _ _ _
  refine isCocartesianEdge_comp_of_comp_eq k (sq.hom_ext ?_ ?_) ?_ (hc l (hl.symm ▸ hac)) he
    (hl.symm ▸ hac)
  · rw [Category.assoc, hl, ha, Category.assoc]
  · rw [Category.assoc, hl', Category.assoc]
  · rw [reassoc_of% hl']

/-- An edge of the fiber product with the trivial ∞-operad is inert if and only if its image is
inert. -/
theorem HasInertLifts.isInertEdge_iff_of_isPullback (h : HasInertLifts r)
    (sq : IsPullback k t r trivialOperad) (e : (Δ[1] : SSet.{u}) ⟶ Z) :
    IsInertEdge (t ≫ trivialOperad) e ↔ IsInertEdge r (e ≫ k) :=
  and_congr (by rw [Category.assoc, sq.w]) (h.isCocartesianEdge_iff_of_isPullback sq e)

/-- The fiber product of an ∞-operad with the trivial ∞-operad is an ∞-operad. -/
theorem IsInfinityOperad.of_isPullback_trivialOperad [Z.Quasicategory] (h : IsInfinityOperad r)
    (sq : IsPullback k t r trivialOperad) : IsInfinityOperad (t ≫ trivialOperad) := by
  have ht := h.1.isCocartesianFibration_of_isPullback sq
  refine isInfinityOperad_inert.comp_of_categoricalEquivalences ht fun N x hx ↦ ?_
  obtain ⟨y, g, hy, hg⟩ := isInfinityOperad_inert.1.exists_isDirectSum hx
  choose F H hF using fun i ↦ exists_isEdgeTransport ht (g i)
  refine ⟨y, g, F, hg, fun i ↦ ⟨H i, hF i⟩, ?_⟩
  -- the transports between the fibers of `t` are transports between the fibers of `r`
  obtain ⟨a, ha⟩ := exists_fiber_iso_of_isPullback sq hx
  choose b hb using fun i ↦ exists_fiber_iso_of_isPullback sq (hy i)
  have ha' : a.inv ≫ pullback.fst _ _ ≫ k = pullback.fst _ _ := by rw [← ha, Iso.inv_hom_id_assoc]
  let F' (i) : nerveFiber r N ⟶ nerveFiber r (FinitePointed.obj 1) := a.inv ≫ F i ≫ (b i).hom
  have h₁ := (hasSegalObjects_iff_forall_categoricalEquivalences h.1 h.2.1).1 h.2.2 N F' fun i ↦ by
    refine ⟨a.inv ▷ _ ≫ H i ≫ k, ?_, ?_, ?_, fun c ↦ ?_⟩
    · rw [ι₀_comp_assoc, reassoc_of% (hF i).ι₀_comp, ha']
    · rw [ι₁_comp_assoc, reassoc_of% (hF i).ι₁_comp]
      simp only [F', Category.assoc]
      rw [hb i]
    · rw [Category.assoc, Category.assoc, sq.w, reassoc_of% (hF i).comp_eq,
        CartesianMonoidalCategory.whiskerRight_snd_assoc, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun e ↦ snd _ _ ≫ SSet.yonedaEquiv.symm e) (hg.2 i).1
    · have hc : IsCocartesianEdge (t ≫ trivialOperad)
          (lift (SSet.const (a.inv.app _ c)) (𝟙 _) ≫ H i) :=
        Operads.isCocartesianEdge_comp t trivialOperad _ ((hF i).isCocartesianEdge _)
          (isCocartesianEdge_trivialOperad _)
      rw [h.1.isCocartesianEdge_iff_of_isPullback sq, Category.assoc] at hc
      rwa [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  have h₂ : Pi.lift F = a.hom ≫ Pi.lift F' ≫ Limits.Pi.map fun i ↦ (b i).inv := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp [F']
  rw [h₂]
  have : IsIso (Limits.Pi.map fun i ↦ (b i).inv) := inferInstance
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ h₁ (categoricalEquivalences.of_isIso _))

omit [O.Quasicategory] in
/-- A map `p` to the trivial ∞-operad is the pullback of its composite with the inclusion of the
trivial ∞-operad, because this inclusion is a monomorphism. -/
theorem isPullback_comp_trivialOperad (p : O ⟶ nerve (WideSubcategory inert.{u})) :
    IsPullback (𝟙 O) p (p ≫ trivialOperad) trivialOperad :=
  ⟨⟨Category.id_comp _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun _ ↦ Category.comp_id _)
    (fun s ↦ (cancel_mono trivialOperad).1 ((Category.assoc _ _ _).trans s.condition))
      fun _ _ h _ ↦ (Category.comp_id _).symm.trans h⟩⟩

/-- **Maps to the trivial ∞-operad are cocartesian fibrations.** Let `p` be a map over the category
of finite pointed sets to the trivial ∞-operad. If inert morphisms have cocartesian lifts, then `p`
is a cocartesian fibration. -/
theorem HasInertLifts.isCocartesianFibration {p : O ⟶ nerve (WideSubcategory inert.{u})}
    (h : HasInertLifts (p ≫ trivialOperad)) : IsCocartesianFibration p :=
  h.isCocartesianFibration_of_isPullback (isPullback_comp_trivialOperad p)

/-- Let `Z` be the fiber product of an ∞-operad `O` with the trivial ∞-operad. The algebras over the
trivial ∞-operad with values in `O` are the same as the algebras over the trivial ∞-operad with
values in `Z` relative to the trivial ∞-operad. -/
theorem HasInertLifts.exists_algebraSubcomplex_iso_of_isPullback (h : HasInertLifts r)
    (sq : IsPullback k t r trivialOperad) :
    ∃ e : (algebraSubcomplex trivialOperad r : SSet.{u}) ≅
        (relativeAlgebraSubcomplex trivialOperad (𝟙 _) t : SSet.{u}),
      e.hom ≫ mapsOverInclusion (𝟙 _) t _ ≫ (ihom _).map k =
        mapsOverInclusion trivialOperad r _ := by
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp trivialOperad)
    (Q := IsOperadMap (𝟙 _ ≫ trivialOperad) (t ≫ trivialOperad))
    (Q' := IsOperadMap trivialOperad r) fun F hF ↦ by
      refine and_congr (iff_of_true ?_ ?_) (forall_congr' fun e ↦ ?_)
      · rw [← Category.assoc, hF]
      · rw [Category.assoc, sq.w, ← Category.assoc, hF, Category.id_comp]
      · rw [Category.id_comp, h.isInertEdge_iff_of_isPullback sq, Category.assoc]
  exact ⟨e.symm, (Iso.inv_comp_eq e).2 he.symm⟩

end IsPullback

end HigherAlgebra.Operad
