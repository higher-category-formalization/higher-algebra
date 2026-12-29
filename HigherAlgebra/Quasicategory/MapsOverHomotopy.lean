module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Restriction of maps over a base along homotopic maps

Let `p : X ⟶ S` be an inner fibration of quasicategories. An edge of the quasicategory of maps from
`A` to `X` over `S` is an equivalence if it is an equivalence at every vertex of `A`. So a homotopy
over `S` between two maps `A ⟶ B` gives a homotopy between the two restrictions to `A`, on those
maps `B ⟶ X` over `S` that send the homotopy to equivalences.

We apply this to a retraction `B ⟶ S` with a section `S ⟶ B`. If restriction along `t : A ⟶ B` is
an equivalence on a class of maps `B ⟶ X` over `S`, then restriction along the composite `A ⟶ S` is
an equivalence on the corresponding class of sections of `p`, provided that `t` is homotopic to its
image under the retraction (`categoricalEquivalences_restriction_of_retract`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsEquivalenceEdge overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint
  uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B K S X : SSet.{u}} [X.Quasicategory] [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]

omit [X.Quasicategory] [S.Quasicategory] in
private theorem quasicategory_overMappingSpace (a : A ⟶ S) :
    (overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory :=
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

omit [X.Quasicategory] [S.Quasicategory] [InnerFibration p] in
/-- Maps to a simplicial set of maps over `S` agree if they agree as families of maps. -/
theorem overMappingSpace_hom_ext {a : A ⟶ S} {f g : K ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    (h : f ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      g ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a)) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An edge of the quasicategory of maps over `S` is an equivalence if its image in the
quasicategory of all maps is an equivalence. -/
theorem isEquivalenceEdge_overMappingSpace {a : A ⟶ S}
    (e : (Δ[1] : SSet.{u}) ⟶ overMappingSpace (Over.mk a) (Over.mk p))
    (he : IsEquivalenceEdge (e ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a))) :
    IsEquivalenceEdge e := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let f := pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a)
  let s := pullback.snd ((ihom A).map p) (functionSpaceDiagramPoint a)
  have sq : IsPullback f s ((ihom A).map p) (functionSpaceDiagramPoint a) :=
    IsPullback.of_hasPullback _ _
  have : InnerFibration s := ⟨innerFibrations.of_isPullback sq (mem_innerFibrations _)⟩
  have := quasicategory_overMappingSpace (p := p) a
  let E := Edge.mk' e
  have h : IsIso (HomotopyCategory.homMk (E.map f)) := by
    rw [SSet.yonedaEquiv_symm_comp] at he
    exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (E.map f)).1 he
  refine (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff E).2
    ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct E).2
      (nonempty_invStruct_of_isCocartesianEdge (p := s) E ?_ ?_))
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    rw [SSet.yonedaEquiv_symm_comp]
    exact isCocartesianEdge_of_isIso_homMk _ (E.map f)
  · refine ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq ?_⟩
    exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Let `H` be a homotopy over `S` from `s` to `t`, for maps `s, t : A ⟶ B`. Restriction along `s`
and restriction along `t` are equivalent on every simplicial set of maps `B ⟶ X` over `S` that send
the homotopy to equivalences. -/
theorem functionSpaceIsoClass_eq_of_homotopy {a : A ⟶ S} {b : B ⟶ S} {H : A ⊗ Δ[1] ⟶ B}
    (hb : H ≫ b = fst _ _ ≫ a) {g : K ⟶ (ihom B).obj X}
    (hg : g ≫ (ihom B).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint b)
    (hH : ∀ (k : K _⦋0⦌) (x : A _⦋0⦌), IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H ≫
      (functionSpaceVertexEquiv B X).symm (g.app (op ⦋0⦌) k)))
    {f₀ f₁ : K ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    (h₀ : f₀ ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      g ≫ (pre (ι₀ ≫ H)).app X)
    (h₁ : f₁ ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      g ≫ (pre (ι₁ ≫ H)).app X) : functionSpaceIsoClass f₀ = functionSpaceIsoClass f₁ := by
  have := quasicategory_overMappingSpace (p := p) a
  let U : A ⊗ (K ⊗ Δ[1]) ⟶ X :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫ uncurry g
  have hU : uncurry g ≫ p = fst _ _ ≫ b := by
    rw [← uncurry_natural_right, hg, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
      uncurry_functionSpaceDiagramPoint]
  have w : curry U ≫ (ihom A).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Category.assoc, hU,
      CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, hb,
      CartesianMonoidalCategory.lift_fst_assoc, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from (K ⊗ Δ[1])) (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
      uncurry_functionSpaceDiagramPoint]
  let L : K ⊗ Δ[1] ⟶ overMappingSpace (Over.mk a) (Over.mk p) := pullback.lift _ _ w
  have hL : L ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) = curry U :=
    pullback.lift_fst _ _ _
  refine (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    (HigherToposTheory.areHomotopic_of_pointwise_isIso L
      (overMappingSpace_hom_ext ?_) (overMappingSpace_hom_ext ?_) fun k ↦ ?_)
  · rw [Category.assoc, hL, h₀]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, ← Category.assoc]
    rfl
  · rw [Category.assoc, hL, h₁]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, ← Category.assoc]
    rfl
  · refine isEquivalenceEdge_overMappingSpace _ ?_
    rw [Category.assoc, hL, HigherToposTheory.isEquivalenceEdge_iff_pointwise]
    intro x
    have h := hH k x
    rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app] at h
    rw [uncurry_natural_left, uncurry_curry]
    exact h

omit [X.Quasicategory] [S.Quasicategory] [InnerFibration p] in
/-- Composition with `k : A ⟶ B` as a map between simplicial sets of maps over `S`. -/
theorem exists_mapsOverSubcomplex_precomp (k : A ⟶ B) {a : A ⟶ S} {b : B ⟶ S} (h : k ≫ b = a)
    {Q : (B ⟶ X) → Prop} {Q' : (A ⟶ X) → Prop} (hQ : ∀ F, F ≫ p = b → Q F → Q' (k ≫ F)) :
    ∃ c : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p Q' : SSet.{u}),
      c ≫ mapsOverInclusion a p Q' = mapsOverInclusion b p Q ≫ (pre k).app X := by
  subst h
  refine exists_comp_mapsOverInclusion _ ?_ fun x ↦ ?_
  · have hk : functionSpaceDiagramPoint b ≫ (pre k).app S = functionSpaceDiagramPoint (k ≫ b) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
        Equiv.apply_symm_apply]
    rw [Category.assoc, ← (pre k).naturality p, mapsOverInclusion_comp_map_assoc, hk]
  · obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B X).surjective
      ((mapsOverInclusion b p Q).app (op ⦋0⦌) x)
    have hx : (functionSpaceVertexEquiv A X).symm
        ((mapsOverInclusion b p Q ≫ (pre k).app X).app (op ⦋0⦌) x) = k ≫ F := by
      rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, hF]
      rfl
    have hF' : (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) x.1).left = F := by
      rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion, ← hF, Equiv.symm_apply_apply]
    rw [hx]
    refine hQ F ?_ ?_
    · rw [← hF']
      exact Over.w (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) x.1)
    · have := prop_of_mapsOverSubcomplex x
      rwa [← hF, Equiv.symm_apply_apply] at this

omit [X.Quasicategory] [S.Quasicategory] [InnerFibration p] in
/-- A map `k` over `S` gives a restriction map between simplicial sets of maps over `S`. If `k` is a
monomorphism and `p` is a categorical fibration, then the restriction map is a categorical
fibration. -/
theorem exists_overMappingSpace_precomp (k : A ⟶ B) {a : A ⟶ S} {b : B ⟶ S} (h : k ≫ b = a) :
    ∃ c : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk a) (Over.mk p),
      c ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
          pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre k).app X ∧
        (Mono k → categoricalFibrations p → categoricalFibrations c) := by
  subst h
  exact ⟨LeanFormalizations.Quasicategories.sectionSpaceRestriction k p b, pullback.lift_fst _ _ _,
    fun _ hp ↦ HigherToposTheory.categoricalFibrations_sectionSpaceRestriction hp b⟩

omit [X.Quasicategory] [S.Quasicategory] [InnerFibration p] in
/-- An isomorphism over `S` gives an isomorphism between simplicial sets of maps over `S`. -/
theorem exists_overMappingSpace_iso (k : A ≅ B) {a : A ⟶ S} {b : B ⟶ S} (h : k.hom ≫ b = a) :
    ∃ c : overMappingSpace (Over.mk b) (Over.mk p) ≅ overMappingSpace (Over.mk a) (Over.mk p),
      c.hom ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
        pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre k.hom).app X := by
  obtain ⟨c, hc, -⟩ := exists_overMappingSpace_precomp (p := p) k.hom h
  obtain ⟨d, hd, -⟩ := exists_overMappingSpace_precomp (p := p) k.inv ((Iso.inv_comp_eq k).2 h.symm)
  have hpre {P P' : SSet.{u}} (l : P ⟶ P') (m : P' ⟶ P) (hl : m ≫ l = 𝟙 P') :
      (pre l).app X ≫ (pre m).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, hl, pre_id]
    rfl
  refine ⟨⟨c, d, overMappingSpace_hom_ext ?_, overMappingSpace_hom_ext ?_⟩, hc⟩
  · rw [Category.assoc, hd, reassoc_of% hc, hpre _ _ k.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, hc, reassoc_of% hd, hpre _ _ k.hom_inv_id, Category.comp_id,
      Category.id_comp]

/-- Let `r : B ⟶ S` be a retraction of a map `i : S ⟶ B`, and let `t : A ⟶ B` be a map that is
homotopic over `S` to `t ≫ r ≫ i`. Let `Q` be a class of sections of `p` and `Q'` a class of maps
`B ⟶ X` over `S`, such that composition with `r` and with `i` exchanges these classes and such that
the maps in `Q'` send the homotopy to equivalences. If restriction along `t` is an equivalence on
the maps in `Q'`, then restriction along `t ≫ r` is an equivalence on the sections in `Q`. -/
theorem categoricalEquivalences_restriction_of_retract {i : S ⟶ B} {r : B ⟶ S} (hir : i ≫ r = 𝟙 S)
    {t : A ⟶ B} {H : A ⊗ Δ[1] ⟶ B} (h₀ : ι₀ ≫ H = (t ≫ r) ≫ i) (h₁ : ι₁ ≫ H = t)
    (hr : H ≫ r = fst _ _ ≫ t ≫ r) {Q : (S ⟶ X) → Prop} {Q' : (B ⟶ X) → Prop}
    (hQ : ∀ F, F ≫ p = 𝟙 S → Q F → Q' (r ≫ F)) (hQ' : ∀ F, F ≫ p = r → Q' F → Q (i ≫ F))
    (hH : ∀ F, F ≫ p = r → Q' F → ∀ x : A _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H ≫ F))
    {R : (mapsOverSubcomplex r p Q' : SSet.{u}) ⟶ overMappingSpace (Over.mk (t ≫ r)) (Over.mk p)}
    (hR : R ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (t ≫ r)) =
      mapsOverInclusion r p Q' ≫ (pre t).app X) (hR' : categoricalEquivalences R)
    {θ : (mapsOverSubcomplex (𝟙 S) p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (t ≫ r)) (Over.mk p)}
    (hθ : θ ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (t ≫ r)) =
      mapsOverInclusion (𝟙 S) p Q ≫ (pre (t ≫ r)).app X) : categoricalEquivalences θ := by
  have q₁ := quasicategory_overMappingSpace (p := p) (t ≫ r)
  have q₂ := quasicategory_mapsOverSubcomplex (𝟙 S) p Q
  have q₃ := quasicategory_mapsOverSubcomplex r p Q'
  obtain ⟨c, hc⟩ := exists_mapsOverSubcomplex_precomp (p := p) r (Category.comp_id r) hQ
  obtain ⟨d, hd⟩ := exists_mapsOverSubcomplex_precomp (p := p) i hir hQ'
  have hpre {P P' P'' : SSet.{u}} (k : P ⟶ P') (l : P' ⟶ P'') :
      (pre l).app X ≫ (pre k).app X = (pre (k ≫ l)).app X :=
    (congrArg (fun t ↦ t.app X) (pre_map k l)).symm
  have hcd : c ≫ d = 𝟙 _ := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hd, reassoc_of% hc, hpre, hir,
      pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hcR : c ≫ R = θ := by
    refine overMappingSpace_hom_ext ?_
    rw [hθ, Category.assoc, hR, reassoc_of% hc, hpre]
  have hdθ : functionSpaceIsoClass (d ≫ θ) = functionSpaceIsoClass R := by
    refine functionSpaceIsoClass_eq_of_homotopy hr (mapsOverInclusion_comp_map r p Q')
      (fun x v ↦ ?_) ?_ ?_
    · refine hH _ ?_ (prop_of_mapsOverSubcomplex x) v
      rw [functionSpaceVertexEquiv_symm_mapsOverInclusion]
      exact Over.w (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk p) x.1)
    · rw [Category.assoc, hθ, reassoc_of% hd, hpre, h₀]
    · rw [hR, h₁]
  obtain ⟨g, hg, hg'⟩ := (categoricalEquivalences_iff_exists_inverse R).1 hR'
  refine (categoricalEquivalences_iff_exists_inverse θ).2 ⟨g ≫ d, ?_, ?_⟩
  · rw [← hcR, Category.assoc, ← pre_functionSpaceIsoClass, ← Category.assoc R g d,
      ← post_functionSpaceIsoClass, hg, post_functionSpaceIsoClass, pre_functionSpaceIsoClass,
      Category.id_comp, hcd]
  · rw [Category.assoc, ← pre_functionSpaceIsoClass, hdθ, pre_functionSpaceIsoClass, hg']

end HigherAlgebra.Quasicategory
