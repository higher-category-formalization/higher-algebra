module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.PresentableFibrations
-- The proof uses the family of edges behind a transport, `Transport.family`, which is private.
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
-- The formula for the base change of sections, `sectionSpaceBaseChange_val`, is private.
import all LeanFormalizations.Quasicategories.CofinalComposition
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.RelativeColimitFamilies
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Colimits of sections

Let `p : X ⟶ S` be a locally coCartesian fibration. A transport of a family `a` of objects in the
fiber over `s` along an edge `f` from `s` to `t` is a cylinder over `f` that starts at `a`, ends in
the fiber over `t` and consists of locally coCartesian edges (`IsLocallyCocartesianTransport`).

- `exists_isLocallyCocartesianTransport`: transports exist.
- `isRelativeColimitDiagram_of_isLocallyCocartesianTransport`: a cone in a fiber is a
  colimit relative to `p` if all its transports are colimits in the fibers.
- `exists_isColimitDiagram_edgeCocartesianSections`: for a set `E` of edges, colimits of sections
  that send the edges in `E` to locally coCartesian edges are computed pointwise, if the values have
  relative colimits which are preserved by transport along the edges in `E`.

For the last statement we compute the colimit among all sections. Over an edge in `E` it agrees with
the family of transports of its values at the source, because both are colimit cones and they agree
on the base of the cone. So all its members are locally coCartesian over this edge.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.RelativeColimitEdgeTransport
open LeanFormalizations.Quasicategories hiding IsCocartesianEdge sectionEdge
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {X S A K : SSet.{u}} {p : X ⟶ S}

/-- Let `a` and `b` be families of objects in the fibers of `p` over `s` and `t`. The cylinder `H`
exhibits `b` as a transport of `a` along the edge `f` if it goes from `a` to `b`, lies over `f` and
consists of locally coCartesian edges.

The predicate `Quasicategory.IsTransport` is different: it asks for any homotopy over `f`, without a
condition on its edges. The predicate `Quasicategory.IsEdgeTransport` asks for coCartesian edges,
which is stronger. -/
structure IsLocallyCocartesianTransport {s t : S _⦋0⦌} (f : Edge s t) (a : A ⟶ strictFiber p s)
    (b : A ⟶ strictFiber p t) (H : A ⊗ Δ[1] ⟶ X) : Prop where
  /-- The cylinder starts at `a`. -/
  ι₀_comp : ι₀ ≫ H = a ≫ pullback.fst _ _
  /-- The cylinder ends at `b`. -/
  ι₁_comp : ι₁ ≫ H = b ≫ pullback.fst _ _
  /-- The cylinder lies over `f`. -/
  comp_eq : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge
  /-- The cylinder consists of locally coCartesian edges. -/
  isLocallyCocartesianEdge (x : A _⦋0⦌) :
    IsLocallyCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)

private theorem exists_cylinder_of_transport {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber p e 1} (t : Transport p e a) :
    ∃ H : A ⊗ Δ[1] ⟶ X, ι₀ ≫ H = a ≫ pullback.fst _ _ ∧
      ι₁ ≫ H = t.diagram ≫ pullback.fst _ _ ∧ H ≫ p = snd _ _ ≫ e ∧
        ∀ x, IsLocallyCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
  have hf : t.family ≫ pullback.snd p e = fst _ _ :=
    (sectionSpaceHomEquiv (pullback.snd p e) (𝟙 _) A _).property.trans (Category.comp_id _)
  refine ⟨(β_ A Δ[1]).hom ≫ t.family ≫ pullback.fst p e, ?_, ?_, ?_, fun x ↦ ?_⟩
  · have h : ι₀ ≫ (β_ A Δ[1]).hom = parameterEndpoint A 1 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [parameterEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [reassoc_of% h, ← Category.assoc, t.family_source, Category.assoc, endpointInclusion_fst]
  · have h : ι₁ ≫ (β_ A Δ[1]).hom = parameterEndpoint A 0 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [parameterEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [reassoc_of% h, ← Category.assoc, t.family_target, Category.assoc, endpointInclusion_fst]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hf, braiding_hom_fst_assoc]
  · have h : lift (SSet.const x) (𝟙 _) ≫ (β_ A Δ[1]).hom = lift (𝟙 _) (SSet.const x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h, ← Category.assoc]
    exact (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) _).1
      (t.isCocartesianEdge_family x).isLocallyCocartesianEdge

private theorem sourceDiagramOfEdge_fst {s : (Δ[0] : SSet.{u}) ⟶ S} (a : A ⟶ pullback p s)
    {e : (Δ[1] : SSet.{u}) ⟶ S} (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    sourceDiagramOfEdge p a he ≫ pullback.fst _ _ = a ≫ pullback.fst _ _ := by
  subst he
  simp [sourceDiagramOfEdge]

private theorem exists_fiber_map {w : (Δ[0] : SSet.{u}) ⟶ S} {t : S _⦋0⦌} (h : w = SSet.const t)
    (d : A ⟶ pullback p w) :
    ∃ b : A ⟶ strictFiber p t, b ≫ pullback.fst _ _ = d ≫ pullback.fst _ _ := by
  subst h
  exact ⟨d, rfl⟩

private theorem δ_one_comp_edge {s t : S _⦋0⦌} (f : Edge s t) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const s := by
  rw [stdSimplex.δ_one_eq_const, Quasicategory.const_zero_comp_edge]

private theorem δ_zero_comp_edge {s t : S _⦋0⦌} (f : Edge s t) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const t := by
  rw [stdSimplex.δ_zero_eq_const, Quasicategory.const_one_comp_edge]

private theorem IsLocallyCocartesianTransport.of_transport {s t : S _⦋0⦌} {f : Edge s t}
    {a : A ⟶ strictFiber p s}
    (d : Transport p (SSet.yonedaEquiv.symm f.edge) (sourceDiagramOfEdge p a (δ_one_comp_edge f)))
    {b : A ⟶ strictFiber p t} (hb : b ≫ pullback.fst _ _ = d.diagram ≫ pullback.fst _ _) :
    ∃ H, IsLocallyCocartesianTransport f a b H := by
  obtain ⟨H, h₀, h₁, h, h'⟩ := exists_cylinder_of_transport d
  exact ⟨H, h₀.trans (sourceDiagramOfEdge_fst _ _), h₁.trans hb.symm, h, h'⟩

/-- In a locally coCartesian fibration, every map to the fiber over the source of an edge `f` has a
transport along `f`. -/
theorem exists_isLocallyCocartesianTransport (hp : IsLocallyCocartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) (a : A ⟶ strictFiber p s) :
    ∃ (b : A ⟶ strictFiber p t) (H : A ⊗ Δ[1] ⟶ X), IsLocallyCocartesianTransport f a b H := by
  obtain ⟨d⟩ := nonempty_transport hp (SSet.yonedaEquiv.symm f.edge)
    (sourceDiagramOfEdge p a (δ_one_comp_edge f))
  obtain ⟨b, hb⟩ := exists_fiber_map (δ_zero_comp_edge f) d.diagram
  exact ⟨b, IsLocallyCocartesianTransport.of_transport d hb⟩

/-- A cone in a fiber of a locally coCartesian fibration is a relative colimit if all its transports
are colimits. -/
theorem isRelativeColimitDiagram_of_isLocallyCocartesianTransport [S.Quasicategory]
    (hp : IsLocallyCocartesianFibration p) {s : S _⦋0⦌}
    (a : simplicialRightCone K ⟶ strictFiber p s)
    (h : ∀ {t : S _⦋0⦌} (f : Edge s t) {b : simplicialRightCone K ⟶ strictFiber p t} {H},
      IsLocallyCocartesianTransport f a b H → IsColimitDiagram b) :
    IsRelativeColimitDiagram p (a ≫ pullback.fst _ _) := by
  refine (isRelativeColimitDiagram_iff_isColimitDiagram_transport hp a).2 fun e he d ↦ ?_
  obtain ⟨s', t, f, rfl⟩ : ∃ (s' t : S _⦋0⦌) (f : Edge s' t), SSet.yonedaEquiv.symm f.edge = e :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
  obtain rfl : s' = s := by
    have h := (δ_one_comp_edge f).symm.trans he
    exact Quasicategory.const_vertex_injective h
  have key {w : (Δ[0] : SSet.{u}) ⟶ S} (hw : w = SSet.const t)
      (d : simplicialRightCone K ⟶ pullback p w)
      (hd : ∀ b : simplicialRightCone K ⟶ strictFiber p t,
        b ≫ pullback.fst _ _ = d ≫ pullback.fst _ _ → IsColimitDiagram b) :
      IsColimitDiagram d := by
    subst hw
    exact hd d rfl
  refine key (δ_zero_comp_edge f) _ fun b hb ↦ ?_
  obtain ⟨H, hH⟩ := IsLocallyCocartesianTransport.of_transport d hb
  exact h f hH

/-! ### Colimits of sections -/

private noncomputable def edgeRestriction (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    sectionSpace p (𝟙 S) ⟶ sectionSpace (pullback.snd p e) (𝟙 _) :=
  sectionSpaceRestrictTo p e (Category.comp_id e) ≫
    sectionSpaceBaseChange p e (𝟙 _) e (Category.id_comp e)

private theorem mem_iff (e : (Δ[1] : SSet.{u}) ⟶ S) (σ : A ⟶ sectionSpace p (𝟙 S)) (k : A _⦋0⦌) :
    (σ ≫ edgeRestriction p e).app _ k ∈
      (cocartesianEdgeSections (pullback.snd p e) (𝟙 _)).obj (op ⦋0⦌) ↔
        IsCocartesianEdge (pullback.snd p e) (HigherToposTheory.sectionEdge p (σ.app _ k) e) := by
  rw [mem_cocartesianEdgeSections_obj_zero, isCocartesianEdge_iff_shared,
    ← sectionEdge_eq_restrict_baseChange]
  rfl

private theorem comp_fst_evalAtVertex {B Y T : SSet.{u}} {q : Y ⟶ B} (g : T ⟶ B)
    (c : A ⟶ sectionSpace q g) (j : T _⦋0⦌) : c ≫ pullback.fst _ _ ≫ evalAtVertex j Y =
      lift (SSet.const j) (𝟙 _) ≫ (sectionSpaceHomEquiv q g A c).val := by
  rw [← Category.assoc, comp_evalAtVertex]
  rfl

private theorem edgeRestriction_evalAtVertex (e : (Δ[1] : SSet.{u}) ⟶ S)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    edgeRestriction p e ≫ pullback.fst _ _ ≫ evalAtVertex i _ ≫ pullback.fst p e =
      pullback.fst _ _ ≫ evalAtVertex (e.app _ i) X := by
  have h := comp_fst_evalAtVertex (𝟙 _) (edgeRestriction p e) i
  have h' := comp_fst_evalAtVertex e (sectionSpaceRestrictTo p e (Category.comp_id e)) i
  rw [edgeRestriction, sectionSpaceBaseChange_val] at h
  have h₁ := congrArg (· ≫ pullback.fst p e) h
  simp only [Category.assoc, pullback.lift_fst] at h₁
  rw [← h', sectionSpaceRestrictTo_fst_assoc] at h₁
  rw [edgeRestriction, Category.assoc]
  refine h₁.trans (congrArg (pullback.fst _ _ ≫ ·) ?_)
  rw [comp_evalAtVertex, uncurry_pre, lift_whiskerRight_assoc, SSet.const_comp,
    ← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev]

private theorem exists_section_of_cylinder {e : (Δ[1] : SSet.{u}) ⟶ S} (H : A ⊗ Δ[1] ⟶ X)
    (hH : H ≫ p = snd _ _ ≫ e)
    (hH' : ∀ x, IsLocallyCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) :
    ∃ d : A ⟶ sectionSpace (pullback.snd p e) (𝟙 _),
      (∀ j, d ≫ pullback.fst _ _ ≫ evalAtVertex j _ ≫ pullback.fst p e =
        lift (𝟙 _) (SSet.const j) ≫ H) ∧
      ∀ v, d.app _ v ∈ (cocartesianEdgeSections (pullback.snd p e) (𝟙 _)).obj (op ⦋0⦌) := by
  let D : { g : Δ[1] ⊗ A ⟶ pullback p e // g ≫ pullback.snd p e = fst _ _ ≫ 𝟙 _ } :=
    ⟨(β_ _ _).hom ≫ pullback.lift H (snd _ _) hH, by
      rw [Category.assoc, pullback.lift_snd, braiding_hom_snd, Category.comp_id]⟩
  have hD : (sectionSpaceHomEquiv _ _ _ ((sectionSpaceHomEquiv _ (𝟙 _) _).symm D)).val =
      (β_ _ _).hom ≫ pullback.lift H (snd _ _) hH :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ D)
  refine ⟨(sectionSpaceHomEquiv _ (𝟙 _) _).symm D, fun j ↦ ?_, fun v ↦ ?_⟩
  · have h := congrArg (· ≫ pullback.fst p e)
      (comp_fst_evalAtVertex (𝟙 _) ((sectionSpaceHomEquiv _ (𝟙 _) _).symm D) j)
    rw [hD] at h
    simp only [Category.assoc, pullback.lift_fst] at h
    refine h.trans ?_
    rw [← Category.assoc]
    congr 1
  · rw [mem_cocartesianEdgeSections_obj_zero, sectionEdge_vertex, hD,
      ← isCocartesianEdge_iff_shared]
    have h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫ (β_ _ _).hom =
        lift (SSet.const v) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h₁]
    refine Quasicategory.isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id _ _ ?_ ?_
    · rw [Category.assoc, pullback.lift_snd, lift_snd]
    · rw [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e),
        Category.assoc, pullback.lift_fst]
      exact hH' v

/-- Two families of coCartesian sections over an edge with the same start are homotopic. -/
private theorem areHomotopic_of_source {e : (Δ[1] : SSet.{u}) ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd p e))
    {c d : A ⟶ sectionSpace (pullback.snd p e) (𝟙 _)}
    (hc : ∀ k, c.app _ k ∈ (cocartesianEdgeSections (pullback.snd p e) (𝟙 _)).obj (op ⦋0⦌))
    (hd : ∀ k, d.app _ k ∈ (cocartesianEdgeSections (pullback.snd p e) (𝟙 _)).obj (op ⦋0⦌))
    (h : c ≫ pullback.fst _ _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ ≫ pullback.fst p e =
      d ≫ pullback.fst _ _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ ≫ pullback.fst p e) :
    AreHomotopic c d := by
  let q := pullback.snd p e
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let E := cocartesianEdgeSections q (𝟙 Δ[1])
  have hr {c : A ⟶ sectionSpace q (𝟙 _)} (hc : ∀ k, c.app _ k ∈ E.obj (op ⦋0⦌)) :
      Subcomplex.range c ≤ E :=
    range_le_fullSubcategory_of_vertices (fun w ↦
      LeanFormalizations.Quasicategories.IsCocartesianEdge q
        (LeanFormalizations.Quasicategories.sectionEdge q (𝟙 _) (HomotopyCategory.objEquiv w))) c
      fun k ↦ (mem_cocartesianEdgeSections_obj_zero _ _ _).1 (hc k)
  have hs : trivialKanFibrations (cocartesianEdgeSectionSource q (𝟙 Δ[1])) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_cocartesianEdgeSectionSource q
      ((isCocartesianFibration_iff_shared q).1 hq) _
  have h' := (areHomotopic_of_comp_trivialKanFibration hs (f := Subcomplex.lift c (hr hc))
    (g := Subcomplex.lift d (hr hd)) ?_).comp_right E.ι
  · rwa [Subcomplex.lift_ι, Subcomplex.lift_ι] at h'
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, cocartesianEdgeSectionSource, Category.assoc,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc, edgeSectionEvaluation_fst_eq_family,
      edgeSectionEvaluation_fst_eq_family]
    have key (c : A ⟶ sectionSpace q (𝟙 _)) := comp_fst_evalAtVertex (𝟙 _) c
      (stdSimplex.obj₀Equiv.symm 0)
    have hδ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫
        stdSimplex.δ (1 : Fin 2) ▷ A = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    rw [reassoc_of% hδ, reassoc_of% hδ]
    refine pullback.hom_ext ?_ ?_
    · rw [← key, ← key]
      simpa only [Category.assoc] using h
    · rw [Category.assoc, Category.assoc, (sectionSpaceHomEquiv q (𝟙 _) A c).property,
        (sectionSpaceHomEquiv q (𝟙 _) A d).property]

/-- Let `c` be a colimit cone of sections that is computed pointwise. If the sections in the base of
the cone are coCartesian over the edge `f` and transport along `f` preserves the colimit at the
source of `f`, then all sections in the cone are coCartesian over `f`. -/
private theorem isCocartesianEdge_of_isLocallyCocartesianTransport
    (hp : IsLocallyCocartesianFibration p)
    {s t : S _⦋0⦌} (f : Edge s t) (c : simplicialRightCone K ⟶ sectionSpace p (𝟙 S))
    (h : ∀ s, IsRelativeColimitDiagram p (c ≫ pullback.fst _ _ ≫ evalAtVertex s X))
    (hK : ∀ k, IsCocartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm f.edge))
      (HigherToposTheory.sectionEdge p ((simplicialRightConeDiagram.app K ≫ c).app _ k)
        (SSet.yonedaEquiv.symm f.edge)))
    {b : simplicialRightCone K ⟶ strictFiber p t} {H}
    (hH : IsLocallyCocartesianTransport f (c ≫ strictFiberSectionEvaluation p s) b H)
    (hb : IsRelativeColimitDiagram p (b ≫ pullback.fst _ _)) (v) :
    IsCocartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm f.edge))
      (HigherToposTheory.sectionEdge p (c.app _ v) (SSet.yonedaEquiv.symm f.edge)) := by
  have : InnerFibration p := hp.1
  let e := SSet.yonedaEquiv.symm f.edge
  let q := pullback.snd p e
  have : InnerFibration q := inferInstance
  have hs : e.app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    Quasicategory.const_vertex_injective
      ((SSet.const_comp _ _).symm.trans (Quasicategory.const_zero_comp_edge f _))
  have ht : e.app _ (stdSimplex.obj₀Equiv.symm 1) = t :=
    Quasicategory.const_vertex_injective
      ((SSet.const_comp _ _).symm.trans (Quasicategory.const_one_comp_edge f _))
  have hs' : (c ≫ strictFiberSectionEvaluation p s) ≫ pullback.fst _ _ =
      c ≫ pullback.fst _ _ ≫ evalAtVertex s X := by
    rw [Category.assoc, strictFiberSectionEvaluation_fst]
  let c' := c ≫ edgeRestriction p e
  obtain ⟨d, hd, hdE⟩ := exists_section_of_cylinder H hH.comp_eq hH.isLocallyCocartesianEdge
  have hc (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
      c' ≫ pullback.fst _ _ ≫ evalAtVertex j _ ≫ pullback.fst p e =
        c ≫ pullback.fst _ _ ≫ evalAtVertex (e.app _ j) X := by
    rw [Category.assoc, edgeRestriction_evalAtVertex]
  have hcolim {x : simplicialRightCone K ⟶ sectionSpace q (𝟙 _)}
      (hx : ∀ j, IsRelativeColimitDiagram p
        (x ≫ pullback.fst _ _ ≫ evalAtVertex j _ ≫ pullback.fst p e)) : IsColimitDiagram x :=
    Quasicategory.isColimitDiagram_sectionSpace_of_pointwise q (𝟙 _) x fun j ↦
      isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p e) _ (hx j)
  have hc' : IsColimitDiagram c' := hcolim fun j ↦ (congrArg _ (hc j)).mpr (h _)
  have hd' : IsColimitDiagram d := hcolim fun j ↦ by
    refine (congrArg _ (hd j)).mpr ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j
    · exact (congrArg _ (hH.ι₀_comp.trans hs')).mpr (h s)
    · exact (congrArg _ hH.ι₁_comp).mpr hb
  have hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ c')
      (simplicialRightConeDiagram.app K ≫ d) := by
    refine areHomotopic_of_source (hp.2 e) (fun k ↦ (mem_iff e c _).2 (hK k)) (fun k ↦ hdE _) ?_
    have h₁ := congrArg (simplicialRightConeDiagram.app K ≫ ·) (hc (stdSimplex.obj₀Equiv.symm 0))
    have h₂ := congrArg (simplicialRightConeDiagram.app K ≫ ·) (hd (stdSimplex.obj₀Equiv.symm 0))
    refine (Category.assoc _ _ _).trans (h₁.trans (Eq.trans ?_
      (h₂.symm.trans (Category.assoc _ _ _).symm)))
    refine congrArg (simplicialRightConeDiagram.app K ≫ ·) ?_
    exact (congrArg (fun s ↦ c ≫ pullback.fst _ _ ≫ evalAtVertex s X) hs).trans
      (hH.ι₀_comp.trans hs').symm
  have : (sectionSpace q (𝟙 _)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  obtain ⟨i⟩ :=
    (areHomotopic_of_isColimitDiagram_of_areHomotopic_base hc' hd' hbase).nonempty_iso_app v
  refine (mem_iff e c v).1 ((mem_cocartesianEdgeSections_obj_zero _ _ _).2 ?_)
  exact isCocartesianEdge_sectionEdge_of_iso q i.symm
    ((mem_cocartesianEdgeSections_obj_zero _ _ _).1 (hdE v))

/-- **Colimits of sections.** Let `f` be a diagram of sections of a locally coCartesian fibration
`p` that send the edges in `E` to locally coCartesian edges. Suppose that the value of `f` at each
vertex has a colimit relative to `p` in the fiber, and that these colimits remain relative colimits
after transport along the edges in `E`. Then `f` has a colimit among the sections that send the
edges in `E` to locally coCartesian edges, and it is computed pointwise. -/
theorem exists_isColimitDiagram_edgeCocartesianSections (hp : IsLocallyCocartesianFibration p)
    (E : Set ((Δ[1] : SSet.{u}) ⟶ S)) (f : K ⟶ (edgeCocartesianSections p E : SSet.{u}))
    (h : ∀ s, ∃ c : simplicialRightCone K ⟶ strictFiber p s,
      simplicialRightConeDiagram.app K ≫ c =
        f ≫ (edgeCocartesianSections p E).ι ≫ strictFiberSectionEvaluation p s ∧
          IsRelativeColimitDiagram p (c ≫ pullback.fst _ _))
    (h' : ∀ {s t : S _⦋0⦌} (g : Edge s t), SSet.yonedaEquiv.symm g.edge ∈ E →
      ∀ c : simplicialRightCone K ⟶ strictFiber p s, simplicialRightConeDiagram.app K ≫ c =
        f ≫ (edgeCocartesianSections p E).ι ≫ strictFiberSectionEvaluation p s →
          IsRelativeColimitDiagram p (c ≫ pullback.fst _ _) →
          ∀ {b H}, IsLocallyCocartesianTransport g c b H →
            IsRelativeColimitDiagram p (b ≫ pullback.fst _ _)) :
    ∃ c : simplicialRightCone K ⟶ (edgeCocartesianSections p E : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c ∧
        ∀ s, IsRelativeColimitDiagram p (c ≫ (edgeCocartesianSections p E).ι ≫
          strictFiberSectionEvaluation p s ≫ pullback.fst _ _) := by
  have : InnerFibration p := hp.1
  have hev (s) : strictFiberSectionEvaluation p s ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ evalAtVertex s X := strictFiberSectionEvaluation_fst p s
  obtain ⟨c, hcf, hc, hc'⟩ := Quasicategory.exists_isColimitDiagram_sectionSpace p (𝟙 S)
    (f ≫ (edgeCocartesianSections p E).ι) fun s ↦ by
      obtain ⟨c, hc, hc'⟩ := h s
      refine ⟨c ≫ pullback.fst _ _, ?_, ?_, hc'⟩
      · rw [← Category.assoc, hc]
        simp only [Category.assoc, hev]
      · rw [Category.assoc, pullback.condition, SSet.comp_const, NatTrans.id_app]
        rfl
  have hcE (v) : c.app _ v ∈ (edgeCocartesianSections p E).obj (op ⦋0⦌) := by
    refine (mem_fullSubcategory_obj_zero _ _).2 fun e he ↦ ?_
    obtain ⟨s, t, g, rfl⟩ : ∃ (s t : S _⦋0⦌) (g : Edge s t), SSet.yonedaEquiv.symm g.edge = e :=
      ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
    obtain ⟨b, H, hH⟩ := exists_isLocallyCocartesianTransport hp g
      (c ≫ strictFiberSectionEvaluation p s)
    refine isCocartesianEdge_of_isLocallyCocartesianTransport hp g c hc' (fun k ↦ ?_) hH
      (h' g he _ ?_ ?_ hH) v
    · rw [hcf]
      exact (mem_fullSubcategory_obj_zero _ _).1 (f.app _ k).2 _ he
    · rw [← Category.assoc, hcf, Category.assoc]
    · refine (congrArg (IsRelativeColimitDiagram p) ?_).mpr (hc' s)
      exact (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (hev s))
  let c' : simplicialRightCone K ⟶ (edgeCocartesianSections p E : SSet.{u}) :=
    Subcomplex.lift c (range_le_fullSubcategory_of_vertices _ c fun v ↦
      (mem_fullSubcategory_obj_zero _ _).1 (hcE v))
  have hc'' : c' ≫ (edgeCocartesianSections p E).ι = c := Subcomplex.lift_ι _ _
  refine ⟨c', ?_, isColimitDiagram_of_fullSubcategory _ c' (hc''.symm ▸ hc), fun s ↦ ?_⟩
  · rw [← cancel_mono (edgeCocartesianSections p E).ι, Category.assoc, hc'', hcf]
  · refine (congrArg (IsRelativeColimitDiagram p) ?_).mpr (hc' s)
    rw [hev]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc'')

end HigherAlgebra.Fibrations
