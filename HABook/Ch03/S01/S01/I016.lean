module

public import HASpec.Ch03.S01.S01.I016
import all HABook.Ch03.S01.S01.I002
import HigherAlgebra.Operad.ActiveFiberComparison
import HigherAlgebra.Operad.ConcatenationUniqueness
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import HigherAlgebra.Quasicategory.EdgeTransport
import all HigherAlgebra.Operad.BaseChange
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.CartesianMappingFibers
import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import LeanFormalizations.Quasicategories.CocartesianBaseChange

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.RelativeColimitEdgeTransport
open HigherAlgebra.Quasicategory (IsEdgeTransport exists_isEdgeTransport quasicategory_strictFiber)
open scoped Simplicial

universe u

namespace HABook

/-- Convert the actual coCartesian family used for an HA pushforward to the
section transport used in HTT's relative colimit criterion. -/
private theorem exists_transport_of_isEdgeTransport {C O : SSet.{u}} {q : C ⟶ O}
    {W Z : O _⦋0⦌} {m : Edge W Z}
    {F : strictFiber q W ⟶ strictFiber q Z}
    {H : strictFiber q W ⊗ (Δ[1] : SSet.{u}) ⟶ C} (hH : IsEdgeTransport q m F H) :
    let e := SSet.yonedaEquiv.symm m.edge
    let hW : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const W := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.src_eq, SSet.yonedaEquiv_symm_zero]
    let hZ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const Z := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.tgt_eq, SSet.yonedaEquiv_symm_zero]
    ∃ t : Transport q e (𝟙 (endpointFiber q e 1)),
      t.diagram = (pullback.congrHom rfl hW).hom ≫ F ≫ (pullback.congrHom rfl hZ).inv := by
  dsimp only
  let e := SSet.yonedaEquiv.symm m.edge
  let I : SSet.{u} := Δ[1]
  let A := endpointFiber q e 1
  let eW : A ≅ strictFiber q W :=
    pullback.congrHom rfl (by dsimp only [e]; rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.src_eq, SSet.yonedaEquiv_symm_zero])
  let eZ : endpointFiber q e 0 ≅ strictFiber q Z :=
    pullback.congrHom rfl (by dsimp only [e]; rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.tgt_eq, SSet.yonedaEquiv_symm_zero])
  let p := pullback.snd q e
  let b : (I ⊗ A) ⟶ (strictFiber q W ⊗ I) := lift (snd _ _ ≫ eW.hom) (fst _ _)
  let family : I ⊗ A ⟶ pullback q e :=
    pullback.lift (b ≫ H) (fst _ _) (by
      rw [Category.assoc, hH.comp_eq, ← Category.assoc, CartesianMonoidalCategory.lift_snd])
  let eqv := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p (𝟙 I) A
  let sections := eqv.symm ⟨family, by simp [p, family]⟩
  have hsections : (eqv sections).val = family :=
    congrArg Subtype.val (Equiv.apply_symm_apply eqv _)
  have hsectionsCocart : ∀ a : A _⦋0⦌,
      LeanFormalizations.Quasicategories.IsCocartesianEdge p
        (LeanFormalizations.Quasicategories.sectionEdge p (𝟙 I) (sections.app (op ⦋0⦌) a)) := by
    intro a
    rw [LeanFormalizations.Quasicategories.sectionEdge_vertex, hsections]
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback q e)
    rw [Category.assoc, pullback.lift_fst]
    have hb : lift (𝟙 I) (SSet.const a) ≫ b =
        lift (SSet.const (eW.hom.app (op ⦋0⦌) a)) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [b, SSet.const_comp]
      · simp [b]
    rw [← Category.assoc, hb]
    exact (isCocartesianEdge_iff_shared _ _).1 (hH.isCocartesianEdge _)
  let t : A ⟶ (edgeSections q e : SSet.{u}) := (edgeSections q e).lift sections (by
    rintro n _ ⟨a, rfl⟩ v
    have h := ConcreteCategory.congr_hom (sections.naturality v.op) a
    change sections.app (op ⦋0⦌) (A.map v.op a) =
      (LeanFormalizations.Quasicategories.sectionSpace p (𝟙 I)).map v.op (sections.app n a) at h
    rw [← h]
    exact hsectionsCocart (A.map v.op a))
  have eval (i : Fin 2) :
      t ≫ (edgeSections q e).ι ≫ LeanFormalizations.Quasicategories.edgeSectionEvaluation p (𝟙 I) i ≫
          (edgeEndpointFiberIso q e i).hom ≫ pullback.fst q (stdSimplex.δ i ≫ e) =
        lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ I))) (𝟙 A) ≫ family ≫ pullback.fst q e := by
    rw [← Category.assoc t, show t ≫ (edgeSections q e).ι = sections from Subcomplex.lift_ι _ _]
    have hh : (edgeEndpointFiberIso q e i).hom ≫ pullback.fst q (stdSimplex.δ i ≫ e) =
        pullback.fst p (stdSimplex.δ i ≫ 𝟙 I) ≫ pullback.fst q e := by
      simp [edgeEndpointFiberIso, pullback.congrHom_hom, pullback.map, p]; rfl
    rw [hh, ← Category.assoc (LeanFormalizations.Quasicategories.edgeSectionEvaluation p (𝟙 I) i),
      ← Category.assoc sections, LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family,
      hsections]
    have hj :
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ stdSimplex.δ i ▷ A =
          lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ I))) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
        rw [SSet.const_comp]
        congr 1
        nth_rewrite 2 [← Category.id_comp (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ I)]
        rw [SSet.yonedaEquiv_comp]
        congr 1
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · simp
    rw [← Category.assoc (lift _ _) (stdSimplex.δ i ▷ A), hj, Category.assoc]
  have heval (i : Fin 2) :
      lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ I))) (𝟙 A) ≫ family ≫ pullback.fst q e =
        eW.hom ≫ lift (𝟙 _) (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ I))) ≫ H := by
    rw [pullback.lift_fst]
    simp only [b, ← Category.assoc]
    congr 1
  have ht : t ≫ source q e = 𝟙 A := by
    apply pullback.hom_ext
    · simp only [source, LeanFormalizations.Quasicategories.cocartesianEdgeSectionSource, Category.assoc]
      rw [eval 1, heval 1]
      rw [show lift (𝟙 (strictFiber q W)) (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I))) = ι₀ from rfl,
        hH.ι₀_comp]
      simp [eW, pullback.congrHom_hom, pullback.map]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨t, ht⟩, ?_⟩
  change t ≫ target q e = eW.hom ≫ F ≫ eZ.inv
  apply pullback.hom_ext
  · simp only [target, Category.assoc]
    rw [eval 0, heval 0]
    rw [show lift (𝟙 (strictFiber q W)) (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I))) = ι₁ from rfl,
      hH.ι₁_comp]
    simp [eZ, pullback.congrHom_inv, pullback.map]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _


/-- Over the prescribed base edge, the fixed lifting restriction is trivial exactly when the
image under the supplied pushforward is colimiting in the original strict target fiber. -/
private theorem targetSliceRestriction_iff_isColimitDiagram_pushforward {C O K : SSet.{u}}
    {q : C ⟶ O} (hq : IsCocartesianFibration q)
    {W Z : O _⦋0⦌} {m : Edge W Z} {F : strictFiber q W ⟶ strictFiber q Z}
    {H : strictFiber q W ⊗ (Δ[1] : SSet.{u}) ⟶ C} (hH : IsEdgeTransport q m F H)
    (a : simplicialRightCone K ⟶ strictFiber q W) :
    let e := SSet.yonedaEquiv.symm m.edge
    let hW : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const W := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.src_eq, SSet.yonedaEquiv_symm_zero]
    trivialKanFibrations
      (targetSliceRestriction (pullback.snd q e) (simplicialJoinInl K Δ[0])
        (sourceDiagramOfEdge q a hW ≫ endpointInclusion q e 1)) ↔
      IsColimitDiagram (a ≫ F) := by
  dsimp only
  let e := SSet.yonedaEquiv.symm m.edge
  have hW : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const W := by
    dsimp only [e]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.src_eq, SSet.yonedaEquiv_symm_zero]
  have hZ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const Z := by
    dsimp only [e]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.tgt_eq, SSet.yonedaEquiv_symm_zero]
  let b := sourceDiagramOfEdge q a hW
  obtain ⟨σ, hσ⟩ := exists_transport_of_isEdgeTransport hH
  change σ.diagram = (pullback.congrHom rfl hW).hom ≫ F ≫ (pullback.congrHom rfl hZ).inv at hσ
  let t : Transport q e b := ⟨b ≫ σ.val, by rw [Category.assoc, σ.property, Category.comp_id]⟩
  have hd : t.diagram = (a ≫ F) ≫ (pullback.congrHom rfl hZ).inv := by
    change (b ≫ σ.val) ≫ target q e = _
    rw [Category.assoc]
    change b ≫ σ.diagram = _
    rw [hσ]
    simp only [b, sourceDiagramOfEdge, Category.assoc, Iso.inv_hom_id_assoc]
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have hqLoc : IsLocallyCocartesianFibration q :=
    ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1,
      fun e ↦ isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq⟩
  let : InnerFibration q := hqLoc.innerFibration
  let : (strictFiber q Z).Quasicategory := quasicategory_strictFiber Z
  let : InnerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff q).1 inferInstance))
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (endpointFiber q e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  calc
    _ ↔ trivialKanFibrations (targetSliceRestriction (pullback.snd q e) k
        (t.diagram ≫ endpointInclusion q e 0)) :=
      t.trivialKanFibrations_targetSliceRestriction_iff hqLoc k
    _ ↔ IsColimitDiagram t.diagram := t.isColimitDiagram_iff_targetSliceRestriction.symm
    _ ↔ IsColimitDiagram (a ≫ F) := by
      rw [hd]
      exact isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (pullback.congrHom rfl hZ).inv) (a ≫ F)


/-- At the vertex given by the original edge, the weak test concerns precisely the
strict fibers of the target-slice restriction. -/
private theorem targetSliceRestriction_iff_normalizedFibers {C O K L : SSet.{u}}
    {q : C ⟶ O} [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ O}
    (b : L ⟶ pullback q e) {a : L ⟶ C} (hb : b ≫ pullback.fst q e = a)
    (k : K ⟶ L) [Mono k] :
    trivialKanFibrations (targetSliceRestriction (pullback.snd q e) k b) ↔
      ∀ (v : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory k a q),
        v ≫ pullback.snd _ _ = edgeSliceCanonicalVertex b hb →
        LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
          (terminal.from (pullback (simplicialUndercategoryRelativeComparison k a q) v)) := by
  constructor
  · exact fun h ↦ contractibleFiber_of_edgeSliceRestriction b hb k h
  · intro h
    let w := targetSliceRestriction (pullback.snd q e) k b
    let l := edgeSliceIntoRelative b hb k
    let c := simplicialUndercategoryRelativeComparison k a q
    have pb := edgeSlice_isPullback b hb k
    have hw : IsLeftFibration w := (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback pb
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison k a q)))
    apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers w hw
    intro x
    have hx : (x ≫ l) ≫ pullback.snd _ _ = edgeSliceCanonicalVertex b hb := by
      have hl : l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ edgeSliceCanonicalVertex b hb := by
        dsimp only [l, edgeSliceIntoRelative]
        exact pullback.lift_snd _ _ _
      rw [Category.assoc, hl, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (x ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
    let i : pullback w x ≅ pullback c (x ≫ l) :=
      ((IsPullback.of_hasPullback w x).paste_horiz pb).isoPullback
    exact hasSimplicialHomotopyInverse_of_arrowIso i.symm (Iso.refl _)
      (terminalIsTerminal.hom_ext _ _) (h (x ≫ l) hx)


private theorem normalizedBaseVertex_projection {O K : SSet.{u}}
    {b : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O} {s : (Δ[0] : SSet.{u}) ⟶ O}
    (hb : b = constantCone _ s) (e : (Δ[1] : SSet.{u}) ⟶ O)
    (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    normalizedBaseVertex b hb e he ≫ simplicialUndercategoryProjection b =
      stdSimplex.δ (0 : Fin 2) ≫ e := by
  subst b
  simp only [normalizedBaseVertex, eqToHom_refl, Category.comp_id]
  rw [simplicialUndercategoryProjection_homEquiv]
  simp only [undercategoryEdgeVertex, Equiv.apply_symm_apply, ← Category.assoc, collapseToEdge_inr]

/-- The normalization of a lifting fiber preserves its endpoint in the base. Thus one can
apply the fixed-edge test with an arbitrary restriction on those endpoints, including arity one. -/
private theorem contractibleFibers_iff_targetSliceRestrictions {C O K : SSet.{u}}
    [O.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    {s : (Δ[0] : SSet.{u}) ⟶ O} (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s)
    (selected : ((Δ[0] : SSet.{u}) ⟶ O) → Prop) :
    let k := simplicialJoinInl K (Δ[0] : SSet.{u})
    let A := a ≫ pullback.fst q s
    (∀ v : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory k A q,
      selected (v ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (A ≫ q)) →
      LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (terminal.from (pullback (simplicialUndercategoryRelativeComparison k A q) v))) ↔
    ∀ (e : (Δ[1] : SSet.{u}) ⟶ O) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s),
      selected (stdSimplex.δ (0 : Fin 2) ≫ e) →
      trivialKanFibrations (targetSliceRestriction (pullback.snd q e) k
        (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1)) := by
  dsimp only
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let A := a ≫ pullback.fst q s
  let c := simplicialUndercategoryRelativeComparison k A q
  have ha : A ≫ q = constantCone _ s := by
    rw [show A = a ≫ pullback.fst q s from rfl, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hb (e : (Δ[1] : SSet.{u}) ⟶ O) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
      ((sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1) ≫ pullback.fst q e) = A :=
    sourceDiagramOfEdge_inclusion_fst a he
  have hbProj (e : (Δ[1] : SSet.{u}) ⟶ O) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
      (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1) ≫ pullback.snd q e =
        constantCone _ (stdSimplex.δ (1 : Fin 2)) := by
    rw [Category.assoc, endpointInclusion_over_edge, ← Category.assoc]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hbase (e : (Δ[1] : SSet.{u}) ⟶ O) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
      edgeSliceCanonicalVertex (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1) (hb e he) =
        normalizedBaseVertex (A ≫ q) ha e he :=
    edgeSliceCanonicalVertex_eq_normalizedBaseVertex _ (hb e he) he (hbProj e he) ha
  constructor
  · intro h e he hsel
    apply (targetSliceRestriction_iff_normalizedFibers _ (hb e he) k).2
    intro v hv
    apply h v
    have hv' : v ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (A ≫ q) =
        stdSimplex.δ (0 : Fin 2) ≫ e := by
      rw [← Category.assoc, hv, hbase e he, normalizedBaseVertex_projection ha e he]
    exact hv'.symm ▸ hsel
  · intro h v hv
    obtain ⟨e, he, H, h₀, h₁, hp⟩ :=
      exists_coherent_normalizedBaseVertex (A ≫ q) ha (v ≫ pullback.snd _ _)
    have hpoint : stdSimplex.δ (0 : Fin 2) ≫ e =
        v ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (A ≫ q) := by
      rw [← normalizedBaseVertex_projection ha e he, ← h₁, Category.assoc, hp, ← Category.assoc]
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const SSet.coherentIso.x₁ ≫
        stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp, Category.assoc]
    obtain ⟨G, w₀, w⟩ := exists_coherentRelativeUndercategoryLift k A v H h₀
      (by simpa only [Category.assoc] using hp)
    have htest := (targetSliceRestriction_iff_normalizedFibers _ (hb e he) k).1
      (h e he (hpoint.symm ▸ hv)) (SSet.const SSet.coherentIso.x₁ ≫ G)
      ((Category.assoc _ _ _).trans ((congrArg (SSet.const SSet.coherentIso.x₁ ≫ ·) w).trans
        (h₁.trans (hbase e he).symm)))
    have hw := (contractibleFibers_iff_of_coherentPath c
      (isLeftFibration_simplicialUndercategoryRelativeComparison k A q) G).2 htest
    change LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (terminal.from (pullback c v))
    exact w₀ ▸ hw


/-- A pullback of the relative comparison tests the fixed edges whose endpoints are
represented in its target. The covering condition specifies the vertices of that pullback. -/
private theorem trivialKanFibrations_iff_selectedTargetSliceRestrictions
    {C O K U V : SSet.{u}} [O.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    {s : (Δ[0] : SSet.{u}) ⟶ O} (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s)
    {φ : U ⟶ V} (α : U ⟶ simplicialUndercategory (a ≫ pullback.fst q s))
    (β : V ⟶ relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) (a ≫ pullback.fst q s) q)
    (pb : IsPullback α φ
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) (a ≫ pullback.fst q s) q) β)
    (selected : ((Δ[0] : SSet.{u}) ⟶ O) → Prop)
    (hcover : ∀ v : (Δ[0] : SSet.{u}) ⟶
        relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) (a ≫ pullback.fst q s) q,
      selected (v ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection ((a ≫ pullback.fst q s) ≫ q))
        ↔ ∃ w : (Δ[0] : SSet.{u}) ⟶ V, w ≫ β = v) :
    trivialKanFibrations φ ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ O) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s),
        selected (stdSimplex.δ (0 : Fin 2) ≫ e) →
        trivialKanFibrations (targetSliceRestriction (pullback.snd q e) (simplicialJoinInl K Δ[0])
          (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1)) := by
  have hnorm := contractibleFibers_iff_targetSliceRestrictions a selected
  dsimp only at hnorm
  refine Iff.trans ?_ hnorm
  let A := a ≫ pullback.fst q s
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let c := simplicialUndercategoryRelativeComparison k A q
  have hi (w : (Δ[0] : SSet.{u}) ⟶ V) : pullback φ w ≅ pullback c (w ≫ β) :=
    ((IsPullback.of_hasPullback φ w).paste_horiz pb).isoPullback
  constructor
  · intro h v hv
    obtain ⟨w, rfl⟩ := (hcover v).1 hv
    refine hasSimplicialHomotopyInverse_of_arrowIso (f := terminal.from (pullback φ w))
      (hi w) (Iso.refl _) (terminalIsTerminal.hom_ext _ _) ?_
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms, ← terminal.comp_from (pullback.snd φ w)]
    let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback φ w) h)
      (trivialKanFibrations.of_isIso _)
  · intro h
    have hφ : IsLeftFibration φ := (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback pb
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison k A q)))
    apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers φ hφ
    intro w
    exact hasSimplicialHomotopyInverse_of_arrowIso (hi w).symm (Iso.refl _)
      (terminalIsTerminal.hom_ext _ _) (h (w ≫ β) ((hcover _).2 ⟨w, rfl⟩))


/-- Once the weak comparison is identified as the selected pullback, it detects exactly
the supplied coCartesian pushforwards into the selected strict target fibers. -/
private theorem trivialKanFibrations_iff_selectedPushforwards
    {C O K U V : SSet.{u}} [O.Quasicategory] {q : C ⟶ O} (hq : IsCocartesianFibration q)
    {W : O _⦋0⦌} (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q W)
    {φ : U ⟶ V} (α : U ⟶ simplicialUndercategory (a ≫ pullback.fst q (SSet.const W)))
    (β : V ⟶ relativeSimplicialUndercategory (simplicialJoinInl K Δ[0])
      (a ≫ pullback.fst q (SSet.const W)) q)
    (pb : IsPullback α φ (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0])
      (a ≫ pullback.fst q (SSet.const W)) q) β)
    (selected : ((Δ[0] : SSet.{u}) ⟶ O) → Prop)
    (hcover : ∀ v : (Δ[0] : SSet.{u}) ⟶
        relativeSimplicialUndercategory (simplicialJoinInl K Δ[0])
          (a ≫ pullback.fst q (SSet.const W)) q,
      selected (v ≫ pullback.snd _ _ ≫
        simplicialUndercategoryProjection ((a ≫ pullback.fst q (SSet.const W)) ≫ q))
        ↔ ∃ w : (Δ[0] : SSet.{u}) ⟶ V, w ≫ β = v) :
    trivialKanFibrations φ ↔
      ∀ (Z : O _⦋0⦌) (m : Edge W Z), selected (SSet.const Z) →
        ∀ (F : strictFiber q W ⟶ strictFiber q Z) (H : strictFiber q W ⊗ Δ[1] ⟶ C),
          IsEdgeTransport q m F H → IsColimitDiagram (a ≫ F) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  refine (trivialKanFibrations_iff_selectedTargetSliceRestrictions a α β pb selected hcover).trans ?_
  constructor
  · intro h Z m hsel F H hH
    let e := SSet.yonedaEquiv.symm m.edge
    have hW : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const W := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.src_eq, SSet.yonedaEquiv_symm_zero]
    have hZ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const Z := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, m.tgt_eq, SSet.yonedaEquiv_symm_zero]
    exact (targetSliceRestriction_iff_isColimitDiagram_pushforward hq hH a).1
      (h e hW (hZ.symm ▸ hsel))
  · intro h e he hsel
    let d : O _⦋1⦌ := SSet.yonedaEquiv e
    let Z := O.δ (0 : Fin 2) d
    have hd : SSet.yonedaEquiv.symm d = e := Equiv.symm_apply_apply _ _
    have hW : O.δ (1 : Fin 2) d = W := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hd, SSet.yonedaEquiv_symm_zero]
      exact he
    let m : Edge W Z := ⟨d, hW, rfl⟩
    have hZ : SSet.const Z = stdSimplex.δ (0 : Fin 2) ≫ e := by
      rw [← hd, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    obtain ⟨F, H, hH⟩ := exists_isEdgeTransport hq m
    have hresult := (targetSliceRestriction_iff_isColimitDiagram_pushforward hq hH a).2
      (h Z m (hZ.symm ▸ hsel) F H hH)
    have reindex (f : (Δ[1] : SSet.{u}) ⟶ O) (hf : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const W)
        (hfe : f = e) (ht : trivialKanFibrations
          (targetSliceRestriction (pullback.snd q f) (simplicialJoinInl K Δ[0])
            (sourceDiagramOfEdge q a hf ≫ endpointInclusion q f 1))) :
        trivialKanFibrations (targetSliceRestriction (pullback.snd q e) (simplicialJoinInl K Δ[0])
          (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1)) := by
      subst f
      exact ht
    exact reindex _ _ hd hresult


/-- Restricting the base to active maps leaves the original strict fibers unchanged. -/
private theorem originalFiberSquare {A B C O : SSet.{u}} {i : A ⟶ C} {j : B ⟶ O}
    {p : A ⟶ B} {q : C ⟶ O} (sq : IsPullback i p q j) (x : B _⦋0⦌) :
    IsPullback (pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ≫ i)
      (pullback.snd p (SSet.const x)) q (SSet.const (j.app _ x)) := by
  have h := (IsPullback.of_hasPullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)).paste_horiz sq
  rw [SSet.const_comp] at h
  exact h

/-- Lift the supplied cylinder, keeping both prescribed endpoint maps. -/
private theorem originalFiberTransport {A B C O : SSet.{u}} {i : A ⟶ C} {j : B ⟶ O}
    {p : A ⟶ B} {q : C ⟶ O} (sq : IsPullback i p q j) {W Z : B _⦋0⦌} (m : Edge W Z)
    {F : strictFiber q (j.app _ W) ⟶ strictFiber q (j.app _ Z)}
    {H : strictFiber q (j.app _ W) ⊗ Δ[1] ⟶ C} (ht : IsEdgeTransport q (m.map j) F H) :
    ∃ L, IsEdgeTransport p m
      ((originalFiberSquare sq W).isoPullback.hom ≫ F ≫ (originalFiberSquare sq Z).isoPullback.inv) L :=
  HigherAlgebra.Operad.isEdgeTransport_of_isPullback sq (g := m) ht
    (originalFiberSquare sq W).isoPullback_hom_fst (originalFiberSquare sq Z).isoPullback_hom_fst

/-- The active test can be evaluated on the original concatenated cone and on
every prescribed pushforward in the ambient fibration. -/
private theorem activeTest_iff_originalPushforwards
    {A B C O K : SSet.{u}} [O.Quasicategory] [B.Quasicategory]
    {i : A ⟶ C} {j : B ⟶ O} {p : A ⟶ B} {q : C ⟶ O}
    (sq : IsPullback i p q j) (hq : IsCocartesianFibration q)
    {W Z : B _⦋0⦌} (m : Edge W Z)
    (a : simplicialRightCone K ⟶ strictFiber q (j.app _ W)) :
    (∀ (G : strictFiber p W ⟶ strictFiber p Z) (L : strictFiber p W ⊗ Δ[1] ⟶ A),
      IsEdgeTransport p m G L →
        IsColimitDiagram ((a ≫ (originalFiberSquare sq W).isoPullback.inv) ≫ G)) ↔
    (∀ (F : strictFiber q (j.app _ W) ⟶ strictFiber q (j.app _ Z))
        (H : strictFiber q (j.app _ W) ⊗ Δ[1] ⟶ C),
      IsEdgeTransport q (m.map j) F H → IsColimitDiagram (a ≫ F)) := by
  have hp := isCocartesianFibration_of_isPullback sq hq
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : (strictFiber q (j.app _ Z)).Quasicategory := quasicategory_strictFiber _
  let : (strictFiber p Z).Quasicategory := quasicategory_strictFiber _
  let b := a ≫ (originalFiberSquare sq W).isoPullback.inv
  have compare (F : strictFiber q (j.app _ W) ⟶ strictFiber q (j.app _ Z)) :
      IsColimitDiagram (b ≫ (originalFiberSquare sq W).isoPullback.hom ≫ F ≫
        (originalFiberSquare sq Z).isoPullback.inv) ↔ IsColimitDiagram (a ≫ F) := by
    have h : b ≫ (originalFiberSquare sq W).isoPullback.hom ≫ F ≫
        (originalFiberSquare sq Z).isoPullback.inv =
        (a ≫ F) ≫ (originalFiberSquare sq Z).isoPullback.inv := by
      simp only [b, Category.assoc, Iso.inv_hom_id_assoc]
    refine Iff.trans (iff_of_eq (congrArg IsColimitDiagram h)) ?_
    exact isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (originalFiberSquare sq Z).isoPullback.inv) (a ≫ F)
  constructor
  · intro h F H ht
    obtain ⟨L, hL⟩ := originalFiberTransport sq m ht
    exact (compare F).1 (h _ L hL)
  · intro h G L hL
    obtain ⟨F, H, ht⟩ := exists_isEdgeTransport hq (m.map j)
    obtain ⟨L', hL'⟩ := originalFiberTransport sq m ht
    exact (targetSliceRestriction_iff_isColimitDiagram_pushforward hp hL b).1
      ((targetSliceRestriction_iff_isColimitDiagram_pushforward hp hL' b).2
        ((compare F).2 (h F H ht)))

/-- The unary restriction sees exactly the vertices whose projected endpoint
lies over the prescribed arity. The target object itself remains in the original fiber. -/
private theorem unaryVertexCoverage {A B C O S D K V : SSet.{u}}
    {i : A ⟶ C} [Mono i] {j : B ⟶ O} {p : A ⟶ B} {q : C ⟶ O}
    (comm : i ≫ q = p ≫ j) (r : O ⟶ S) (t : (Δ[0] : SSet.{u}) ⟶ S)
    (v : pullback (q ≫ r) t ⟶ A) (hv : v ≫ i = pullback.fst _ _)
    (k : K ⟶ D) (d : D ⟶ A) {β : V ⟶ relativeSimplicialUndercategory k d p}
    {γ : V ⟶ pullback (q ≫ r) t}
    (sq : IsPullback β γ (relativeSimplicialUndercategoryProjection k d p) v)
    (x : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory k d p) :
    (x ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (d ≫ p)) ≫ j ≫ r = t ↔
      ∃ w : (Δ[0] : SSet.{u}) ⟶ V, w ≫ β = x := by
  let π := relativeSimplicialUndercategoryProjection k d p
  have base : π ≫ p = pullback.snd _ _ ≫ simplicialUndercategoryProjection (d ≫ p) := by
    have h := congrArg (· ≫ simplicialUndercategoryProjection (k ≫ d ≫ p))
      (pullback.condition (f := simplicialUndercategoryChange (r := k ≫ d ≫ p)
        (k ≫ d) (𝟙 K) p (by simp))
        (g := simplicialUndercategoryChange (d ≫ p) k (𝟙 _) (by simp)))
    simp only [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  have eq : (x ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (d ≫ p)) ≫ j ≫ r =
      ((x ≫ π) ≫ i) ≫ q ≫ r := by
    rw [← base, Category.assoc (x ≫ π) i, ← Category.assoc i, comm]
    simp only [Category.assoc]
  rw [eq]
  constructor
  · intro h
    let y := pullback.lift ((x ≫ π) ≫ i) (𝟙 _) (h.trans (Category.id_comp t).symm)
    have hy : x ≫ π = y ≫ v := by
      apply (cancel_mono i).1
      rw [Category.assoc y, hv, pullback.lift_fst]
    exact ⟨sq.lift x y hy, sq.lift_fst _ _ _⟩
  · rintro ⟨w, rfl⟩
    change (((w ≫ β) ≫ relativeSimplicialUndercategoryProjection k d p) ≫ i) ≫ q ≫ r = t
    rw [Category.assoc w β, sq.w, ← Category.assoc w γ, Category.assoc (w ≫ γ) v, hv,
      Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext ((w ≫ γ) ≫ pullback.snd (q ≫ r) t) (𝟙 _), Category.id_comp]

/-- Apply the relative test after concatenation. The active edge and the
induced cylinder on the right live in the original operads. -/
private theorem unaryComparison_iff_originalPushforwards
    {A C O S K U V : SSet.{u}} [O.Quasicategory] {B : O.Subcomplex}
    [(B : SSet.{u}).Quasicategory] {i : A ⟶ C} [Mono i]
    {p : A ⟶ (B : SSet.{u})} {q : C ⟶ O}
    (sq : IsPullback i p q B.ι) (hq : IsCocartesianFibration q)
    (r : O ⟶ S) (t : S _⦋0⦌)
    (v : pullback (q ≫ r) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ⟶ A)
    (hv : v ≫ i = pullback.fst _ _)
    {W : (B : SSet.{u}) _⦋0⦌} (a : simplicialRightCone K ⟶ strictFiber q W.val)
    (d : simplicialRightCone K ⟶ A) (hd : d ≫ i = a ≫ pullback.fst _ _)
    {φ : U ⟶ V} (α : U ⟶ simplicialUndercategory d)
    (β : V ⟶ relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) d p)
    {γ : V ⟶ pullback (q ≫ r) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)}
    (pb : IsPullback α φ (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) d p) β)
    (unary : IsPullback β γ (relativeSimplicialUndercategoryProjection (simplicialJoinInl K Δ[0]) d p) v) :
    trivialKanFibrations φ ↔
      ∀ (Z : O _⦋0⦌), r.app _ Z = t → ∀ (m : Edge W.val Z), m.edge ∈ B.obj (op ⦋1⦌) →
        ∀ (F : strictFiber q W.val ⟶ strictFiber q Z) (H : strictFiber q W.val ⊗ Δ[1] ⟶ C),
          IsEdgeTransport q m F H → IsColimitDiagram (a ≫ F) := by
  let b := a ≫ (originalFiberSquare sq W).isoPullback.inv
  have he : d = b ≫ pullback.fst p (SSet.const W) := by
    apply (cancel_mono i).1
    rw [hd, Category.assoc]
    exact (Category.assoc a _ _).trans (congrArg (a ≫ ·) (originalFiberSquare sq W).isoPullback_inv_fst)
      |>.symm
  subst d
  let sel (x : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})) := x ≫ B.ι ≫ r = SSet.const t
  have hs (Z : (B : SSet.{u}) _⦋0⦌) : sel (SSet.const Z) ↔ r.app _ Z.val = t := by
    dsimp only [sel]
    rw [SSet.const_comp]
    constructor
    · intro h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        |> fun h' ↦ by simpa using h'
    · intro h
      exact congrArg (SSet.const (X := Δ[0])) h
  refine (trivialKanFibrations_iff_selectedPushforwards (isCocartesianFibration_of_isPullback sq hq)
    b α β pb sel (unaryVertexCoverage sq.w r _ v hv _ _ unary)).trans ?_
  constructor
  · intro h Z hZ m hm
    let Z' : (B : SSet.{u}) _⦋0⦌ := ⟨Z, by
      rw [← m.tgt_eq]
      exact B.map _ hm⟩
    let m' : Edge W Z' := ⟨⟨m.edge, hm⟩, Subtype.ext m.src_eq, Subtype.ext m.tgt_eq⟩
    exact (activeTest_iff_originalPushforwards sq hq m' a).1 (h Z' m' ((hs Z').2 hZ))
  · intro h Z m hZ
    exact (activeTest_iff_originalPushforwards sq hq m a).2
      (h Z.val ((hs Z).1 hZ) (m.map B.ι) m.edge.property)

/-- An edge satisfies the active-subcomplex test precisely when its own
arity map is active. Constant reparametrizations are covered by the vertices. -/
private theorem activeEdge_mem_iff {O : SSet.{u}} (B : O.Subcomplex)
    (active : ((Δ[1] : SSet.{u}) ⟶ O) → Prop)
    (mem : ∀ (n : SimplexCategoryᵒᵖ) (s : O.obj n), s ∈ B.obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, active (SSet.yonedaEquiv.symm (O.map α.op s)))
    (vertices : ∀ x : O _⦋0⦌, x ∈ B.obj (op ⦋0⦌)) (e : O _⦋1⦌) :
    e ∈ B.obj (op ⦋1⦌) ↔ active (SSet.yonedaEquiv.symm e) := by
  rw [mem]
  constructor
  · intro h
    simpa using h (𝟙 ⦋1⦌)
  · intro h α
    rw [← SSet.yonedaEquiv_symm_naturality_left]
    rcases stdSimplex_one_edge_eq_id_or_const (stdSimplex.map α) with hid | ⟨k, hk⟩
    · rwa [hid, Category.id_comp]
    · rw [hk, SSet.const_comp]
      have hc := (mem _ _).1 (vertices ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm k)))
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at hc
      exact hc

/-- The fixed-right-object clause, with the actual existential cylinder and
the original parenthesization of the three maps in the pushed cone. -/
private theorem concatenatedCone_iff_induced
    {A C O S K U V : SSet.{u}} [O.Quasicategory] {B : O.Subcomplex}
    [(B : SSet.{u}).Quasicategory] {i : A ⟶ C} [Mono i]
    {p : A ⟶ (B : SSet.{u})} {q : C ⟶ O}
    (sq : IsPullback i p q B.ι) (hq : IsCocartesianFibration q)
    (r : O ⟶ S) (t : S _⦋0⦌)
    (v : pullback (q ≫ r) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ⟶ A)
    (hv : v ≫ i = pullback.fst _ _)
    (active : ((Δ[1] : SSet.{u}) ⟶ O) → Prop)
    (mem : ∀ (n : SimplexCategoryᵒᵖ) (s : O.obj n), s ∈ B.obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, active (SSet.yonedaEquiv.symm (O.map α.op s)))
    (vertices : ∀ x : O _⦋0⦌, x ∈ B.obj (op ⦋0⦌))
    {X : O _⦋0⦌} (W : (B : SSet.{u}) _⦋0⦌) (pbar : simplicialRightCone K ⟶ strictFiber q X)
    (fiberToAct : strictFiber q X ⟶ A) (addY : A ⟶ A)
    (oplusY : strictFiber q X ⟶ strictFiber q W.val)
    (hadd : oplusY ≫ pullback.fst _ _ = fiberToAct ≫ addY ≫ i)
    {φ : U ⟶ V}
    (α : U ⟶ simplicialUndercategory ((pbar ≫ fiberToAct) ≫ addY))
    (β : V ⟶ relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) ((pbar ≫ fiberToAct) ≫ addY) p)
    {γ : V ⟶ pullback (q ≫ r) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)}
    (pb : IsPullback α φ (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0])
      ((pbar ≫ fiberToAct) ≫ addY) p) β)
    (unary : IsPullback β γ (relativeSimplicialUndercategoryProjection (simplicialJoinInl K Δ[0])
      ((pbar ≫ fiberToAct) ≫ addY) p) v) :
    trivialKanFibrations φ ↔
      ∀ (Z : O _⦋0⦌), r.app _ Z = t → ∀ (m : Edge W.val Z), active (SSet.yonedaEquiv.symm m.edge) →
        ∀ (mBang : strictFiber q W.val ⟶ strictFiber q Z),
          (∃ H : strictFiber q W.val ⊗ Δ[1] ⟶ C,
            ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = mBang ≫ pullback.fst _ _ ∧
            H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm m.edge ∧
            ∀ c : (strictFiber q W.val) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)) →
          IsColimitDiagram (pbar ≫ oplusY ≫ mBang) := by
  have hd : ((pbar ≫ fiberToAct) ≫ addY) ≫ i = (pbar ≫ oplusY) ≫ pullback.fst _ _ := by
    simp only [Category.assoc, hadd]
  refine (unaryComparison_iff_originalPushforwards sq hq r t v hv (W := W)
    (pbar ≫ oplusY) _ hd α β pb unary).trans ?_
  constructor
  · rintro h Z hZ m hm F ⟨H, h₀, h₁, hqH, hco⟩
    exact (congrArg IsColimitDiagram (Category.assoc pbar oplusY F)).mp
      (h Z hZ m ((activeEdge_mem_iff B active mem vertices _).2 hm) F H ⟨h₀, h₁, hqH, hco⟩)
  · intro h Z hZ m hm F H ht
    exact (congrArg IsColimitDiagram (Category.assoc pbar oplusY F)).mpr
      (h Z hZ m ((activeEdge_mem_iff B active mem vertices _).1 hm) F
        ⟨H, ht.ι₀_comp, ht.ι₁_comp, ht.comp_eq, ht.isCocartesianEdge⟩)

section

open HigherAlgebra Operad StrictConcatenation ConcatenationUniqueness
open scoped CategoryTheory.Prod

variable {D E X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {J : Type}
  {W : E ⟶ X} {b : E ⟶ FinitePointed.nerve.{u}}
  {a : J → (E ⟶ (actSub p : SSet.{u}))} {β : J → (E ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}

private theorem precompProjectionData (g : D ⟶ E) (h : HasProjectionData p W b a β) :
    HasProjectionData p (g ≫ W) (g ≫ b) (fun i ↦ g ≫ a i)
      (fun i ↦ (g ▷ Δ[1]) ≫ β i) := by
  refine ⟨by rw [Category.assoc, h.1], ?_, fun i ↦ ?_⟩
  · intro d
    obtain ⟨M, N, f, hM, hf, hlegs⟩ := h.2.1 (g.app _ d)
    refine ⟨M, N, f, hM, hf, fun i ↦ ?_⟩
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hlegs i
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := h.2.2 i
    refine ⟨(g ▷ Δ[1]) ≫ H, ?_, ?_, by rw [Category.assoc, hp], fun d ↦ ?_⟩
    · rw [← Category.assoc, ι₀_comp, Category.assoc, h₀]
    · rw [← Category.assoc, ι₁_comp, Category.assoc, h₁, Category.assoc]
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hco _

private theorem concatProjectionData {n : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) :
    let c := Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p)
    HasProjectionData p (F ≫ (actSub p).ι) (c ≫ finConcatNerve n) (fun i : Fin n ↦ Pi.π _ i)
      (fun i ↦ (c ▷ Δ[1]) ≫ finProjNerve n i) := by
  intro c
  refine ⟨by rw [Category.assoc]; exact hF.1, ?_, hF.2⟩
  intro d
  let M (i : Fin n) := ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app _ (c.app _ d)).obj 0
  refine ⟨finConcatObj M, M, orderedBlockProjection M, finConcatNerve_vertex _, orderedBlockDecomposition M,
    fun i ↦ ?_⟩
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  exact finProjNerve_slice _ i

private theorem liftCoherentEndpoint {q : X ⟶ Y} (hq : categoricalFibrations q)
    (v : coherentIso.{u} _⦋0⦌) (f : D ⟶ X) (k : D ⊗ coherentIso.{u} ⟶ Y)
    (h : f ≫ q = lift (𝟙 D) (SSet.const v) ≫ k) :
    ∃ K : D ⊗ coherentIso.{u} ⟶ X, lift (𝟙 D) (SSet.const v) ≫ K = f ∧ K ≫ q = k := by
  let j : D ⟶ D ⊗ coherentIso.{u} := lift (𝟙 D) (SSet.const v)
  have hj : j ≫ fst D coherentIso.{u} = 𝟙 D := CartesianMonoidalCategory.lift_fst _ _
  let : Mono j := mono_of_mono_fac hj
  have : HasLiftingProperty j q := hq _ ⟨‹Mono j›, coherentIso.categoricalEquivalence_cylinder_endpoint D v⟩
  let sq : CommSq f j q k := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

set_option maxHeartbeats 1200000 in
/-- Lift the vertical comparison of the two ordered concatenations to get
an exact lift of the chosen base concatenation. -/
private theorem exists_compatibleConcat {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad (q ≫ r)) (hq : IsCocartesianFibration q)
    (qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}))
    (hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    (G : (∏ᶜ fun _ : Fin 2 ↦ (actSub r : SSet.{u})) ⟶ (actSub r : SSet.{u}))
    (hG : IsConcat 2 r G) :
    ∃ F, IsConcat 2 (q ≫ r) F ∧ F ≫ qAct = Limits.Pi.map (fun _ : Fin 2 ↦ qAct) ≫ G := by
  let A := (actSub (q ≫ r) : SSet.{u})
  let D := ∏ᶜ fun _ : Fin 2 ↦ A
  let t : D ⟶ ∏ᶜ fun _ : Fin 2 ↦ (actSub r : SSet.{u}) := Limits.Pi.map (fun _ ↦ qAct)
  let c : D ⟶ ∏ᶜ fun _ : Fin 2 ↦ FinitePointed.nerve.{u} :=
    Limits.Pi.map (fun _ ↦ (actSub (q ≫ r)).ι ≫ (q ≫ r))
  let b := c ≫ finConcatNerve 2
  let β (i : Fin 2) := (c ▷ Δ[1]) ≫ finProjNerve 2 i
  let a (i : Fin 2) := Pi.π (fun _ : Fin 2 ↦ A) i ≫ qAct
  obtain ⟨F₀, hF₀⟩ := exists_isConcat hp 2
  have hC : HasProjectionData (q ≫ r) (F₀ ≫ (actSub (q ≫ r)).ι) b (fun i ↦ Pi.π _ i) β :=
    concatProjectionData hF₀
  have ht : t ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (actSub r).ι ≫ r) = c := by
    apply Pi.hom_ext
    intro i
    simp only [t, c, Pi.map_π_assoc, Pi.map_π, Category.assoc, reassoc_of% hqAct]
  let W := t ≫ G ≫ (actSub r).ι
  have hW : HasProjectionData r W b a β := by
    have h := precompProjectionData t (concatProjectionData hG)
    simp only [← Category.assoc t, ← comp_whiskerRight_assoc, ht] at h
    simpa only [W, Category.assoc, t, Pi.map_π] using h
  let V := F₀ ≫ (actSub (q ≫ r)).ι ≫ q
  have hV : HasProjectionData r V b a β := by
    refine ⟨by simpa only [V, Category.assoc] using hC.1, hC.2.1, fun i ↦ ?_⟩
    obtain ⟨H, h₀, h₁, Hbase, Hco⟩ := hC.2.2 i
    refine ⟨H ≫ q, by rw [reassoc_of% h₀],
      by rw [reassoc_of% h₁]; simp only [a, Category.assoc, hqAct]; rfl, Hbase, fun d ↦ ?_⟩
    obtain ⟨M, N, f, _, hf, hs⟩ := hC.2.1 d
    have hi : IsInertEdge (q ≫ r) (lift (SSet.const d) (𝟙 Δ[1]) ≫ H) :=
      ⟨⟨M, N i, f i, by rw [Category.assoc, Hbase, hs], hf.1 ⟨i⟩⟩, Hco d⟩
    rw [← Category.assoc]
    exact ((hr.1.isInertEdge_comp_iff hq).1 hi).1.2
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_verticalEquivalence hr hW hV
  obtain ⟨K, hK₁, hKq⟩ := liftCoherentEndpoint hq.categoricalFibrations coherentIso.x₁
    (F₀ ≫ (actSub (q ≫ r)).ι) k hk₁.symm
  let Fraw := lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K
  have hFq : Fraw ≫ q = W := by dsimp only [Fraw]; rw [Category.assoc, hKq, hk₀]
  have hKbase : K ≫ (q ≫ r) = fst D coherentIso.{u} ≫ b := by
    rw [← Category.assoc, hKq, hk]
  have hFbase : Fraw ≫ (q ≫ r) = b := by
    simp only [Fraw, Category.assoc, hKbase, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let B (i : Fin 2) := (D ◁ stdSimplex.σ (0 : Fin 2)) ≫ β i
  have hface₀ (i : Fin 2) : (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ B i = β i := by
    dsimp only [B]
    rw [← whiskerLeft_comp_assoc]
    have hδ := stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)) (n := 1)
    change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = _ at hδ
    rw [hδ, whiskerLeft_id, Category.id_comp]
  have hface₁ (i : Fin 2) : (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B i = β i := by
    dsimp only [B]
    rw [← whiskerLeft_comp_assoc]
    have hδ := stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)) (n := 1)
    change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = _ at hδ
    rw [hδ, whiskerLeft_id, Category.id_comp]
  have hface₂ (i : Fin 2) : (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ B i = fst D Δ[1] ≫ b := by
    dsimp only [B]
    rw [← whiskerLeft_comp_assoc]
    have hz := stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) at hz
    rw [hz, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hh : (D ◁ (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0))) =
        fst D Δ[1] ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    obtain ⟨H, h₀, _, hH, _⟩ := hC.2.2 i
    rw [hh, Category.assoc, ← hH, reassoc_of% h₀]
    simpa only [Category.assoc] using congrArg (fst D Δ[1] ≫ ·) hC.1
  have hFdata := hC.transport hp hFbase (k := K) rfl hK₁ B
    (fun i ↦ by rw [hKbase, hface₂, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (fun i ↦ (hface₀ i).symm)
  have hFdata' : HasProjectionData (q ≫ r) Fraw b (fun i ↦ Pi.π _ i) β := by
    rw [show (fun i ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B i) = β from funext hface₁] at hFdata
    exact hFdata
  have hFactor : Subcomplex.range Fraw ≤ actSub (q ≫ r) := by
    intro n _ hs
    obtain ⟨d, rfl⟩ := hs
    intro α
    let e : Δ[1] ⟶ D := SSet.yonedaEquiv.symm (D.map α.op d)
    have h₀ := ((F₀.app n d).2 α)
    change ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (C.map α.op (Fraw.app n d)) ≫ (q ≫ r) =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
    rw [← NatTrans.naturality_apply Fraw, SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hFbase]
    change ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ b = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
    change ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (C.map α.op ((F₀ ≫ (actSub (q ≫ r)).ι).app n d)) ≫ (q ≫ r) =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none} at h₀
    rw [← NatTrans.naturality_apply (F₀ ≫ (actSub (q ≫ r)).ι),
      SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc (SSet.yonedaEquiv.symm _), hC.1] at h₀
    exact h₀
  let F := Subcomplex.lift Fraw hFactor
  have hFi : F ≫ (actSub (q ≫ r)).ι = Fraw := Subcomplex.lift_ι _ _
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, hFi]
    exact hFbase
  · rw [hFi]
    exact hFdata'.2.2
  · apply (cancel_mono (actSub r).ι).1
    rw [Category.assoc, hqAct, ← Category.assoc F, hFi, hFq, Category.assoc]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The operadic colimit criterion in the fiber over an object of the base operad. -/
public theorem operadicColimitFiberCriterion : HASpec.operadicColimitFiberCriterion.{u} := by
  unfold HASpec.operadicColimitFiberCriterion
  intro inert active ρ isInfinityOperad activeEdge isOperadCocartesianFibration actSub vertexInAct
    fiberOne fiberOneToAct underOneAct binConcatObj binConcatMap binProj1 binProj2 binConcatHomotopy
    binProjNerve binConcatNerve IsBinConcat O C hO hC r q hop hq qAct IsWeakOperadicColimit
    IsOperadicColimit fiber fiberToAct induced
  have hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q := Subcomplex.lift_ι _ _
  refine ⟨?_, ?_⟩
  · have hr : Operad.IsInfinityOperad r := hop
    have hp : Operad.IsInfinityOperad (q ≫ r) := hq.2
    obtain ⟨G, hG⟩ := StrictConcatenation.exists_isConcat hr 2
    obtain ⟨F, hF, h⟩ := exists_compatibleConcat hr hp hq.1 qAct hqAct G hG
    let g := OrderedBinary.pairToFinTwo (actSub r : SSet.{u}) ≫ G
    let f := OrderedBinary.pairToFinTwo (actSub (q ≫ r) : SSet.{u}) ≫ F
    have hbin : ∀ (i : Fin 2), binProjNerve i = OrderedBinary.binProjNerve i :=
      HABook.OrderedComparison.orderedBaseLiteral.2
    have hbase : binConcatNerve = OrderedBinary.binConcatNerve :=
      HABook.OrderedComparison.orderedBaseLiteral.1
    have makeOrdered {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
        {W : (∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
        (hW : StrictConcatenation.IsConcat 2 p W) :
        IsBinConcat p (OrderedBinary.pairToFinTwo _ ≫ W) := by
      obtain ⟨hb, hleg⟩ := OrderedBinary.strictlyOrdered p W hW
      refine ⟨?_, ?_, ?_⟩
      · rw [hbase]
        exact hb
      · change ∃ H, ι₀ ≫ H = _ ∧ ι₁ ≫ H = _ ∧
            H ≫ p = _ ≫ binProjNerve 0 ∧ ∀ _, IsCocartesianEdge p _
        rw [hbin 0]
        exact hleg 0
      · change ∃ H, ι₀ ≫ H = _ ∧ ι₁ ≫ H = _ ∧
            H ≫ p = _ ≫ binProjNerve 1 ∧ ∀ _, IsCocartesianEdge p _
        rw [hbin 1]
        exact hleg 1
    refine ⟨g, f, makeOrdered hG, makeOrdered hF, ?_⟩
    change (OrderedBinary.pairToFinTwo _ ≫ F) ≫ qAct = (qAct ⊗ₘ qAct) ≫ OrderedBinary.pairToFinTwo _ ≫ G
    rw [Category.assoc, h, ← Category.assoc, OrderedBinary.pairToFinTwo_naturality, Category.assoc]
  · intro G F hG hF hFG X K pbar
    have sq : IsPullback (actSub (q ≫ r)).ι qAct q (actSub r).ι :=
      ActiveFiberComparison.isPullback_activeSub r q qAct hqAct
    have : InnerFibration (actSub r).ι :=
      ActiveFiberComparison.innerFibration_activeSub r
    have : (actSub r : SSet.{u}).Quasicategory :=
      SSet.quasicategory_of_innerFibration (actSub r).ι
    have bridge : (∀ {J : SSet.{u}} (d : simplicialRightCone J ⟶ (actSub (q ≫ r) : SSet.{u})),
        let k := simplicialJoinInl J (Δ[0] : SSet.{u})
        ∃ (U V : SSet.{u}) (φ : U ⟶ V) (α : U ⟶ simplicialUndercategory d)
          (β : V ⟶ relativeSimplicialUndercategory k d qAct) (γ : V ⟶ fiberOne (q ≫ r)),
          IsPullback α φ (simplicialUndercategoryRelativeComparison k d qAct) β ∧
          IsPullback β γ (relativeSimplicialUndercategoryProjection k d qAct) (fiberOneToAct (q ≫ r)) ∧
          (IsWeakOperadicColimit d ↔ trivialKanFibrations φ)) := by
      intro J d k
      let v := fiberOneToAct (q ≫ r)
      let w := fiberOneToAct r
      let m : fiberOne (q ≫ r) ⟶ fiberOne r :=
        pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      have hm : m ≫ w = v ≫ qAct := by
        apply (cancel_mono (actSub r).ι).1
        rw [Category.assoc, Category.assoc, hqAct, ← Category.assoc v]
        change m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
        exact pullback.lift_fst _ _ _
      refine ⟨_, _, ActiveFiberComparison.restrictedComparison k d qAct v, _, _, _,
        ActiveFiberComparison.isPullback_overPullbackMap _
          (HigherToposTheory.simplicialUndercategoryRelativeComparison_projection k d qAct) v,
        IsPullback.of_hasPullback _ _, ?_⟩
      exact ActiveFiberComparison.trivialKanFibrations_targets_iff m hm k d
    have hr : HigherAlgebra.Operad.HasInertLifts r := hop.1
    have hf := hr.isOperadFibration_of_isCocartesianFibration hq.1
    have hc := (HABook.operadicColimitDiagram.2 O C r q hop hq.2 hf K (pbar ≫ fiberToAct X)).1
    have fixed : IsOperadicColimit (pbar ≫ fiberToAct X) ↔
        ∀ y : C _⦋0⦌, IsWeakOperadicColimit ((pbar ≫ fiberToAct X) ≫
          lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) y)) ≫ F) := by
      constructor
      · exact fun h y ↦ hc.mp h F hF (vertexInAct (q ≫ r) y)
      · exact fun h ↦ ⟨F, hF, fun c ↦ h c.val⟩
    refine fixed.trans (forall_congr' fun Ybar ↦ ?_)
    let z := vertexInAct (q ≫ r) Ybar
    let b := G.app (op ⦋0⦌) (vertexInAct r X, vertexInAct r (q.app (op ⦋0⦌) Ybar))
    obtain ⟨U,V,φ,α,β,γ,pb,unary,weak⟩ := bridge ((pbar ≫ fiberToAct X) ≫ lift (𝟙 _) (SSet.const z) ≫ F)
    refine weak.trans (concatenatedCone_iff_induced sq hq.1 r
      (ComposableArrows.mk₀ (FinitePointed.obj 1)) (fiberOneToAct (q ≫ r))
      (Subcomplex.lift_ι _ _) (activeEdge r)
      (fun _ s ↦ ActiveFiberComparison.mem_activeSub_iff r s)
      (fun x ↦ (vertexInAct r x).property) b pbar (fiberToAct X) (lift (𝟙 _) (SSet.const z) ≫ F)
      _ ?_ α β pb unary)
    rw [pullback.lift_fst]
    simp only [Category.assoc, z]

end

end HABook
