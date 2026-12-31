module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RelativeColimitOverCone
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter5.SiftedCocompletion
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport

/-!
# Colimits in a Cartesian and coCartesian fibration

We use HTT 5.2.3.5 to verify the transport hypothesis of HTT 4.3.1.11 for a single
diagram shape. In the proof of HA 7.3.1.12, lifting a colimit cone in the base and
comparing it with the given cone then establishes the forward implication.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet HigherToposTheory
open HigherToposTheory.RelativeColimitEdgeTransport
open CartesianMonoidalCategory (lift fst snd lift_braiding_hom braiding_hom_fst)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)
open scoped Simplicial

universe v

namespace HigherAlgebra.Fibrations

/-- CoCartesian transport along an edge of a Cartesian fibration preserves colimit diagrams. -/
public theorem isColimitDiagram_transport_of_cartesian {K X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{v}) ⟶ S)
    (t : Transport p e (𝟙 (endpointFiber p e 1)))
    (c : simplicialRightCone K ⟶ endpointFiber p e 1) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ t.diagram) := by
  let A := endpointFiber p e 1
  let B := endpointFiber p e 0
  let q := pullback.snd p e
  -- The transport uses face indices. The correspondence uses vertex indices.
  let endpointIso (i j : Fin 2)
      (h : (stdSimplex.δ i : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm j)) :
      endpointFiber p e i ≅ correspondenceFiber q j :=
    (edgeEndpointFiberIso p e i).symm ≪≫
      pullback.congrHom rfl ((Category.comp_id (stdSimplex.δ i)).trans h)
  have hInclusion (i j : Fin 2) (h) :
      (endpointIso i j h).hom ≫ pullback.fst _ _ = endpointInclusion p e i := by
    simp [endpointIso, endpointInclusion, q, pullback.map]
  let α := endpointIso 1 0 stdSimplex.δ_one_eq_const
  let γ := endpointIso 0 1 stdSimplex.δ_zero_eq_const
  let M : IntervalCorrespondence A B :=
    { total := pullback p e
      projection := q
      source := α.hom
      target := γ.hom
      sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
      targetEquivalence := SSet.categoricalEquivalences.of_isIso _ }
  have hSource : M.sourceInclusion = endpointInclusion p e 1 :=
    hInclusion 1 0 stdSimplex.δ_one_eq_const
  have hTarget : M.targetInclusion = endpointInclusion p e 0 :=
    hInclusion 0 1 stdSimplex.δ_zero_eq_const
  -- The coCartesian family has the interval as its first factor.
  have hFace (i j : Fin 2)
      (h : (stdSimplex.δ i : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm j)) :
      IntervalCorrespondence.intervalFace A j ≫ (β_ A (Δ[1] : SSet.{v})).hom =
        parameterEndpoint A i := by
    rw [IntervalCorrespondence.intervalFace, lift_braiding_hom, parameterEndpoint, h,
      SSet.comp_const]
  have hOver : t.family ≫ q = fst (Δ[1] : SSet.{v}) A := by
    have h := (sectionSpaceHomEquiv q (𝟙 _) A (t.val ≫ (edgeSections p e).ι)).property
    simpa only [Transport.family, Category.comp_id] using h
  have hAssoc : M.IsAssociatedLeft t.diagram := by
    refine ⟨⟨(β_ A (Δ[1] : SSet.{v})).hom ≫ t.family, ?_, ?_, ?_⟩, ?_⟩
    · change ((β_ A (Δ[1] : SSet.{v})).hom ≫ t.family) ≫ q = snd A Δ[1]
      rw [Category.assoc, hOver]
      exact braiding_hom_fst _ _
    · change IntervalCorrespondence.intervalFace A 0 ≫
        ((β_ A (Δ[1] : SSet.{v})).hom ≫ t.family) = M.sourceInclusion
      rw [← Category.assoc, hFace 1 0 stdSimplex.δ_one_eq_const, t.family_source,
        Category.id_comp, hSource]
    · change IntervalCorrespondence.intervalFace A 1 ≫
        ((β_ A (Δ[1] : SSet.{v})).hom ≫ t.family) = t.diagram ≫ M.targetInclusion
      rw [← Category.assoc, hFace 0 1 stdSimplex.δ_zero_eq_const, t.family_target, hTarget]
    · intro x
      change IsCocartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫
        (β_ A (Δ[1] : SSet.{v})).hom ≫ t.family)
      rw [← Category.assoc, lift_braiding_hom]
      exact t.isCocartesianEdge_family x
  have hFiber (i : Fin 2) : (endpointFiber p e i).Quasicategory := by
    let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd p (stdSimplex.δ i ≫ e)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hp).innerFibration
    exact quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ i ≫ e))
  let : A.Quasicategory := hFiber 1
  let : B.Quasicategory := hFiber 0
  exact hAssoc.isColimitDiagram_comp (isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p e) hp) c hc

/-- If the fibers have colimits of shape `K`, every specified base cone admits a relatively
colimiting lift extending the given diagram. -/
public theorem exists_relativeColimitDiagram_of_bicartesian {K X S : SSet.{v}} [S.Quasicategory]
    {p : X ⟶ S} (hcart : IsCartesianFibration p) (hcoc : IsCocartesianFibration p)
    (hfib : ∀ s : (Δ[0] : SSet.{v}) ⟶ S,
      HigherAlgebra.Limits.HasColimitsOfShape K (pullback p s))
    (a : K ⟶ X) (f : simplicialRightCone K ⟶ S)
    (w : a ≫ p = simplicialRightConeDiagram.app K ≫ f) :
    ∃ c : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ c = a ∧
      c ≫ p = f ∧ IsRelativeColimitDiagram p c := by
  refine exists_relativeColimitDiagram_over_cone hcoc (fun s d ↦ hfib s d) ?_ a f w
  intro e
  have hloc : IsLocallyCocartesianFibration p :=
    ⟨hcart.innerFibration, fun g ↦
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hcoc⟩
  obtain ⟨t⟩ := nonempty_transport hloc e (𝟙 (endpointFiber p e 1))
  exact ⟨t, fun c hc ↦ isColimitDiagram_transport_of_cartesian hcart e t c hc⟩

/-- A cone in the total space is colimiting exactly when it is relatively colimiting and its
image in the base is colimiting. -/
public theorem isColimitDiagram_iff_of_bicartesian {K X S : SSet.{v}} [S.Quasicategory]
    {p : X ⟶ S} (hcart : IsCartesianFibration p) (hcoc : IsCocartesianFibration p)
    (hbase : HigherAlgebra.Limits.HasColimitsOfShape K S)
    (hfib : ∀ s : (Δ[0] : SSet.{v}) ⟶ S,
      HigherAlgebra.Limits.HasColimitsOfShape K (pullback p s))
    (c : simplicialRightCone K ⟶ X) :
    IsColimitDiagram c ↔ IsRelativeColimitDiagram p c ∧ IsColimitDiagram (c ≫ p) := by
  let : InnerFibration p := hcart.innerFibration
  let : X.Quasicategory := quasicategory_of_innerFibration p
  constructor
  · intro hc
    obtain ⟨f, hf, hfcol⟩ := hbase ((simplicialRightConeDiagram.app K ≫ c) ≫ p)
    obtain ⟨d, hd, hdp, hdrel⟩ :=
      exists_relativeColimitDiagram_of_bicartesian hcart hcoc hfib
        (simplicialRightConeDiagram.app K ≫ c) f hf.symm
    have hdimage : IsColimitDiagram (d ≫ p) := hdp.symm ▸ hfcol
    have hdcol : IsColimitDiagram d :=
      (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp hdimage).1 hdrel
    have h : AreHomotopic (simplicialRightConeDiagram.app K ≫ c)
        (simplicialRightConeDiagram.app K ≫ d) := by
      rw [hd]
      apply AreHomotopic.refl
    have hcimage := (hc.comp_iff_of_areHomotopic_base hdcol h p).2 hdimage
    exact ⟨(isRelativeColimitDiagram_iff_of_isColimitDiagram_comp hcimage).2 hc, hcimage⟩
  · rintro ⟨hrel, himage⟩
    exact (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp himage).1 hrel

end HigherAlgebra.Fibrations
