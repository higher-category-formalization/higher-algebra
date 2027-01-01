module

public import HASpec.Ch03.S02.S03.I001
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import all HABook.Ch03.S02.S03.I007
import all HigherAlgebra.Fibrations.SectionColimits
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Quasicategory.RelativeColimitFamilies
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Quasicategory.EdgeEndpoints
import HigherAlgebra.Limits.ColimitPreservation
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.CompatibleLocalization
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

open CategoryTheory Opposite SSet
open HigherToposTheory (IsColimitDiagram StableUnderColimitsOfShape fullSubcategory
  mem_fullSubcategory_obj_zero simplicialRightCone simplicialRightConeDiagram
  stableUnderColimitsOfShape_iff)
open scoped Simplicial

universe u

namespace HABook

variable {K X : SSet.{u}} {P : ObjectProperty X.HomotopyCategory}

/-- For both subcategories in (3), stability of the apex lifts the supplied cone
and recovers the prescribed diagram by cancellation of the inclusion. -/
private theorem liftSectionCone (hP : StableUnderColimitsOfShape P K)
    (d : K ⟶ (fullSubcategory X P : SSet.{u})) (c : simplicialRightCone K ⟶ X)
    (h : simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory X P).ι)
    (hc : IsColimitDiagram c) :
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c' = d ∧ c' ≫ (fullSubcategory X P).ι = c := by
  have hb (k) : P (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [h]
    exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) k).property
  obtain ⟨c', he, _⟩ := hc.exists_lift_fullSubcategory hb
    (stableUnderColimitsOfShape_iff.1 hP c hc hb)
  refine ⟨c', ?_, he⟩
  rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, he, h]

/-- The comparison between (2) and (4) keeps the algebra cone fixed. -/
private theorem algebraCone_iff [X.Quasicategory] (hP : StableUnderColimitsOfShape P K)
    (hX : ∀ d : K ⟶ X, ∃ t : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ t = d ∧ IsColimitDiagram t)
    (c : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{u})) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ (fullSubcategory X P).ι) := by
  refine ⟨fun hc ↦ hP.isColimitDiagram_comp_ι hX hc, fun hc ↦ ?_⟩
  have hb (k) : P (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ c ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) k)) :=
    (mem_fullSubcategory_obj_zero P _).1
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).property
  obtain ⟨c', he, hc'⟩ := hc.exists_lift_fullSubcategory hb
    (stableUnderColimitsOfShape_iff.1 hP _ hc hb)
  exact (cancel_mono (fullSubcategory X P).ι).mp he ▸ hc'

open CategoryTheory.Limits MonoidalCategory HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration
  isColimitDiagram_iff_of_areHomotopic)
open HigherToposTheory.PresentableFibrations (strictFiber)

/-- For (4), compare the restriction of the algebra family along an inert
projection with transport of its source evaluation. Both families include
the cone vertex, so the comparison applies to the whole cone. -/
private theorem colimitOfInertEvaluation {O C : SSet.{u}} [O.Quasicategory]
    {p : C ⟶ O} (hp : IsCocartesianFibration p) {x y : O _⦋0⦌} (g : Edge x y)
    {F : strictFiber p x ⟶ strictFiber p y} {H : strictFiber p x ⊗ Δ[1] ⟶ C}
    (hF : IsEdgeTransport p g F H)
    (cx : simplicialRightCone K ⟶ strictFiber p x)
    (cy : simplicialRightCone K ⟶ strictFiber p y)
    (A : simplicialRightCone K ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ A = cx ≫ pullback.fst _ _)
    (h₁ : ι₁ ≫ A = cy ≫ pullback.fst _ _)
    (ha : A ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
    (hc : ∀ k : (simplicialRightCone K) _⦋0⦌,
      IsCocartesianEdge p (lift (SSet.const k) (𝟙 _) ≫ A))
    : IsColimitDiagram cy ↔ IsColimitDiagram (cx ≫ F) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) y
  refine (isColimitDiagram_iff_of_areHomotopic
    (areHomotopic_of_isCocartesianEdge hp (H := A) (H' := cx ▷ Δ[1] ≫ H)
      ?_ h₁ ?_ ?_ hc ?_))
  · rw [h₀, ι₀_comp_assoc, hF.ι₀_comp]
  · rw [ι₁_comp_assoc, hF.ι₁_comp]
    exact (Category.assoc cx F (pullback.fst _ _)).symm
  · rw [ha, Category.assoc, hF.comp_eq, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · intro k
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hF.isCocartesianEdge _

open HigherAlgebra HigherAlgebra.Fibrations HigherAlgebra.Operad HigherToposTheory
open HigherAlgebra.Limits (HasColimitsOfShape)
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open LeanFormalizations.Quasicategories (sectionSpace)

variable {O C : SSet.{u}} [O.Quasicategory] {p : C ⟶ O}

private def transportPreserves (K : SSet.{u}) (p : C ⟶ O) : Prop :=
  ∀ {x y : O _⦋0⦌} (g : Edge x y) {F H}, IsEdgeTransport p g F H →
    ∀ c : simplicialRightCone K ⟶ strictFiber p x,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F)

private theorem transportedColimit (hp : IsCocartesianFibration p) (ht : transportPreserves K p)
    {x y : O _⦋0⦌} (g : Edge x y) {a : simplicialRightCone K ⟶ strictFiber p x}
    (ha : IsColimitDiagram a) {b H} (h : IsLocallyCocartesianTransport g a b H) :
    IsColimitDiagram b := by
  obtain ⟨F, A, hF⟩ := exists_isEdgeTransport hp g
  exact (colimitOfInertEvaluation hp g hF a b H h.ι₀_comp h.ι₁_comp h.comp_eq
    fun k ↦ isCocartesianEdge_of_isLocallyCocartesianEdge hp (h.isLocallyCocartesianEdge k)).mpr
      (ht g hF a ha)

private theorem relativeFiberCone (hp : IsCocartesianFibration p) (ht : transportPreserves K p)
    {x : O _⦋0⦌} (a : simplicialRightCone K ⟶ strictFiber p x) :
    IsRelativeColimitDiagram p (a ≫ pullback.fst _ _) ↔ IsColimitDiagram a := by
  have hl := isLocallyCocartesianFibration_of_isCocartesianFibration hp
  have : InnerFibration p := hl.1
  exact ⟨fun h ↦ (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
    stdSimplex.isTerminalObj₀ _ a).mp
      (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p _) a h),
    fun h ↦ isRelativeColimitDiagram_of_isLocallyCocartesianTransport hl a
      fun {_} g {_ _} h' ↦ transportedColimit hp ht g h h'⟩

private theorem sectionCone (hp : IsCocartesianFibration p) (ht : transportPreserves K p)
    (hf : ∀ x, HasColimitsOfShape K (strictFiber p x)) :
    HasColimitsOfShape K (sectionSpace p (𝟙 O)) ∧
    ∀ c : simplicialRightCone K ⟶ sectionSpace p (𝟙 O),
      IsColimitDiagram c ↔ ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (sectionSpace p (𝟙 O)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have ex (d : K ⟶ sectionSpace p (𝟙 O)) :=
    exists_isColimitDiagram_sectionSpace p (𝟙 O) d fun x ↦ by
      obtain ⟨a, ha, h⟩ := hf x (d ≫ strictFiberSectionEvaluation p x)
      refine ⟨a ≫ pullback.fst _ _, ?_, ?_, (relativeFiberCone hp ht a).mpr h⟩
      · exact (Category.assoc (simplicialRightConeDiagram.app K) a _).symm.trans
          ((congrArg (· ≫ pullback.fst _ _) ha).trans ((Category.assoc d _ _).trans
            (congrArg (d ≫ ·) (strictFiberSectionEvaluation_fst p x))))
      · erw [Category.assoc, pullback.condition, SSet.comp_const, NatTrans.id_app]
        rfl
  refine ⟨fun d ↦ (ex d).imp fun _ h ↦ ⟨h.1, h.2.1⟩, fun c ↦ ⟨fun hc x ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨a, ha, h, h'⟩ := ex (simplicialRightConeDiagram.app K ≫ c)
    have := quasicategory_strictFiber (p := p) x
    have e := areHomotopic_of_isColimitDiagram_of_areHomotopic_base h hc
      (by rw [ha]; exact AreHomotopic.refl _)
    apply (isColimitDiagram_iff_of_areHomotopic
      (e.comp_right (strictFiberSectionEvaluation p x))).mp
    apply (relativeFiberCone hp ht _).mp
    erw [Category.assoc, strictFiberSectionEvaluation_fst]
    exact h' x
  · refine isColimitDiagram_sectionSpace_of_pointwise p (𝟙 O) c fun x ↦ ?_
    erw [← strictFiberSectionEvaluation_fst, ← Category.assoc]
    exact (relativeFiberCone hp ht _).mpr (h x)

/-- For a pointwise colimit, the edge condition on the base extends to the apex. -/
private theorem sectionApex (hp : IsCocartesianFibration p) (ht : transportPreserves K p)
    (c : simplicialRightCone K ⟶ sectionSpace p (𝟙 O))
    (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x))
    (e : (Δ[1] : SSet.{u}) ⟶ O)
    (hb : ∀ k, IsCocartesianEdge p (e ≫ sectionOfVertex p
      ((simplicialRightConeDiagram.app K ≫ c).app _ k))) :
    IsCocartesianEdge p (e ≫ sectionOfVertex p (colimitConeApex c)) := by
  obtain ⟨x, y, g, rfl⟩ : ∃ (x y : O _⦋0⦌) (g : Edge x y), SSet.yonedaEquiv.symm g.edge = e :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
  have hl := isLocallyCocartesianFibration_of_isCocartesianFibration hp
  obtain ⟨b, H, h⟩ := exists_isLocallyCocartesianTransport hl g
    (c ≫ strictFiberSectionEvaluation p x)
  refine isCocartesianEdge_of_isLocallyCocartesianEdge hp
    ((isCocartesianEdge_sectionEdge_iff p _ _).mp
      (isCocartesianEdge_of_isLocallyCocartesianTransport hl g c ?_ ?_ h
        ((relativeFiberCone hp ht b).mpr (transportedColimit hp ht g (hc x) h))
        (simplicialRightConeVertex K)))
  · intro s
    erw [← strictFiberSectionEvaluation_fst, ← Category.assoc]
    exact (relativeFiberCone hp ht _).mpr (hc s)
  · exact fun k ↦ (isCocartesianEdge_sectionEdge_iff p _ _).mpr
      (hb k).isLocallyCocartesianEdge

open CartesianMonoidalCategory (fst comp_lift lift_fst)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)

/-- Restrict the supplied family of sections along the actual projection. -/
private theorem projectionCone (hp : IsCocartesianFibration p)
    (c : simplicialRightCone K ⟶ sectionSpace p (𝟙 O)) {x y : O _⦋0⦌} (g : Edge x y)
    {F H} (hF : IsEdgeTransport p g F H)
    (h : ∀ k, IsCocartesianEdge p
      (SSet.yonedaEquiv.symm g.edge ≫ sectionOfVertex p (c.app _ k)))
    (hy : IsColimitDiagram (c ≫ strictFiberSectionEvaluation p y)) :
    IsColimitDiagram ((c ≫ strictFiberSectionEvaluation p x) ≫ F) := by
  let A := sectionSpaceHomEquiv p (𝟙 O) _ c
  let B := lift (snd (simplicialRightCone K) _ ≫ SSet.yonedaEquiv.symm g.edge) (fst _ _)
  refine (colimitOfInertEvaluation hp g hF _ _ (B ≫ A.val) ?_ ?_ ?_ ?_).mp hy
  · dsimp only [B]
    erw [← Category.assoc, comp_lift, ι₀_snd_edge, ι₀_fst, Category.assoc,
      comp_strictFiberSectionEvaluation_fst]
  · dsimp only [B]
    erw [← Category.assoc, comp_lift, ι₁_snd_edge, ι₁_fst, Category.assoc,
      comp_strictFiberSectionEvaluation_fst]
  · rw [Category.assoc, A.property, Category.comp_id, lift_fst]
  · intro k
    have hk := h k
    rw [sectionOfVertex_app, ← Category.assoc] at hk
    rw [← Category.assoc]
    exact hk

variable [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

/-- The same product comparison supplies existence and the unary test, including arity zero. -/
private theorem allFibers (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r))
    (hu : ∀ x, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      HasColimitsOfShape K (strictFiber p x)) (x : O _⦋0⦌) :
    HasColimitsOfShape K (strictFiber p x) ∧
    ∀ c : simplicialRightCone K ⟶ sectionSpace p (𝟙 O),
      (∀ k, IsOperadMap r (p ≫ r) (sectionOfVertex p (c.app _ k))) →
      (∀ y, r.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsColimitDiagram (c ≫ strictFiberSectionEvaluation p y)) →
      IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x) := by
  let N := (r.app (op ⦋0⦌) x).obj 0
  have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
  obtain ⟨Z, g, hZ, hs⟩ := hr.1.exists_isDirectSum hx
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (Z i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  have he := sum_equivalence hr hp hq hs hF
  constructor
  · apply HasColimitsOfShape.of_categoricalEquivalences he
    intro d
    obtain ⟨v, hv⟩ := exists_isInfinityColimit_pi d fun i ↦ by
      obtain ⟨a, ha, h⟩ := hu _ (hZ i) (d ≫ Pi.π _ i)
      refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨a, ha⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact ⟨_, (simplicialUndercategoryVertexEquiv d v).property,
      (isInfinityColimit_iff_isColimitDiagram d v).mp hv⟩
  · intro c hc hy
    refine (colimit_iff_projections F he _).mpr fun i ↦
      projectionCone hp c (g i) (hF i).choose_spec (fun k ↦ ?_) (hy _ (hZ i))
    exact (hr.1.isInertEdge_comp_iff hp |>.mp ((hc k).2 _
      (isInertEdge_iff.mpr ⟨_, _, _, FinitePointed.isInert_ρ N i, hs.2 i⟩))).2

/-- Higher Algebra, Proposition 3.2.3.1. -/
public theorem siftedColimitsOfAlgebras : HASpec.siftedColimitsOfAlgebras.{u} := by
  intro K O C _ _ r p hK hr hp fiber isSum multimorphism induced isTensor sliceMap compatible
    FunO secMap AlgProp MonProp AlgO MonO evalAt StableUnder h
  have hr' : IsInfinityOperad r := hr
  have hp' : IsCocartesianFibration p := hp.1
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp').1
  have : FunO.Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have ht : transportPreserves K p := by
    intro x y g F H hF
    exact siftedColimitPreservationOfOperadicTransports O C r p hr hp.1 hp.2 K hK h x y g F
      ⟨H, hF.ι₀_comp, hF.ι₁_comp, hF.comp_eq, hF.isCocartesianEdge⟩
  have fibers := allFibers (K := K) hr' hp' hp.2 h.1
  obtain ⟨ex, pointwise⟩ := sectionCone hp' ht (fun x ↦ (fibers x).1)
  have ev (x) : evalAt x = strictFiberSectionEvaluation p x := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      have e := comp_strictFiberSectionEvaluation_fst p x (𝟙 FunO)
      rw [Category.id_comp] at e
      exact e.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have sec (a : FunO _⦋0⦌) : secMap a = sectionOfVertex p a :=
    (overMappingSpaceVertexEquiv_left a).trans (Fibrations.sectionOfVertex_eq p a).symm
  have over (a : FunO _⦋0⦌) : secMap a ≫ p = 𝟙 O :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) a)
  have apex (c : simplicialRightCone K ⟶ FunO) (hc : IsColimitDiagram c)
      (e : (Δ[1] : SSet.{u}) ⟶ O)
      (hb : ∀ k, IsCocartesianEdge p (e ≫ secMap
        ((simplicialRightConeDiagram.app K ≫ c).app _ k))) :
      IsCocartesianEdge p (e ≫ secMap (colimitConeApex c)) := by
    simp only [sec] at hb ⊢
    exact sectionApex hp' ht c ((pointwise c).mp hc) e hb
  have alg : StableUnderColimitsOfShape AlgProp K := by
    refine stableUnderColimitsOfShape_iff.mpr fun c hc hb ↦ ?_
    change IsOperadMap r (p ≫ r) (secMap (colimitConeApex c))
    refine ⟨by rw [← Category.assoc, over, Category.id_comp], fun e he ↦
      (hr'.1.isInertEdge_comp_iff hp').mpr ⟨?_, apex c hc e fun k ↦ ?_⟩⟩
    · rw [Category.assoc, over, Category.comp_id]
      exact he
    · exact ((hr'.1.isInertEdge_comp_iff hp').mp ((hb k).2 e he)).2
  have mon : StableUnderColimitsOfShape MonProp K := by
    refine stableUnderColimitsOfShape_iff.mpr fun c hc hb ↦
      ⟨stableUnderColimitsOfShape_iff.mp alg c hc (fun k ↦ (hb k).1),
        fun e he ↦ apex c hc e fun k ↦ (hb k).2 e he⟩
  refine ⟨ex, fun c ↦ ?_, ⟨?_, liftSectionCone mon, liftSectionCone alg⟩, fun c ↦ ?_⟩
  · simp only [ev]
    exact pointwise c
  · intro n a ha
    exact fun i ↦ (ha i).1
  · refine (algebraCone_iff alg ex c).trans ((pointwise (c ≫ AlgO.ι)).trans ?_)
    have eq (x) : c ≫ AlgO.ι ≫ evalAt x =
        (c ≫ AlgO.ι) ≫ strictFiberSectionEvaluation p x := by
      rw [ev, Category.assoc]
    have test (x) := congrArg (fun d : simplicialRightCone K ⟶ strictFiber p x ↦
      IsColimitDiagram d) (eq x)
    refine ⟨fun hc x _ ↦ (test x).mpr (hc x), fun hc x ↦
      (fibers x).2 (c ≫ AlgO.ι) (fun k ↦ ?_) (fun y hy ↦ (test y).mp (hc y hy))⟩
    rw [← sec]
    exact (mem_fullSubcategory_obj_zero AlgProp _).mp (c.app _ k).property

end HABook
