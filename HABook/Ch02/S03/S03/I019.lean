module

public import HASpec.Ch02.S03.S03.I019
import HABook.Ch02.S03.S03.I007
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherAlgebra.Operad.Generalized.Overcategories
import HigherAlgebra.Operad.TupleReplacement
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.RightConeAnodyne

open CategoryTheory Opposite SSet HigherAlgebra HigherToposTheory HomotopicalAlgebra
open HigherAlgebra.Operad HASpec.Ch02S03S03
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

variable {C D E O : SSet.{u}}

open LeanFormalizations.Quasicategories (lastOuterHornFinalEdge
  lastOuterHornFinalEdge_comp_inclusion suffixPointJoinBoundaryIso
  suffixPointJoinBoundaryIso_hom_ι boundaryLastVertex
  rightAnodyneExtensions_simplicialJoin_map_point)

/-- The final edge of the last horn is the inclusion of a subcone on a vertex.
Use the join coordinates of Shared's point-overcategory finality argument. -/
private theorem liftFinalEdge {r : E ⟶ D} (hr : IsRightFibration r) (n : ℕ) :
    HasLiftingProperty (lastOuterHornFinalEdge n) r := by
  let v :
    (Δ[0] : SSet.{u}) ⟶ (∂Δ[0 + n + 1] : SSet.{u}) := SSet.const (boundaryLastVertex (0 + n))
  have hv : v ≫ (SSet.boundary (0 + n + 1)).ι =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (Fin.last (0 + n + 1))) := by
    apply SSet.yonedaEquiv.injective
    unfold v
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  have h : lastOuterHornFinalEdge.{u} n =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫
        (suffixPointJoinBoundaryIso (0 + n)).hom := by
    apply (cancel_mono (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
    simp only [Category.assoc, suffixPointJoinBoundaryIso_hom_ι,
      lastOuterHornFinalEdge_comp_inclusion]
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _), ← Functor.map_comp,
      prod_comp, hv, Category.id_comp, ← stdSimplex.map_id]
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [h]
  have : Mono v := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := rightAnodyneExtensions_simplicialJoin_map_point v r
    ((isRightFibration_iff_rightFibrations _).1 hr)
  infer_instance

private theorem projectCartesian {r : E ⟶ D} (hr : IsRightFibration r) {g : D ⟶ O}
    {e : (Δ[1] : SSet.{u}) ⟶ E} (he : IsCartesianEdge (r ≫ g) e) :
    IsCartesianEdge g (e ≫ r) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hw
  have := liftFinalEdge hr n
  have s : CommSq e (lastOuterHornFinalEdge n) r d := ⟨hw.symm⟩
  have t : CommSq s.lift (horn _ (Fin.last (0 + n + 2))).ι (r ≫ g) c :=
    ⟨by rw [← Category.assoc, s.fac_right, sq.w]⟩
  have := (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 he n t s.fac_left
  exact ⟨⟨t.lift ≫ r, by rw [← Category.assoc, t.fac_left, s.fac_right],
    by rw [Category.assoc, t.fac_right]⟩⟩

/-- Compatible inert lifts survive replacement, so only the active lifts need testing. -/
private theorem replacementTest [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {q : C ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q)
    {f : C ⟶ O} (hf : IsOperadMap q p f)
    {i : C ⟶ D} {g : D ⟶ O} (w : i ≫ g = f)
    (hi : categoricalEquivalences i) (hg : categoricalFibrations g) :
    isApproximation p f ↔ HasActiveCartesianLifts p g := by
  subst f
  obtain ⟨rfl, hmap⟩ := hf
  have hl : HasCompatibleInertLifts p (i ≫ g) := by
    intro c M N β hc hβ
    obtain ⟨y, e, he, hco⟩ := hq M N β hβ c hc
    have hover := (symm_edge_comp_eq_nerveEdge_iff _ _).2 he
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, hover, hco, hmap _ ⟨⟨M, N, β, hover, hβ⟩, hco⟩⟩
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hd := (Tuples.iff_of_equivalence p i g hp.categoricalFibrations hi
    hq.categoricalFibrations (categoricalFibrations.comp_mem _ _ hg hp.categoricalFibrations)).1.mp hl
  refine (approximationFactorizationIndependence O p hp C _ D i g rfl
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hi)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hg)).1.trans ?_
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro d M hm j
  obtain ⟨e, he, he', hco, hin⟩ := hd d _ _ _ hm (FinitePointed.isInert_ρ M j)
  exact ⟨e, he, he', hco.isLocallyCocartesianEdge, hin⟩

/-- Reach the image of a zero vertex by essential surjectivity followed by an inert lift. -/
private theorem coverBySlices [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q)
    {i : C ⟶ D} (hi : categoricalEquivalences i) (d : D _⦋0⦌) :
    ∃ c : C _⦋0⦌, q.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj 0) ∧
      ∃ z : (sliceAt (i.app (op ⦋0⦌) c)) _⦋0⦌,
        (simplicialOvercategoryProjection
          (SSet.const (i.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) z = d := by
  have := ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    hi).isEquivalence_mapHomotopyCategory
  let F := SSet.mapHomotopyCategory i
  let x := HomotopyCategory.objEquiv (F.objPreimage (HomotopyCategory.mk d))
  obtain ⟨c, e, he⟩ := hq _ _ _ (FinitePointed.isInert_toZero (nerveEquiv (q.app _ x))) x
    (ComposableArrows.ext₀ rfl)
  have a : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (i.app (op ⦋0⦌) c) :=
    (F.objObjPreimageIso (HomotopyCategory.mk d)).inv ≫ HomotopyCategory.homMk (e.map i)
  obtain ⟨b, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom a
  exact ⟨c, he.1.target, overcategoryVertex b, simplicialOvercategoryProjection_overcategoryVertex b⟩

/-- Postcomposition with the source equivalence gives a replacement on each slice. -/
private theorem sliceTest [C.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {q : C ⟶ FinitePointed.nerve.{u}} (hq : IsGeneralizedOperad q)
    {i : C ⟶ D} {g : D ⟶ O} (hf : IsOperadMap q p (i ≫ g))
    (hi : categoricalEquivalences i) (hg : categoricalFibrations g)
    {c : C _⦋0⦌} (hc : q.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    isApproximation p (simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ i ≫ g) ↔
    HasActiveCartesianLifts p (simplicialOvercategoryProjection
      (SSet.const (i.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D) ≫ g) := by
  rw [← SSet.const_comp]
  let a := (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  have := quasicategory_simplicialOvercategory a
  have := quasicategory_simplicialOvercategory (a ≫ i)
  have hr := (isRightFibration_simplicialOvercategoryProjection (a ≫ i)).isCartesianFibration
  have hπ := (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    hr.isCategoricalFibration
  obtain ⟨hs, hm⟩ := hq.overcategory hc
  exact replacementTest hp hs.1 (hm.comp hf)
    (by rw [← Category.assoc, simplicialOvercategoryPostcomp_projection, Category.assoc])
    (categoricalEquivalences_simplicialOvercategoryPostcomp a i hi)
    (categoricalFibrations.comp_mem _ _ hπ hg)

attribute [local instance] joyalModelCategory

/-- Higher Algebra, Remark 2.3.3.19 (September 2017, p. 265).
Use one categorical-fibration replacement and its slices. Right fibrations
lift incoming arrows and detect Cartesian lifts over the target. -/
public theorem approximationIffZeroSlices : HASpec.approximationIffZeroSlices.{u} := by
  intro C O hC hO q p hq hp hk f hf
  have hq' : IsGeneralizedOperad q := hq
  have hp' : IsInfinityOperad p := hp
  have hf' : IsOperadMap q p f := hf
  constructor
  · intro c hc
    -- The overcategory theorem applies the criterion of 2.3.2.5 to its actual zero fiber.
    exact ⟨⟨quasicategory_simplicialOvercategory _, isInfinityOperad_overcategory hq' hk hc⟩,
      (hq'.overcategory hc).2.comp hf'⟩
  · let a := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
      (fibrations SSet.{u}) f
    have hi : categoricalEquivalences a.i := by
      rw [← joyalModelCategory_classes.2.1]
      exact a.hi.2
    have hg : categoricalFibrations a.p := by
      rw [← joyalModelCategory_classes.2.2]
      exact a.hp
    have : InnerFibration a.p := ((quasicategoryIsofibrations_iff _).1
      (categoricalFibrations_le_quasicategoryIsofibrations _ hg)).1
    have := SSet.quasicategory_of_innerFibration a.p
    have hm : IsOperadMap q p (a.i ≫ a.p) := a.fac.symm ▸ hf'
    rw [replacementTest hp' hq'.1 hf' a.fac hi hg]
    constructor
    · intro h c hc
      rw [← a.fac]
      apply (sliceTest hp' hq' hm hi hg hc).2
      have hr := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_simplicialOvercategoryProjection
          (SSet.const (a.i.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ _))
      intro z α hz hα
      obtain ⟨e, he, he', hec⟩ := h _ α hz hα
      obtain ⟨l, hl, hl', hlc⟩ := hr.1.2 e (SSet.const z) (by rw [SSet.const_comp, he]; rfl)
      exact ⟨l, hl, by rw [← Category.assoc, hl', he'],
        isCartesianEdge_comp _ _ _ hlc (by rw [hl']; exact hec)⟩
    · intro h d α hd hα
      obtain ⟨c, hc, z, rfl⟩ := coverBySlices hq'.1 hi d
      have hs := h c hc
      rw [← a.fac] at hs
      obtain ⟨e, he, he', hec⟩ := (sliceTest hp' hq' hm hi hg hc).1 hs z α hd hα
      have hr := isRightFibration_simplicialOvercategoryProjection
        (SSet.const (a.i.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ _)
      exact ⟨_, by rw [← Category.assoc, he, SSet.const_comp],
        by rw [Category.assoc, he'], projectCartesian hr hec⟩

end HABook
