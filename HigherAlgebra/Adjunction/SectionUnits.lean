module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
-- Reuse the strict vertical comparison and its pullback squares.
import all HigherAlgebra.Adjunction.RelativeLeftAdjoint
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
-- Evaluate the unit after applying the internal hom functor.
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.FibrationDuality
-- The homotopy of the chosen cylinder has the prescribed underlying map.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Compatible adjunction units on sections

Given categorical fibrations over a Kan complex and a functor over the base
which is a right adjoint on each fiber, choose a single left adjoint over the
base. Postcomposition gives adjunctions on the categories of sections above
all diagrams. The units commute strictly with restriction of the diagram.

For [HA 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279)
the relevant restrictions are from the identity of the base to each vertex.
The comparison needs the same unit on both sides. We use HA 7.3.2.6 to
choose a vertical unit and the mapping-space argument of HA 7.3.2.5 to
test universality of its prescribed lift. The first projection determines
that lift because the second projection lands in the point.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory
    functionSpaceDiagramPoint kanComplex_standardPoint sectionSpace sectionSpacePostcompose
    sectionSpaceRestriction)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Adjunction

attribute [local instance] rightMappingSpace_kanComplex

private theorem fibration_comparison_leg {X S K : SSet.{u}} [S.Quasicategory]
    (r : X ⟶ S) [InnerFibration r] (x y : X _⦋0⦌)
    (e : rightMappingSpace (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y) ≅ K) :
    Fibration (rightMappingSpaceMap r x y ≫ e.hom) := by
  exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _
    ((fibration_iff _).1 (fibration_rightMappingSpaceMap r x y)) (MorphismProperty.of_isIso _ _))

/-- A vertical universal arrow remains universal after base change. The
pullbacks need not be the chosen ones. Only the projections of the lifted
edge are prescribed, and no functorial choice of universal arrows is required. -/
public theorem isUniversalArrow_of_isPullback
    {C D E C' D' E' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory] [E'.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} [InnerFibration q] [InnerFibration p]
    {b : E' ⟶ E} {πC : C' ⟶ C} {q' : C' ⟶ E'} {πD : D' ⟶ D} {p' : D' ⟶ E'}
    (sqC : IsPullback πC q' q b) (sqD : IsPullback πD p' p b)
    {G : D ⟶ C} {G' : D' ⟶ C'} (w : G ≫ q = p)
    (h₁ : G' ≫ πC = πD ≫ G) (h₂ : G' ≫ q' = p')
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : Edge x (G.app (op ⦋0⦌) y))
    (ha : IsUniversalArrow G x y a)
    (hqa : q.app (op ⦋1⦌) a.edge = E.σ 0 (q.app (op ⦋0⦌) x))
    {x' : C' _⦋0⦌} {y' : D' _⦋0⦌} (a' : Edge x' (G'.app (op ⦋0⦌) y'))
    (hx : πC.app (op ⦋0⦌) x' = x) (hy : πD.app (op ⦋0⦌) y' = y)
    (he : πC.app (op ⦋1⦌) a'.edge = a.edge)
    (hv : q'.app (op ⦋1⦌) a'.edge = E'.σ 0 (q'.app (op ⦋0⦌) x')) :
    IsUniversalArrow G' x' y' a' := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let : C'.op.Quasicategory := quasicategory_op
  let : D'.op.Quasicategory := quasicategory_op
  let : E'.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  let : InnerFibration (opFunctor.map q) := innerFibration_op q
  intro z'
  let z := πD.app (op ⦋0⦌) z'
  obtain ⟨f, hf, hfiso, hbc⟩ := exists_strictVerticalComparison q p G w x y z a hqa
  obtain ⟨g, hg, htop, sD, sC, hgiso⟩ :=
    hbc sqC sqD x' y' z' hx hy rfl G' h₁ h₂ a' he hv
  have hf' : HasSimplicialHomotopyInverse f := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan f).mp
    have := ha z
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom), hfiso]
    infer_instance
  have hg' : HasSimplicialHomotopyInverse g :=
    @hasSimplicialHomotopyInverse_baseChange_of_fibration _ _ _ _ _ _ inferInstance inferInstance
      _ _ (fibration_comparison_leg (opFunctor.map p) _ _ _)
      (fibration_comparison_leg (opFunctor.map q) _ _ _) _ _ _ _ _ sD sC _ hf hf' _ htop hg
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan g).mpr hg'
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom), ← hgiso]
  infer_instance

/-- Over a Kan base, left adjoints on the fibers of a functor between categorical
fibrations give a relative left adjoint with strictly vertical unit. -/
private theorem exists_verticalUnit_of_fiber_leftAdjoints
    {C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [S.KanComplex]
    (q : C ⟶ S) (p : D ⟶ S) (G : D ⟶ C)
    (hq : IsCategoricalFibration q) (hp : IsCategoricalFibration p) (w : G ≫ q = p)
    (h : ∀ s : S _⦋0⦌,
      let Ds := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Cs := pullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Gs : Ds ⟶ Cs := pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
        (by rw [Category.assoc, w, pullback.condition])
      ∃ Fs : Cs ⟶ Ds, IsQuasicategoryLeftAdjoint Fs Gs) :
    ∃ (F : C ⟶ D) (u : AdjunctionUnitTransformation F G),
      u.IsUnit ∧ u.h ≫ q = fst C Δ[1] ≫ q ∧ F ≫ p = q := by
  have cart {X : SSet.{u}} {r : X ⟶ S} (hr : IsCategoricalFibration r) :
      IsCartesianFibration r :=
    isCartesianFibration_iff_categoricalFibrations_of_kanComplex.mpr
      ((isCategoricalFibration_iff_categoricalFibrations r).mp hr)
  let := hp.innerFibration
  let := hq.innerFibration
  refine (HigherAlgebra.Adjunction.exists_relativeLeftAdjoint_iff q p G
    (cart hq).isLocallyCartesianFibration hq (cart hp).isLocallyCartesianFibration hp w).mpr
    ⟨h, fun e he ↦ ?_⟩
  rw [(cart hp).isLocallyCartesianEdge_iff, isCartesianEdge_iff_invStruct_of_kanBase] at he
  rw [(cart hq).isLocallyCartesianEdge_iff, isCartesianEdge_iff_invStruct_of_kanBase,
    SSet.yonedaEquiv_comp]
  exact he.map fun i ↦ (i.map G).ofEq rfl

section

variable {C D S K : SSet.{u}} {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

private theorem whiskerIhomUnit_over {F : C ⟶ D} (η : AdjunctionUnitTransformation F G)
    (hηq : η.h ≫ q = fst C Δ[1] ≫ q) (K : SSet.{u}) :
    (whiskerIhomUnit η K).h ≫ (ihom K).map q =
      fst ((ihom K).obj C) Δ[1] ≫ (ihom K).map q := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_right]
  unfold whiskerIhomUnit
  dsimp only
  rw [uncurry_curry, Category.assoc, Category.assoc, hηq, uncurry_eq]
  rfl

/-- A vertical adjunction induces an adjunction by postcomposition on sections
over any fixed diagram, in particular over the identity of the base. -/
private theorem exists_sectionUnit [C.Quasicategory] [D.Quasicategory] [S.Quasicategory]
    (hq : IsCategoricalFibration q) (hp : IsCategoricalFibration p)
    (hGq : G ≫ q = p) {F : C ⟶ D} (η : AdjunctionUnitTransformation F G)
    (hη : η.IsUnit) (hηq : η.h ≫ q = fst C Δ[1] ≫ q) (hFp : F ≫ p = q)
    (b : K ⟶ S) :
    letI : InnerFibration q := hq.innerFibration
    letI : (sectionSpace q b).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q b
    letI : InnerFibration p := hp.innerFibration
    letI : (sectionSpace p b).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p b
    ∃ u : AdjunctionUnitTransformation (sectionSpacePostcompose q p F hFp b)
      (sectionSpacePostcompose p q G hGq b), u.IsUnit ∧
      u.h ≫ pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) =
        pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) ▷ Δ[1] ≫
          (whiskerIhomUnit η K).h := by
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration p := hp.innerFibration
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace q b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q b
  let : (sectionSpace p b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p b
  have hG : (ihom K).map G ≫ (ihom K).map q = (ihom K).map p := by
    rw [← Functor.map_comp, hGq]
  let π := pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b)
  let ρ := pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint b)
  let L := sectionSpacePostcompose q p F hFp b
  let R := sectionSpacePostcompose p q G hGq b
  have hL : L ≫ ρ = π ≫ (ihom K).map F := pullback.lift_fst _ _ _
  have hR : R ≫ π = ρ ≫ (ihom K).map G := pullback.lift_fst _ _ _
  let v := whiskerIhomUnit η K
  let H : sectionSpace q b ⊗ (Δ[1] : SSet.{u}) ⟶ sectionSpace q b :=
    pullback.lift (π ▷ Δ[1] ≫ v.h)
      (fst (sectionSpace q b) Δ[1] ≫ pullback.snd ((ihom K).map q) (functionSpaceDiagramPoint b))
      (by
        rw [Category.assoc, whiskerIhomUnit_over η hηq K,
          CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, ← pullback.condition])
  have hπ : H ≫ π = π ▷ Δ[1] ≫ v.h := pullback.lift_fst _ _ _
  let u : AdjunctionUnitTransformation L R :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder H
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, hπ, ι₀_comp_assoc, v.h₀, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, hπ, ι₁_comp_assoc, v.h₁, Category.assoc L, hR, reassoc_of% hL]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨u, ?_, hπ⟩
  intro x
  let z := π.app (op ⦋0⦌) x
  refine HigherAlgebra.Adjunction.isUniversalArrow_of_isPullback
    (IsPullback.of_hasPullback ((ihom K).map q) (functionSpaceDiagramPoint b))
    (IsPullback.of_hasPullback ((ihom K).map p) (functionSpaceDiagramPoint b))
    (G' := R) hG hR (pullback.lift_snd _ _ _)
    (y := ((ihom K).map F).app (op ⦋0⦌) z) (v.component z)
    (whiskerIhomUnit_isUnit η hη K z) ?_
    (y' := L.app (op ⦋0⦌) x) (u.component x) rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, v.component_yoneda, Category.assoc,
      whiskerIhomUnit_over η hηq K, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · have hu : u.h ≫ π = π ▷ Δ[1] ≫ v.h := hπ
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, u.component_yoneda, Category.assoc, hu,
      v.component_yoneda, ← Category.assoc, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  · apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem whiskerIhomUnit_pre {F : C ⟶ D} (η : AdjunctionUnitTransformation F G)
    {L : SSet.{u}} (i : L ⟶ K) :
    (whiskerIhomUnit η K).h ≫ (pre i).app C =
      (pre i).app C ▷ Δ[1] ≫ (whiskerIhomUnit η L).h := by
  apply uncurry_injective
  unfold whiskerIhomUnit
  dsimp only
  rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry,
    associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, id_tensor_pre_app_comp_ev]

/-- The chosen section units are compatible with restriction along every shape map. -/
private theorem restrict_sectionUnit {F : C ⟶ D} (η : AdjunctionUnitTransformation F G)
    {L : SSet.{u}} (b : K ⟶ S) (i : L ⟶ K)
    {u : sectionSpace q b ⊗ (Δ[1] : SSet.{u}) ⟶ sectionSpace q b}
    {v : sectionSpace q (i ≫ b) ⊗ (Δ[1] : SSet.{u}) ⟶ sectionSpace q (i ≫ b)}
    (hu : u ≫ pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) ▷ Δ[1] ≫
        (whiskerIhomUnit η K).h)
    (hv : v ≫ pullback.fst ((ihom L).map q) (functionSpaceDiagramPoint (i ≫ b)) =
      pullback.fst ((ihom L).map q) (functionSpaceDiagramPoint (i ≫ b)) ▷ Δ[1] ≫
        (whiskerIhomUnit η L).h) :
    u ≫ sectionSpaceRestriction i q b = sectionSpaceRestriction i q b ▷ Δ[1] ≫ v := by
  apply pullback.hom_ext
  · have h : sectionSpaceRestriction i q b ≫
        pullback.fst ((ihom L).map q) (functionSpaceDiagramPoint (i ≫ b)) =
        pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) ≫ (pre i).app C :=
      pullback.lift_fst _ _ _
    rw [Category.assoc u, h, reassoc_of% hu, whiskerIhomUnit_pre η i,
      Category.assoc (sectionSpaceRestriction i q b ▷ _), hv,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end

/-- All section categories admit compatible adjunction units, chosen
simultaneously from the fiberwise existence hypothesis. -/
public theorem exists_compatibleSectionUnits
    {C D S : SSet.{u}} [S.KanComplex]
    (q : C ⟶ S) (p : D ⟶ S) (G : D ⟶ C)
    (hq : IsCategoricalFibration q) (hp : IsCategoricalFibration p) (w : G ≫ q = p)
    (h : ∀ s : S _⦋0⦌,
      let Ds := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Cs := pullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Gs : Ds ⟶ Cs := pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
        (by rw [Category.assoc, w, pullback.condition])
      ∃ Fs : Cs ⟶ Ds, IsQuasicategoryLeftAdjoint Fs Gs) :
    letI : InnerFibration q := hq.innerFibration
    letI : InnerFibration p := hp.innerFibration
    letI : ∀ {K : SSet.{u}} (b : K ⟶ S), (sectionSpace q b).Quasicategory :=
      fun b ↦ PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q b
    letI : ∀ {K : SSet.{u}} (b : K ⟶ S), (sectionSpace p b).Quasicategory :=
      fun b ↦ PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p b
    ∃ (F : C ⟶ D) (hF : F ≫ p = q)
      (u : ∀ (K : SSet.{u}) (b : K ⟶ S), AdjunctionUnitTransformation
        (sectionSpacePostcompose q p F hF b) (sectionSpacePostcompose p q G w b)),
      (∀ (K : SSet.{u}) (b : K ⟶ S), (u K b).IsUnit) ∧
      ∀ (K L : SSet.{u}) (b : K ⟶ S) (i : L ⟶ K),
        (u K b).h ≫ sectionSpaceRestriction i q b =
          sectionSpaceRestriction i q b ▷ Δ[1] ≫ (u L (i ≫ b)).h := by
  have : InnerFibration q := hq.innerFibration
  have : InnerFibration p := hp.innerFibration
  have : C.Quasicategory := quasicategory_of_innerFibration q
  have : D.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨F, η, hη, hηq, hF⟩ :=
    exists_verticalUnit_of_fiber_leftAdjoints q p G hq hp w h
  choose u hu hproj using fun (K : SSet.{u}) (b : K ⟶ S) ↦
    exists_sectionUnit hq hp w η hη hηq hF b
  exact ⟨F, hF, u, hu, fun K L b i ↦ restrict_sectionUnit η b i (hproj K b) (hproj L (i ≫ b))⟩

end HigherAlgebra.Adjunction
