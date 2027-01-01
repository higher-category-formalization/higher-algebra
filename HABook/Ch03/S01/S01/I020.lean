module

public import HASpec.Ch03.S01.S01.I020
import all HABook.Ch03.S01.S01.I016
import HABook.Ch03.S01.S01.I015
import all HABook.Ch03.S01.S01.I002
import all HABook.Ch02.S02.S04.I006
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Operad.ActiveFiberComparison
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsForward
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherAlgebra.Operad.ConcatenationUniqueness
import all HigherToposTheory.Chapter5.FiniteLoopIndObstruction
import all HigherToposTheory.Chapter5.FixedSourceColimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Operad.RelativeEnvelope.Basic
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.MultimorphismSpace
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import all HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open HigherAlgebra.Operad.StrictConcatenation (actSub)
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

/-- Insert the moving coordinate alongside the chosen objects in the other factors. -/
private noncomputable def oneVariableInsertion {J : Type u} [DecidableEq J]
    {E : J → SSet.{u}} (i : J) (c : ∀ j, j ≠ i → (E j) _⦋0⦌) :
    E i ⟶ ∏ᶜ E :=
  Pi.lift fun j ↦ if h : j = i then eqToHom (congrArg E h.symm) else SSet.const (c j h)

/-- The original pushforward preserves the cone when the inert transports identify
it, up to homotopy, with a colimit in one variable with the other inputs fixed. -/
private theorem isColimitDiagram_pushforward_of_one_variable
    {K O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q)
    (hc : IsInfinityOperad (q ≫ r))
    {N : FinitePointed.{u}} {W Z : O _⦋0⦌}
    {colors : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {projections : ∀ j, Edge W (colors j)}
    (hsum : IsDirectSum r colors W projections)
    {f : Edge W Z} {mBang : strictFiber q W ⟶ strictFiber q Z}
    (hm : ∃ H, IsEdgeTransport q f mBang H)
    (hcompat : ∀ (G : (∏ᶜ fun j ↦ strictFiber q (colors j)) ⟶ strictFiber q Z),
      IsTensorFunctor q projections f G →
      ∀ (i : ULift.{u} (Fin N.arity))
        (s : strictFiber q (colors i) ⟶ ∏ᶜ fun j ↦ strictFiber q (colors j)),
        s ≫ Pi.π _ i = 𝟙 _ →
        (∀ j, j ≠ i → ∃ c, s ≫ Pi.π _ j = SSet.const c) →
        ∀ d : simplicialRightCone K ⟶ strictFiber q (colors i),
          IsColimitDiagram d → IsColimitDiagram (d ≫ s ≫ G))
    {P : ∀ j, strictFiber q W ⟶ strictFiber q (colors j)}
    (hP : ∀ j, ∃ H, IsEdgeTransport q (projections j) (P j) H)
    (i : ULift.{u} (Fin N.arity))
    (c : ∀ j, j ≠ i → (strictFiber q (colors j)) _⦋0⦌)
    {d : simplicialRightCone K ⟶ strictFiber q (colors i)}
    (hd : IsColimitDiagram d) (b : simplicialRightCone K ⟶ strictFiber q W)
    (hb₀ : AreHomotopic (b ≫ P i) d)
    (hb₁ : ∀ j (hj : j ≠ i), AreHomotopic (b ≫ P j) (SSet.const (c j hj))) :
    IsColimitDiagram (b ≫ mBang) := by
  let : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (strictFiber q W).Quasicategory := quasicategory_strictFiber W
  let : (strictFiber q Z).Quasicategory := quasicategory_strictFiber Z
  let : (∏ᶜ fun j ↦ strictFiber q (colors j)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun j ↦ quasicategory_strictFiber (colors j)
  obtain ⟨inverse, hinverse, _⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1
    (hr.categoricalEquivalences_lift hq hc hsum hP)
  let G := inverse ≫ mBang
  have hG : AreHomotopic (Pi.lift P ≫ G) mBang := by
    simpa only [G, Category.assoc, Category.id_comp] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hinverse).comp_right mBang
  let s := oneVariableInsertion i c
  have hs : s ≫ Pi.π _ i = 𝟙 _ := by simp [s, oneVariableInsertion]
  have hs' (j) (hj : j ≠ i) : s ≫ Pi.π _ j = SSet.const (c j hj) := by
    simp [s, oneVariableInsertion, hj]
  have hb : AreHomotopic (b ≫ Pi.lift P) (d ≫ s) := by
    apply (HigherToposTheory.areHomotopic_pi_iff fun j ↦ quasicategory_strictFiber (colors j)).2
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Category.assoc, Pi.lift_comp_π, hs, Category.comp_id] using hb₀
    · simpa only [Category.assoc, Pi.lift_comp_π, hs' j hj, SSet.comp_const] using hb₁ j hj
  have hcolimit := hcompat G ⟨P, mBang, hP, hm, hG⟩ i s hs (fun j hj ↦ ⟨_, hs' j hj⟩) d hd
  have hcompare : AreHomotopic (b ≫ mBang) (d ≫ s ≫ G) := by
    simpa only [Category.assoc] using (hG.comp_left b).symm.trans (hb.comp_right G)
  exact (isColimitDiagram_iff_of_areHomotopic hcompare).2 hcolimit

local notation "Interval" => (Δ[1] : SSet)
local notation "Point" => (Δ[0] : SSet)
local notation "Cone[" K "]" => simplicialJoin K Point
local notation "diagram[" K "]" => simplicialJoinInl K Point
local notation "apex[" K "]" => simplicialJoinInr K Point

set_option backward.isDefEq.respectTransparency false in
/-- Lift a prescribed cylinder of cones in the base slice, retaining the whole
terminal cone and both maps of the initial cone. -/
private theorem exists_overcategoryConeCylinder {K C O : SSet.{u}} (q : C ⟶ O)
    [InnerFibration q] (a : Point ⟶ C)
    (d : Cone[K] ⟶ C) (ha : apex[K] ≫ d = a)
    (H : Interval ⊗ K ⟶ C)
    (B : Interval ⊗ K ⟶ simplicialOvercategory (a ≫ q))
    (hH : H ≫ q = B ≫ simplicialOvercategoryProjection (a ≫ q))
    (hH₁ : leftCylinderEndpoint 1 K ≫ H = diagram[K] ≫ d)
    (hB₁ : (simplicialOvercategoryHomEquiv (a ≫ q) K (leftCylinderEndpoint 1 K ≫ B)).val =
      d ≫ q) :
    ∃ T : Interval ⊗ Cone[K] ⟶ C,
      leftCylinderEndpoint 1 (Cone[K]) ≫ T = d ∧
      (Interval ◁ diagram[K]) ≫ T = H ∧
      (Interval ◁ apex[K]) ≫ T = snd _ _ ≫ a ∧
      leftCylinderEndpoint 0 (Cone[K]) ≫ T ≫ q =
        (simplicialOvercategoryHomEquiv (a ≫ q) K (leftCylinderEndpoint 0 K ≫ B)).val := by
  let L := Interval ⊗ K
  let e := simplicialOvercategoryHomEquiv a K
  let F := simplicialOvercategoryHomEquiv a L
  let α := e.symm ⟨d, ha⟩
  let g := simplicialOvercategoryRelativeProjection a q
  let base := pullback.lift H B hH
  have hα : (e α).val = d := congrArg Subtype.val (e.apply_symm_apply _)
  have hsq : α ≫ g = leftCylinderEndpoint 1 K ≫ base := by
    apply pullback.hom_ext
    · simp only [g, base, Category.assoc, simplicialOvercategoryRelativeProjection_fst,
        pullback.lift_fst]
      rw [simplicialOvercategoryProjection_homEquiv, hα, hH₁]
    · simp only [g, base, Category.assoc, simplicialOvercategoryRelativeProjection_snd,
        pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv (a ≫ q) K).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, hα, hB₁]
  have hRight := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRelativeProjection a q)
  let sq : CommSq α (leftCylinderEndpoint 1 K) g base := ⟨hsq⟩
  obtain ⟨l⟩ := ((terminalEndpoint_rightAnodyne K) _ hRight).sq_hasLift sq |>.exists_lift
  let γ := l.l
  have hγH : diagram[L] ≫ (F γ).val = H := by
    change simplicialJoinInl L Point ≫ (simplicialOvercategoryHomEquiv a L γ).val = H
    rw [← simplicialOvercategoryProjection_homEquiv]
    simpa only [g, base, Category.assoc, simplicialOvercategoryRelativeProjection_fst,
      pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) l.fac_right
  have hγB : γ ≫ simplicialOvercategoryPostcomp a q = B := by
    simpa only [g, base, Category.assoc, simplicialOvercategoryRelativeProjection_snd,
      pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) l.fac_right
  refine ⟨coneCylinderComparison Interval K ≫ (F γ).val, ?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% (coneCylinderComparison_endpoint K 1)]
    rw [← simplicialOvercategoryHomEquiv_naturality]
    rw [show leftCylinderEndpoint 1 K ≫ γ = α from l.fac_left, hα]
  · rw [reassoc_of% (whiskerLeft_simplicialJoinInl_coneCylinderComparison Interval K)]
    exact hγH
  · rw [reassoc_of% (whiskerLeft_simplicialJoinInr_coneCylinderComparison Interval K)]
    exact congrArg (snd Interval Point ≫ ·) (F γ).property
  · rw [Category.assoc, reassoc_of% (coneCylinderComparison_endpoint K 0)]
    rw [← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
    rw [← simplicialOvercategoryHomEquiv_postcomp, Category.assoc, hγB]

set_option backward.isDefEq.respectTransparency false in
/-- Transport to the prescribed apex fiber, take a colimit there, and then lift
the transformation in the overcategory to recover the prescribed base cone. -/
private theorem exists_prescribedCocartesianConeCylinder
    {K C O : SSet.{u}} [O.Quasicategory] {q : C ⟶ O} (hq : IsCocartesianFibration q)
    (p : K ⟶ C) (p₀ : Cone[K] ⟶ O) (w : p ≫ q = diagram[K] ≫ p₀)
    (hcol : ∀ d : K ⟶ pullback q (apex[K] ≫ p₀),
      ∃ c : Cone[K] ⟶ pullback q (apex[K] ≫ p₀),
        diagram[K] ≫ c = d ∧ IsColimitDiagram c) :
    ∃ (c : Cone[K] ⟶ pullback q (apex[K] ≫ p₀)) (T : Interval ⊗ Cone[K] ⟶ C),
      IsColimitDiagram c ∧
      leftCylinderEndpoint 1 (Cone[K]) ≫ T = c ≫ pullback.fst _ _ ∧
      (leftCylinderEndpoint 0 (Cone[K]) ≫ T) ≫ q = p₀ ∧
      diagram[K] ≫ leftCylinderEndpoint 0 (Cone[K]) ≫ T = p ∧
      (Interval ◁ apex[K]) ≫ T = snd _ _ ≫ (apex[K] ≫ c ≫ pullback.fst _ _) ∧
      ∀ x : (Cone[K]) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Interval) (SSet.const x) ≫ T) := by
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let s := apex[K] ≫ p₀
  let base := coneCylinderCollapse K ≫ p₀
  have hbase : leftCylinderEndpoint 0 K ≫ base = p ≫ q := by
    dsimp only [base]
    rw [← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse, ← w]
  obtain ⟨H, hH₀, hHq, hHco⟩ :=
    MarkedSSet.exists_cocartesian_lift_leftCylinder hq p base (by
      rw [← hbase, leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hH₀' : leftCylinderEndpoint 0 K ≫ H = p := by
    unfold leftCylinderEndpoint
    rwa [stdSimplex.δ_one_eq_const, SSet.comp_const] at hH₀
  have hH₁ : (leftCylinderEndpoint 1 K ≫ H) ≫ q = stdSimplex.isTerminalObj₀.from K ≫ s := by
    rw [Category.assoc, hHq]
    dsimp only [base]
    rw [← Category.assoc,
      leftCylinderEndpoint_one_coneCylinderCollapse, Category.assoc]
  let d := pullback.lift (leftCylinderEndpoint 1 K ≫ H) (stdSimplex.isTerminalObj₀.from K) hH₁
  obtain ⟨c, hc, hcCol⟩ := hcol d
  let c' := c ≫ pullback.fst q s
  let a := apex[K] ≫ c'
  have hc' : diagram[K] ≫ c' = leftCylinderEndpoint 1 K ≫ H := by
    dsimp only [c']
    rw [← Category.assoc, hc, pullback.lift_fst]
  have hc'q : c' ≫ q = stdSimplex.isTerminalObj₀.from (Cone[K]) ≫ s := by
    dsimp only [c']
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have haq : a ≫ q = s := by
    dsimp only [a]
    rw [Category.assoc, hc'q, ← Category.assoc,
      show apex[K] ≫ stdSimplex.isTerminalObj₀.from (Cone[K]) = 𝟙 Point from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  let D := collapseCylinderCone K ≫ p₀
  have hD : apex[Interval ⊗ K] ≫ D = a ≫ q := by
    dsimp only [D]
    rw [haq, ← Category.assoc, collapseCylinderCone, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp, foldCone_apex]
  let F := simplicialOvercategoryHomEquiv (a ≫ q) (Interval ⊗ K)
  let γ := F.symm ⟨D, hD⟩
  have hγ : (F γ).val = D := congrArg Subtype.val (F.apply_symm_apply _)
  have hproj : H ≫ q = γ ≫ simplicialOvercategoryProjection (a ≫ q) := by
    rw [simplicialOvercategoryProjection_homEquiv, hγ, hHq]
    dsimp only [D, base]
    rw [reassoc_of% (collapseCylinderCone_inl K)]
  have hterm : (simplicialOvercategoryHomEquiv (a ≫ q) K (leftCylinderEndpoint 1 K ≫ γ)).val =
      c' ≫ q := by
    rw [simplicialOvercategoryHomEquiv_naturality, hγ]
    dsimp only [D]
    rw [reassoc_of% (collapseCylinderCone_terminal K), hc'q]
  obtain ⟨T, hT₁, hTbase, hTapex, hT₀⟩ :=
    exists_overcategoryConeCylinder q a c' rfl H γ hproj hc'.symm hterm
  have hproj₀ : (simplicialOvercategoryHomEquiv (a ≫ q) K (leftCylinderEndpoint 0 K ≫ γ)).val =
      p₀ := by
    rw [simplicialOvercategoryHomEquiv_naturality, hγ]
    dsimp only [D]
    rw [reassoc_of% (collapseCylinderCone_initial K)]
  refine ⟨c, T, hcCol, hT₁, (Category.assoc _ _ _).trans (hT₀.trans hproj₀), ?_, hTapex, ?_⟩
  · rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc, hTbase, hH₀']
  · intro x
    rcases simplicialJoin_vertex_mem_range K Point x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerLeft_assoc, hTbase]
      exact hHco v
    · rw [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerLeft_assoc, hTapex,
        CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
      exact isCocartesianEdge_const_of_fibration _

set_option backward.isDefEq.respectTransparency false in
/-- Apply the cone cylinder to the active pullback, with its endpoint in the
original strict fiber used by the operadic colimit criterion. -/
private theorem exists_prescribedActiveConeCylinder {K C O : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hq : IsCocartesianFibration q)
    (qa : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}))
    (ha : qa ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    (p : K ⟶ (actSub (q ≫ r) : SSet.{u}))
    (p₀ : Cone[K] ⟶ (actSub r : SSet.{u})) (w : p ≫ qa = diagram[K] ≫ p₀)
    (hcol : ∀ d : K ⟶ pullback q (apex[K] ≫ p₀ ≫ (actSub r).ι),
      ∃ c : Cone[K] ⟶ pullback q (apex[K] ≫ p₀ ≫ (actSub r).ι),
        diagram[K] ≫ c = d ∧ IsColimitDiagram c) :
    ∃ (c : Cone[K] ⟶ pullback q (apex[K] ≫ p₀ ≫ (actSub r).ι))
      (T : Interval ⊗ Cone[K] ⟶ (actSub (q ≫ r) : SSet.{u})),
      IsColimitDiagram c ∧
      leftCylinderEndpoint 1 (Cone[K]) ≫ T ≫ (actSub (q ≫ r)).ι = c ≫ pullback.fst _ _ ∧
      (leftCylinderEndpoint 0 (Cone[K]) ≫ T) ≫ qa = p₀ ∧
      diagram[K] ≫ leftCylinderEndpoint 0 (Cone[K]) ≫ T = p ∧
      (Interval ◁ apex[K]) ≫ T ≫ (actSub (q ≫ r)).ι =
        snd _ _ ≫ apex[K] ≫ c ≫ pullback.fst _ _ ∧
      ∀ x : (Cone[K]) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Interval) (SSet.const x) ≫
        T ≫ (actSub (q ≫ r)).ι) := by
  have sq := ActiveFiberComparison.isPullback_activeSub r q qa ha
  let : InnerFibration (actSub r).ι := ActiveFiberComparison.innerFibration_activeSub r
  let : (actSub r : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (actSub r).ι
  have hqa := (isCocartesianFibration_iff_shared qa).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback sq
      ((isCocartesianFibration_iff_shared q).1 hq))
  let tip := apex[K] ≫ p₀
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration qa := ((isCocartesianFibration_iff_exists_isCocartesianEdge qa).1 hqa).1
  let : (pullback qa tip).Quasicategory := quasicategory_of_innerFibration (pullback.snd qa tip)
  let : (pullback q (tip ≫ (actSub r).ι)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q (tip ≫ (actSub r).ι))
  let e := ((IsPullback.of_hasPullback qa tip).paste_horiz sq).isoPullback
  have hh : ∀ d : K ⟶ pullback qa tip,
      ∃ c : Cone[K] ⟶ pullback qa tip, diagram[K] ≫ c = d ∧ IsColimitDiagram c := by
    intro d
    obtain ⟨c, hc, hcc⟩ := hcol (d ≫ e.hom)
    refine ⟨c ≫ e.inv, by rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id], ?_⟩
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c).2 hcc
  obtain ⟨c, T, hcc, hT₁, hT₀, hTp, hTa, hTco⟩ :=
    HABook.exists_prescribedCocartesianConeCylinder hqa p p₀ w hh
  have he : e.hom ≫ pullback.fst _ _ = pullback.fst qa tip ≫ (actSub (q ≫ r)).ι :=
    IsPullback.isoPullback_hom_fst _
  refine ⟨c ≫ e.hom, T, (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) c).2 hcc, ?_, hT₀, hTp, ?_, ?_⟩
  · rw [reassoc_of% hT₁, Category.assoc]
    exact congrArg (c ≫ ·) he.symm
  · rw [reassoc_of% hTa]
    exact congrArg (snd Interval Point ≫ apex[K] ≫ c ≫ ·) he.symm
  · intro x
    rw [← Category.assoc]
    exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq _).1 (hTco x)

section EnvelopeProjection

open HigherAlgebra.Operad.MonoidalEnvelope
open HigherAlgebra.FinitePointed (IsInert inert_active_factorization_system)
open MorphismProperty
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)

/-- Compare an envelope coCartesian edge with the lift obtained by factoring its
base square. The comparison is invertible, so the source projection is an
inert coCartesian lift over the left leg of the original square. -/
private theorem envelopeProjection_cocartesian
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {x y : (Env' p) _⦋0⦌} (d : Edge x y)
    {S T : ActiveArrow.{u}} (φ : S ⟶ T)
    (hφ : EdgeOver (π₂ p) d φ) (hd : IsCocartesianEdge (q' p) (SSet.yonedaEquiv.symm d.edge)) :
    IsInert φ.hom.left ∧ IsCocartesianLift p (d.map (π₁ p)) φ.hom.left := by
  let := quasicategory_env' p
  let : InnerFibration (q' p) := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨K, γ, b, hγ, hb, he⟩ := inert_active_factorization_system.1 _ _ (S.obj.hom ≫ φ.hom.right)
  let U : ActiveArrow.{u} := ⟨Arrow.mk b, hb⟩
  let ψ : S ⟶ U := ObjectProperty.homMk (Arrow.homMk γ φ.hom.right he)
  obtain ⟨z, a, ha, haC, haEnv⟩ := exists_lift_of_activeMorph p hp.1 hφ.source ψ hγ
  have hdEnv : EdgeOver (q' p) d φ.hom.right := by
    change (nerveMap activeTarget).app (op ⦋1⦌) ((π₂ p).app (op ⦋1⦌) d.edge) = _
    rw [show (π₂ p).app (op ⦋1⦌) d.edge = _ from hφ]
    exact nerveMap_app_mk₁ activeTarget φ
  obtain ⟨k, ⟨hki⟩, ⟨σ⟩, _⟩ :=
    exists_invStruct_of_isCocartesianEdge a d haEnv.2 hd (haEnv.1.trans hdEnv.symm)
  have hkIso := (isIso_homMk_iff_nonempty_invStruct (k.map (π₁ p))).2 ⟨hki.map (π₁ p)⟩
  have hco := (isCocartesianEdge_iff_of_compStruct (σ.map (π₁ p)) haC.2).1
    (isCocartesianEdge_of_isIso_homMk p (k.map (π₁ p)))
  have hdC : EdgeOver p (d.map (π₁ p)) φ.hom.left := by
    change ((π₁ p ≫ p).app (op ⦋1⦌) d.edge) = _
    rw [pullback.condition]
    change (nerveMap activeSource).app (op ⦋1⦌) ((π₂ p).app (op ⦋1⦌) d.edge) = _
    rw [show (π₂ p).app (op ⦋1⦌) d.edge = _ from hφ]
    exact nerveMap_app_mk₁ activeSource φ
  refine ⟨?_, hdC, hco⟩
  obtain ⟨V, W, f, hf⟩ := ComposableArrows.mk₁_surjective ((π₂ p).app (op ⦋1⦌) k.edge)
  have hk : EdgeOver (π₂ p) k f := hf
  obtain rfl : U = V := congrArg (fun t : ComposableArrows ActiveArrow.{u} 0 ↦ t.obj 0)
    ((EdgeOver.target (show EdgeOver (π₂ p) a ψ from ha)).symm.trans hk.source)
  obtain rfl : W = T := congrArg (fun t : ComposableArrows ActiveArrow.{u} 0 ↦ t.obj 0)
    (hk.target.symm.trans hφ.target)
  have hfIso : IsIso f := by
    have hIso : IsIso (HomotopyCategory.homMk (nerve.edgeMk f)) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(hki.map (π₂ p)).ofEq (show (k.map (π₂ p)).edge = (nerve.edgeMk f).edge from hf)⟩
    have hh := (isIso_homMk_nerve_iff (nerve.edgeMk f)).1 hIso
    rwa [nerve.homEquiv_edgeMk] at hh
  have hf' : IsInert f.hom.left := FinitePointed.isInert_of_isIso (activeSource.map f)
  have hcomp := EdgeOver.comp σ (show EdgeOver (π₂ p) a ψ from ha) hk
  have hm : ψ ≫ f = φ := hcomp.unique hφ
  rw [← hm]
  exact FinitePointed.inert.comp_mem _ _ hγ hf'

/-- Over an active map, the source projection of an envelope coCartesian edge
is an equivalence. In the inert–active factorization the inert leg is invertible. -/
private theorem envelopeProjection_equivalence
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {x y : (Env' p) _⦋0⦌} (d : Edge x y)
    {S T : ActiveArrow.{u}} (φ : S ⟶ T)
    (hφ : EdgeOver (π₂ p) d φ) (hd : IsCocartesianEdge (q' p) (SSet.yonedaEquiv.symm d.edge))
    (hact : φ.hom.right.toFun ⁻¹' {none} = {none}) :
    Nonempty (d.map (π₁ p)).InvStruct := by
  obtain ⟨hi, ho, hc⟩ := envelopeProjection_cocartesian hp d φ hφ hd
  have hcomp : (S.obj.hom ≫ φ.hom.right).toFun ⁻¹' {none} = {none} :=
    FinitePointed.active_comp _ _ _ _ _ S.property hact
  obtain ⟨e, he, _⟩ := inert_active_factorization_system.2.1
    S.obj.left S.obj.left T.obj.left T.obj.right
    (𝟙 _) (S.obj.hom ≫ φ.hom.right) φ.hom.left T.obj.hom
    (FinitePointed.isInert_of_isIso (𝟙 _)) hcomp hi T.property
    ((Category.id_comp _).trans (Arrow.w φ.hom).symm)
  have heq := (Category.id_comp e.hom).symm.trans he.1
  have hLeftIso : IsIso φ.hom.left := heq ▸ (inferInstance : IsIso e.hom)
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have hIso : IsIso (HomotopyCategory.homMk (nerve.edgeMk φ.hom.left)) :=
    (isIso_homMk_nerve_iff _).2 (by rw [nerve.homEquiv_edgeMk]; exact hLeftIso)
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
  exact nonempty_invStruct_of_isCocartesianEdge (p := p) (d.map (π₁ p))
    hc ⟨I.ofEq ho.symm⟩

/-- The vertex component of a transport in the monoidal envelope projects
to the coCartesian left leg of the corresponding active-arrow square. -/
private theorem envelopeTransport_source
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (E : Env' p ≅ monoidalEnvelope p)
    (hSrc : E.hom ≫ RelativeEnvelope.source (𝟙 _) p = π₁ p)
    (hProj : E.hom ≫ monoidalEnvelopeProj p = q' p)
    {M N : FinitePointed.{u}} (g : M ⟶ N)
    {F : strictFiber (monoidalEnvelopeProj p) (ComposableArrows.mk₀ M) ⟶
      strictFiber (monoidalEnvelopeProj p) (ComposableArrows.mk₀ N)}
    {H : strictFiber (monoidalEnvelopeProj p) (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ monoidalEnvelope p}
    (hH : IsEdgeTransport (monoidalEnvelopeProj p) (nerve.edgeMk g) F H)
    (d : (strictFiber (monoidalEnvelopeProj p) (ComposableArrows.mk₀ M)) _⦋0⦌)
    {S : ActiveArrow.{u}}
    (hS : (pullback.fst _ _ ≫ E.inv ≫ π₂ p).app (op ⦋0⦌) d = ComposableArrows.mk₀ S)
    (hM : S.obj.right = M) :
    let u := lift (SSet.const d) (𝟙 Δ[1]) ≫ H ≫ RelativeEnvelope.source (𝟙 _) p
    ∃ (K : FinitePointed.{u}) (γ : S.obj.left ⟶ K) (b : K ⟶ N),
      γ ≫ b = S.obj.hom ≫ eqToHom hM ≫ g ∧ IsInert γ ∧ b.toFun ⁻¹' {none} = {none} ∧
      u ≫ p = nerveEdge γ ∧ IsCocartesianEdge p u ∧
      (g.toFun ⁻¹' {none} = {none} → IsEquivalenceEdge u) := by
  subst M
  intro u
  have hSrc' : E.inv ≫ π₁ p = RelativeEnvelope.source (𝟙 _) p :=
    (Iso.inv_comp_eq E).2 hSrc.symm
  have hProj' : E.inv ≫ q' p = monoidalEnvelopeProj p := (Iso.inv_comp_eq E).2 hProj.symm
  obtain ⟨e, he, heOver, heCo⟩ := hH.exists_edge d
  let e' := e.map E.inv
  let y := (pullback.fst (monoidalEnvelopeProj p) (SSet.const (ComposableArrows.mk₀ N)) ≫ E.inv).app (op ⦋0⦌) (F.app (op ⦋0⦌) d)
  let T : ActiveArrow.{u} := ((π₂ p).app (op ⦋0⦌) y).obj 0
  have hT : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ T := ComposableArrows.ext₀ rfl
  obtain ⟨φ, hφ⟩ := exists_edgeOver (p := π₂ p) e' hS hT
  have hright : ComposableArrows.mk₁ φ.hom.right = ComposableArrows.mk₁ g := by
    have hk : (q' p).app (op ⦋1⦌) e'.edge = ComposableArrows.mk₁ φ.hom.right := by
      change (nerveMap activeTarget).app (op ⦋1⦌) ((π₂ p).app (op ⦋1⦌) e'.edge) = _
      rw [show (π₂ p).app (op ⦋1⦌) e'.edge = _ from hφ]
      exact nerveMap_app_mk₁ activeTarget φ
    exact hk.symm.trans ((ConcreteCategory.congr_hom (congr_app hProj' (op ⦋1⦌)) e.edge).trans heOver)
  let hN : T.obj.right = N := congrArg
    (fun z : FinitePointed.nerve.{u} _⦋1⦌ ↦ z.obj 1) hright
  have transportRight {A K L : FinitePointed.{u}} (f : A ⟶ K) (g : A ⟶ L)
      (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
      f ≫ eqToHom (congrArg (fun z : FinitePointed.nerve.{u} _⦋1⦌ ↦ z.obj 1) h) = g := by
    obtain rfl : K = L := congrArg (fun z : FinitePointed.nerve.{u} _⦋1⦌ ↦ z.obj 1) h
    rw [eqToHom_refl, Category.comp_id]
    exact HigherAlgebra.Quasicategory.mk₁_injective h
  have hg : φ.hom.right ≫ eqToHom hN = g := transportRight _ _ hright
  have sq : IsPullback E.hom (q' p) (monoidalEnvelopeProj p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hProj.trans (Category.comp_id _).symm⟩
  have hCo : IsCocartesianEdge (q' p) (SSet.yonedaEquiv.symm e'.edge) := by
    change IsCocartesianEdge (q' p) (SSet.yonedaEquiv.symm (E.inv.app (op ⦋1⦌) e.edge))
    rw [← SSet.yonedaEquiv_symm_comp]
    apply HigherToposTheory.isCocartesianEdge_of_isPullback sq
    rw [Category.assoc, E.inv_hom_id, Category.comp_id]
    exact heCo
  obtain ⟨hi, over, co⟩ := envelopeProjection_cocartesian hp e' φ hφ hCo
  have he' : SSet.yonedaEquiv.symm (e'.map (π₁ p)).edge = u := by
    change SSet.yonedaEquiv.symm ((E.inv ≫ π₁ p).app (op ⦋1⦌) e.edge) = _
    rw [hSrc', ← SSet.yonedaEquiv_symm_comp, he]
    rfl
  have hIso := FinitePointed.active_iso _ _ (eqToIso hN)
  change (eqToHom hN : T.obj.right ⟶ N).toFun ⁻¹' {none} = {none} at hIso
  let b := T.obj.hom ≫ eqToHom hN
  have hb : b.toFun ⁻¹' {none} = {none} :=
    FinitePointed.active_comp _ _ _ _ _ T.property hIso
  refine ⟨T.obj.left, φ.hom.left, b, ?_, hi, hb, ?_, he' ▸ co, fun ha ↦ ?_⟩
  · rw [← hg, eqToHom_refl, Category.id_comp, ← Category.assoc]
    change φ.hom.left ≫ T.obj.hom ≫ eqToHom hN = _
    rw [← Category.assoc, Arrow.w φ.hom, Category.assoc]
  · exact (congrArg (· ≫ p) he').symm.trans ((symm_edge_comp_eq_nerveEdge_iff _ _).2 over)
  · have hact : φ.hom.right.toFun ⁻¹' {none} = {none} := by
      rw [← hg] at ha
      change φ.hom.right.toFun ⁻¹' ((eqToHom hN : T.obj.right ⟶ N).toFun ⁻¹' {none}) = {none} at ha
      rwa [hIso] at ha
    rw [← he', isEquivalenceEdge_edge_iff]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (envelopeProjection_equivalence hp e' φ hφ hCo hact)

end EnvelopeProjection

section EnvelopeBlocks

open HigherAlgebra.Operad.MonoidalEnvelope (exists_inertFactorPartitionEquiv)
open FinitePointed (IsInert ρ)
open SmashPattern (Decomposition ordinary)
open StrictConcatenation (finConcatObj orderedBlockProjection orderedBlockDecomposition)

private theorem blockProjection_eq_some_iff
    {J : Type u} {M : FinitePointed.{u}} {N : J → FinitePointed.{u}} {f : ∀ i, M ⟶ N i}
    (hf : ∀ i, IsInert (f i)) {e : (Σ i, ordinary (N i)) ≃ ordinary M}
    (he : ∀ s, (f s.1).toFun (some (e s)) = some s.2)
    (i : J) (j : ordinary (N i)) (x : Option (ordinary M)) :
    (f i).toFun x = some j ↔ x = some (e ⟨i, j⟩) :=
  ⟨fun h ↦ (hf i j).unique h (he ⟨i, j⟩), fun h ↦ h.symm ▸ he ⟨i, j⟩⟩

private theorem blockProjection_hom_ext
    {J : Type u} {L M : FinitePointed.{u}} {N : J → FinitePointed.{u}} {f : ∀ i, M ⟶ N i}
    (hf : Decomposition f) {a b : L ⟶ M} (h : ∀ i, a ≫ f i = b ≫ f i) : a = b := by
  obtain ⟨hi, e, he⟩ := hf
  apply Pointed.Hom.ext
  funext x
  apply Option.ext
  intro y
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective y
  rw [← blockProjection_eq_some_iff hi he i j, ← blockProjection_eq_some_iff hi he i j]
  exact iff_of_eq (congrArg (fun k : L ⟶ N i ↦ k.toFun x = some j) (h i))

/-- A block decomposition determines the comparison isomorphism by its legs,
even if some of the blocks have no ordinary elements. -/
private theorem existsUnique_blockIso
    {J : Type u} {M M' : FinitePointed.{u}} {N : J → FinitePointed.{u}}
    {f : ∀ i, M ⟶ N i} {g : ∀ i, M' ⟶ N i} (hf : Decomposition f) (hg : Decomposition g) :
    ∃! σ : M ≅ M', ∀ i, σ.hom ≫ g i = f i := by
  obtain ⟨hF, e, he⟩ := hf
  obtain ⟨hG, e', he'⟩ := hg
  let α := e.symm.trans e'
  let σ : M ≅ M' :=
    { hom := ⟨Option.map α, rfl⟩
      inv := ⟨Option.map α.symm, rfl⟩
      hom_inv_id := Pointed.Hom.ext (funext fun x ↦ by
        change (x.map α).map α.symm = x
        cases x <;> simp)
      inv_hom_id := Pointed.Hom.ext (funext fun x ↦ by
        change (x.map α.symm).map α = x
        cases x <;> simp) }
  have hσ (i) : σ.hom ≫ g i = f i := by
    apply Pointed.Hom.ext
    funext x
    apply Option.ext
    intro y
    change (g i).toFun (x.map α) = some y ↔ (f i).toFun x = some y
    rw [blockProjection_eq_some_iff hG he', blockProjection_eq_some_iff hF he]
    cases x with
    | none => simp
    | some x =>
      change some (α x) = some (e' ⟨i, y⟩) ↔ some x = some (e ⟨i, y⟩)
      rw [Option.some.injEq, Option.some.injEq, ← show α (e ⟨i, y⟩) = e' ⟨i, y⟩ by simp [α]]
      exact α.injective.eq_iff
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  apply Iso.ext
  exact blockProjection_hom_ext ⟨hG, e', he'⟩ fun i ↦ (hτ i).trans (hσ i).symm

private theorem envelopeBlockIso {M : FinitePointed.{u}}
    (β : M ⟶ FinitePointed.obj 2) (hβ : β.toFun ⁻¹' {none} = {none})
    (N : Fin 2 → FinitePointed.{u}) (γ : ∀ i, M ⟶ N i) (b : ∀ i, N i ⟶ FinitePointed.obj 1)
    (hγ : ∀ i, IsInert (γ i)) (hb : ∀ i, (b i).toFun ⁻¹' {none} = {none})
    (hsq : ∀ i, γ i ≫ b i = β ≫ ρ (FinitePointed.obj 2) ⟨i⟩) :
    ∃ σ : M ≅ OrderedBinary.binConcatObj (N 0) (N 1),
      σ.hom ≫ OrderedBinary.binProj1 (N 0) (N 1) = γ 0 ∧
      σ.hom ≫ OrderedBinary.binProj2 (N 0) (N 1) = γ 1 := by
  obtain ⟨e, he⟩ := exists_inertFactorPartitionEquiv β hβ (fun i ↦ N i.down)
    (fun i ↦ γ i.down) (fun i ↦ b i.down) (fun i ↦ hγ i.down) (fun i ↦ hb i.down) fun i ↦ hsq i.down
  have hγ' : Decomposition (fun i : ULift.{u} (Fin 2) ↦ γ i.down) := ⟨fun i ↦ hγ i.down, e, he⟩
  obtain ⟨σ, hσ, _⟩ := existsUnique_blockIso hγ' (orderedBlockDecomposition N)
  let c : finConcatObj N ≅ OrderedBinary.binConcatObj (N 0) (N 1) :=
    eqToIso (congrArg FinitePointed.obj (Fin.sum_univ_two (fun i ↦ (N i).arity)))
  refine ⟨σ.trans c, ?_, ?_⟩
  · change (σ.hom ≫ OrderedBinary.twoBlockCast N) ≫ _ = γ 0
    rw [Category.assoc, ← OrderedBinary.twoBlockProj_left]
    exact hσ ⟨0⟩
  · change (σ.hom ≫ OrderedBinary.twoBlockCast N) ≫ _ = γ 1
    rw [Category.assoc, ← OrderedBinary.twoBlockProj_right]
    exact hσ ⟨1⟩

end EnvelopeBlocks

private abbrev unaryArity : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj 1)

/-- A diagram of active maps between unary objects projects to the constant
diagram at arity one. The sole active endomorphism of that arity is the identity. -/
private theorem unaryActive_const
    {B X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} (a : B ⟶ (actSub p : SSet.{u}))
    (h : ∀ x : B _⦋0⦌, (a ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) x = unaryArity) :
    a ≫ (actSub p).ι ≫ p = SSet.const unaryArity := by
  apply nerve_hom_ext_of_edges
  intro s
  have ha := (a.app (op ⦋1⦌) s).2 (𝟙 ⦋1⦌)
  change (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    SSet.yonedaEquiv.symm (X.map (𝟙 ⦋1⦌).op ((a ≫ (actSub p).ι).app (op ⦋1⦌) s)) ≫ p =
      nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}) at ha
  rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, ← SSet.yonedaEquiv_symm_comp,
    Category.assoc] at ha
  obtain ⟨M, N, f, hf, hact⟩ := ha
  have he : EdgeOver (a ≫ (actSub p).ι ≫ p) (Edge.mk' s) f :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).1 hf
  obtain rfl : M = FinitePointed.obj 1 :=
    congrArg (fun t : FinitePointed.nerve.{u} _⦋0⦌ ↦ t.obj 0)
      (he.source.symm.trans (h (B.δ 1 s)))
  obtain rfl : N = FinitePointed.obj 1 :=
    congrArg (fun t : FinitePointed.nerve.{u} _⦋0⦌ ↦ t.obj 0)
      (he.target.symm.trans (h (B.δ 0 s)))
  have hid : f = 𝟙 _ := ((FinitePointed.preimage_none_eq_iff f).1 hact).trans
    (((FinitePointed.preimage_none_eq_iff (𝟙 (FinitePointed.obj 1))).1 rfl).symm)
  exact (he.trans (congrArg ComposableArrows.mk₁ hid)).trans
    ((const_app_one unaryArity s).trans (nerve.σ₀_mk₀_eq (FinitePointed.obj 1))).symm

/-- Selecting unary vertices in the active part is base change along the
original strict arity-one fiber. -/
private theorem isPullback_unaryTargets
    {B X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} (a : B ⟶ (actSub p : SSet.{u}))
    (v : strictFiber p unaryArity ⟶ (actSub p : SSet.{u}))
    (hv : v ≫ (actSub p).ι = pullback.fst _ _)
    (U : B.Subcomplex)
    (hU : U = fullSubcategory B (fun x ↦
      (a ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = unaryArity)) :
    ∃ w : (U : SSet.{u}) ⟶ strictFiber p unaryArity, IsPullback U.ι w a v := by
  subst U
  let U := fullSubcategory B (fun x ↦
    (a ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) = unaryArity)
  have hconst : (U.ι ≫ a) ≫ (actSub p).ι ≫ p = SSet.const unaryArity := by
    apply unaryActive_const
    intro x
    exact (mem_fullSubcategory_obj_zero _ _).1 x.2
  let t : (U : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let w : (U : SSet.{u}) ⟶ strictFiber p unaryArity :=
    pullback.lift ((U.ι ≫ a) ≫ (actSub p).ι) t (by rw [Category.assoc, hconst, SSet.comp_const])
  have hw : U.ι ≫ a = w ≫ v := by
    apply (cancel_mono (actSub p).ι).1
    rw [Category.assoc w, hv, pullback.lift_fst]
  refine ⟨w, IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hw) fun s ↦ ?_)⟩
  have h : Subcomplex.range s.fst ≤ U := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change ((s.fst ≫ a) ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) x = unaryArity
    rw [s.condition, Category.assoc s.snd, ← Category.assoc v, hv]
    exact strictFiber_over (s.snd.app (op ⦋0⦌) x)
  let l := Subcomplex.lift s.fst h
  have hl : l ≫ U.ι = s.fst := Subcomplex.lift_ι _ _
  refine ⟨l, hl, ?_, fun {j} hj _ ↦ (cancel_mono U.ι).1 (hj.trans hl.symm)⟩
  apply pullback.hom_ext
  · change (l ≫ w) ≫ pullback.fst _ _ = s.snd ≫ pullback.fst _ _
    have hc : (l ≫ w) ≫ v = s.snd ≫ v := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl, s.condition]
    simpa only [Category.assoc, hv] using congrArg (· ≫ (actSub p).ι) hc
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

open ActiveFiberComparison in
/-- The selected-target restriction in the envelope weak test is the same
comparison, up to isomorphism of arrows, as the restriction to the strict unary fiber. -/
private theorem envelopeWeak_iff_restrictedComparison
    {A B X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (i : A ⟶ B) (d : B ⟶ (actSub p : SSet.{u})) (qAct : (actSub p : SSet.{u}) ⟶ Y)
    (v : strictFiber p unaryArity ⟶ (actSub p : SSet.{u}))
    (hv : v ≫ (actSub p).ι = pullback.fst _ _) :
    let ψ := simplicialUndercategoryRelativeComparison i d qAct
    let Base := relativeSimplicialUndercategory i d qAct
    let U : Base.Subcomplex := fullSubcategory Base fun x ↦
      p.app (op ⦋0⦌) ((actSub p).ι.app (op ⦋0⦌)
        ((pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ d)).app (op ⦋0⦌)
          (HomotopyCategory.objEquiv x))) = unaryArity
    trivialKanFibrations (pullback.snd ψ U.ι) ↔
      trivialKanFibrations (restrictedComparison i d qAct v) := by
  intro ψ Base U
  let a := relativeSimplicialUndercategoryProjection i d qAct
  obtain ⟨w, hw⟩ := isPullback_unaryTargets a v hv U rfl
  let e := hw.isoPullback
  have he : e.hom ≫ pullback.fst a v = U.ι := hw.isoPullback_hom_fst
  have h := isPullback_overPullbackMap ψ
    (simplicialUndercategoryRelativeComparison_projection i d qAct) v
  have he' : e.inv ≫ U.ι = pullback.fst a v := (Iso.inv_comp_eq e).2 he.symm
  have sq : IsPullback (pullback.fst a v) e.inv (𝟙 Base) U.ι :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans he'.symm⟩
  have sq' : IsPullback (pullback.fst (simplicialUndercategoryProjection d) v)
      (restrictedComparison i d qAct v ≫ e.inv) ψ U.ι := by
    have result := h.paste_vert sq
    rw [Category.comp_id] at result
    exact result
  let E : Arrow.mk (restrictedComparison i d qAct v) ≅ Arrow.mk (pullback.snd ψ U.ι) :=
    Arrow.isoMk sq'.isoPullback e.symm sq'.isoPullback_hom_snd
  exact (trivialKanFibrations.arrow_mk_iso_iff E).symm

section EnvelopeCoherence

open CategoryTheory.MonoidalClosed
open HigherToposTheory.FiniteLoopIndObstruction
open ConcatenationUniqueness SmashPattern
open LeanFormalizations.Quasicategories (nonempty_invStruct_iff_exists_coherentIso_extension)
open CartesianMonoidalCategory (fst toUnit isTerminalTensorUnit)

private theorem ho_map_const {D T : SSet.{u}} (x : D _⦋0⦌) :
    (hoFunctor.map (SSet.const x : T ⟶ D)).toFunctor =
      (CategoryTheory.Functor.const _).obj (HomotopyCategory.mk x) := by
  let g : (𝟙_ SSet.{u}) ⟶ D := SSet.const x
  let t : T ⟶ (𝟙_ SSet.{u}) := toUnit T
  let ε := Functor.Monoidal.εIso hoFunctor.{u}
  have ht : hoFunctor.map t = (toUnit _) ≫ ε.hom := by
    apply (cancel_mono ε.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact isTerminalTensorUnit.hom_ext _ _
  have hg := (hoFunctor.unitHomEquiv_eq D g).symm
  have hgv : hoFunctor.unitHomEquiv D g =
      (CategoryTheory.Functor.const _).obj (HomotopyCategory.mk x) := by
    dsimp only [hoFunctor.unitHomEquiv, Equiv.trans_apply, g]
    have hx : SSet.unitHomEquiv D (SSet.const x) = x := const_app_zero (X := 𝟙_ SSet.{u}) x PUnit.unit
    rw [hx]
    rfl
  rw [← SSet.comp_const t x]
  change (hoFunctor.map (t ≫ g)).toFunctor = _
  rw [CategoryTheory.Functor.map_comp, ht, Category.assoc]
  change (toUnit (hoFunctor.obj T)).toFunctor ⋙
    ((Functor.LaxMonoidal.ε hoFunctor).toFunctor ⋙ (hoFunctor.map g).toFunctor) = _
  rw [hg, hgv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryDiagram_eval (D : SSet.{u}) (C₀ : Type u) [SmallCategory C₀]
    (x : D _⦋0⦌) :
    (functorNerveIso D (Cat.of C₀)).hom ≫
      nerveMap ((evaluation D.HomotopyCategory C₀).obj (HomotopyCategory.mk x)) =
        evalAtVertex x (nerve C₀) := by
  let C := Cat.of C₀
  let T := (ihom D).obj (nerveFunctor.obj C)
  let v : T ⟶ _ := 𝟙 T
  let h : hoFunctor.obj T ⟶ (ihom (hoFunctor.obj D)).obj C :=
    (nerveAdjunction.homEquiv T _).symm (v ≫ (functorNerveIso D C).hom)
  let j : T ⟶ D ⊗ T := lift (SSet.const x) (𝟙 T)
  let J : hoFunctor.obj T ⟶ hoFunctor.obj D ⊗ hoFunctor.obj T :=
    lift (hoFunctor.map (SSet.const x : T ⟶ D)) (𝟙 _)
  let g : (𝟙_ SSet.{u}) ⟶ D := SSet.const x
  let ε := Functor.LaxMonoidal.ε hoFunctor.{u}
  have hj : j = (λ_ T).inv ≫ (g ▷ T) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
        CartesianMonoidalCategory.leftUnitor_inv_fst, SSet.comp_const]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.leftUnitor_inv_snd]
  have hJ' : J = (λ_ (hoFunctor.obj T)).inv ≫
      (ε ▷ hoFunctor.obj T) ≫ (hoFunctor.map g ▷ hoFunctor.obj T) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hc : toUnit (hoFunctor.obj T) ≫ ε = hoFunctor.map (toUnit T) := by
        let e := Functor.Monoidal.εIso hoFunctor.{u}
        apply (cancel_mono e.inv).1
        change (_ ≫ e.hom) ≫ e.inv = _
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact isTerminalTensorUnit.hom_ext _ _
      dsimp only [J]
      simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]
      rw [CartesianMonoidalCategory.lift_fst, reassoc_of% hc, ← CategoryTheory.Functor.map_comp,
        SSet.comp_const]
    · dsimp only [J]
      simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.leftUnitor_inv_snd]
  have hJ : J ≫ (Functor.Monoidal.μIso hoFunctor D T).hom = hoFunctor.map j := by
    rw [hJ', hj]
    change (_ ≫ _ ≫ _) ≫ Functor.LaxMonoidal.μ hoFunctor D T = _
    simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_left]
    simpa only [Category.assoc, ← CategoryTheory.Functor.map_comp] using
      congrArg (· ≫ hoFunctor.map (g ▷ T)) (Functor.LaxMonoidal.left_unitality_inv hoFunctor T)
  have hEval : J ≫ uncurry h =
      h ≫ ((evaluation D.HomotopyCategory C).obj (HomotopyCategory.mk x)).toCatHom := by
    apply Cat.Hom.ext
    rw [uncurry]
    change (J ≫ ((Cat.closed (hoFunctor.obj D)).adj.homEquiv _ _).symm h).toFunctor = _
    delta Cat.closed
    dsimp only
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change (hoFunctor.map (SSet.const x : T ⟶ D)).toFunctor.prod' (𝟭 _) ⋙ _ = _
    rw [ho_map_const]
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (h.toFunctor.obj a).map (𝟙 _) ≫ (h.toFunctor.map f).app _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have ht := functorNerveIso_transpose D T C v
  change uncurry h = _ at ht
  let ev : (ihom (hoFunctor.obj D)).obj C ⟶ C :=
    ((evaluation D.HomotopyCategory C₀).obj (HomotopyCategory.mk x)).toCatHom
  change ((functorNerveIso D C).hom ≫ nerveFunctor.map ev) =
    evalAtVertex x (nerveFunctor.obj C)
  apply (nerveAdjunction.homEquiv T C).symm.injective
  have h₀ := Adjunction.homEquiv_naturality_right_symm nerveAdjunction
    (show T ⟶ nerveFunctor.obj ((ihom (hoFunctor.obj D)).obj C) from
      v ≫ (functorNerveIso D C).hom) ev
  have h₁ := Adjunction.homEquiv_naturality_left_symm nerveAdjunction j (uncurry v)
  have hv : j ≫ uncurry v = evalAtVertex x (nerveFunctor.obj C) :=
    (comp_evalAtVertex x v).symm.trans (Category.id_comp _)
  rw [show (functorNerveIso D C).hom ≫ nerveFunctor.map ev =
      (v ≫ (functorNerveIso D C).hom) ≫ nerveFunctor.map ev from
      by rw [show v = 𝟙 _ from rfl, Category.id_comp], h₀]
  exact hEval.symm.trans ((congrArg (J ≫ ·) ht).trans (by
    rw [← Category.assoc, hJ, ← h₁, hv]))


private noncomputable def ordinaryNerve {D : SSet.{u}} :
    (ihom D).obj FinitePointed.nerve.{u} ≅ nerve (D.HomotopyCategory ⥤ FinitePointed.{u}) :=
  functorNerveIso D (Cat.of FinitePointed.{u})

private noncomputable def ordinaryDiagram {D : SSet.{u}} (a : D ⟶ FinitePointed.nerve.{u}) :
    D.HomotopyCategory ⥤ FinitePointed.{u} :=
  nerveEquiv (ordinaryNerve.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ a))

private theorem ordinaryDiagram_point {D : SSet.{u}} (a : D ⟶ FinitePointed.nerve.{u}) :
    SSet.const (X := (Δ[0] : SSet.{u})) (functionSpaceVertexEquiv D _ a) ≫ ordinaryNerve.hom =
      NerveSimplices.point (ordinaryDiagram a) := by
  rw [SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let v : (nerve (D.HomotopyCategory ⥤ FinitePointed.{u})) _⦋0⦌ :=
    nerveEquiv.symm (ordinaryDiagram a)
  change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm v)
  rw [Equiv.apply_symm_apply]
  exact (Equiv.symm_apply_apply nerveEquiv _).symm

private theorem ordinaryCurry_ends {D : SSet.{u}} {a b : D ⟶ FinitePointed.nerve.{u}}
    {H : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b) :
    stdSimplex.δ (1 : Fin 2) ≫ curry H ≫ ordinaryNerve.hom = NerveSimplices.point (ordinaryDiagram a) ∧
    stdSimplex.δ (0 : Fin 2) ≫ curry H ≫ ordinaryNerve.hom = NerveSimplices.point (ordinaryDiagram b) := by
  constructor
  · rw [← Category.assoc, ← ordinaryDiagram_point]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertexEquiv,
      (whiskerLeft_δ D).1, Category.assoc, h₀]
  · rw [← Category.assoc, ← ordinaryDiagram_point]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functionSpaceVertexEquiv,
      (whiskerLeft_δ D).2, Category.assoc, h₁]

private theorem exists_ordinaryCylinderHom {D : SSet.{u}} {a b : D ⟶ FinitePointed.nerve.{u}}
    {H : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b) :
    ∃ η : ordinaryDiagram a ⟶ ordinaryDiagram b, curry H ≫ ordinaryNerve.hom = NerveSimplices.edge η := by
  obtain ⟨A, B, e, he⟩ := NerveSimplices.edge_exists (curry H ≫ ordinaryNerve.hom)
  have h := ordinaryCurry_ends h₀ h₁
  obtain rfl : A = ordinaryDiagram a := NerveSimplices.point_injective
    ((NerveSimplices.edge_source e).symm.trans ((congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he).trans h.1))
  obtain rfl : B = ordinaryDiagram b := NerveSimplices.point_injective
    ((NerveSimplices.edge_target e).symm.trans ((congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) he).trans h.2))
  exact ⟨e, he.symm⟩

private theorem ordinaryCylinderHom_component {D : SSet.{u}} {a b : D ⟶ FinitePointed.nerve.{u}}
    {H : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}} {η : ordinaryDiagram a ⟶ ordinaryDiagram b}
    (hη : curry H ≫ ordinaryNerve.hom = NerveSimplices.edge η) (x : D _⦋0⦌) :
    lift (SSet.const x) (𝟙 Δ[1]) ≫ H = NerveSimplices.edge (η.app (HomotopyCategory.mk x)) := by
  rw [← uncurry_curry H, ← comp_evalAtVertex, ← show ordinaryNerve.hom ≫ nerveMap ((evaluation D.HomotopyCategory FinitePointed).obj
      (HomotopyCategory.mk x)) = _ from ordinaryDiagram_eval D FinitePointed x,
    ← Category.assoc, hη, NerveSimplices.edge_map]
  rfl

private theorem ordinaryBlockDecomposition {D : SSet.{u}} {J : Type} [Nonempty J]
    {a : D ⟶ FinitePointed.nerve.{u}} {b : J → (D ⟶ FinitePointed.nerve.{u})}
    {P : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    {α : ∀ i, ordinaryDiagram a ⟶ ordinaryDiagram (b i)}
    (hP : ∀ i, curry (P i) ≫ ordinaryNerve.hom = NerveSimplices.edge (α i)) (h : IsBlockFamily a P)
    (d : D.HomotopyCategory) :
    Decomposition (fun i : ULift.{u} J ↦ (α i.down).app d) := by
  induction d using HomotopyCategory.rec with
  | mk d =>
    obtain ⟨M, N, f, _, hf, hlegs⟩ := h d
    have ha (i : J) := NerveSimplices.arrow_eq_of_edge_eq
      ((hlegs i).symm.trans (ordinaryCylinderHom_component (hP i) d))
    obtain rfl : M = (ordinaryDiagram a).obj (HomotopyCategory.mk d) :=
      congrArg Arrow.left (ha (Classical.choice ‹Nonempty J›))
    obtain rfl : N = fun i ↦ (ordinaryDiagram (b i)).obj (HomotopyCategory.mk d) :=
      funext fun i ↦ congrArg Arrow.right (ha i)
    have he (i : J) : f i = (α i).app (HomotopyCategory.mk d) :=
      NerveSimplices.eq_of_edge_eq ((hlegs i).symm.trans (ordinaryCylinderHom_component (hP i) d))
    simpa only [he] using hf

/-- The pointwise comparison of two block decompositions is natural by joint
monicity of the projections. The resulting coherent isomorphism has prisms
with the given projection cylinders as faces. -/
private theorem exists_coherentBlockComparison {D : SSet.{u}} {J : Type} [Nonempty J]
    {a a' : D ⟶ FinitePointed.nerve.{u}} (b : J → (D ⟶ FinitePointed.nerve.{u}))
    (P P' : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}))
    (h₀ : ∀ i, ι₀ ≫ P i = a) (h₀' : ∀ i, ι₀ ≫ P' i = a')
    (h₁ : ∀ i, ι₁ ≫ P i = b i) (h₁' : ∀ i, ι₁ ≫ P' i = b i)
    (h : IsBlockFamily a P) (h' : IsBlockFamily a' P') :
    ∃ E : D ⊗ coherentIso.{u} ⟶ FinitePointed.nerve.{u},
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ E = a' ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ E = a ∧
      ∀ i, ∃ Q : D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u},
        (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q =
          (D ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ E ∧
        (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q = P i ∧
        (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ Q = P' i := by
  choose α hα using fun i ↦ exists_ordinaryCylinderHom (h₀ i) (h₁ i)
  choose α' hα' using fun i ↦ exists_ordinaryCylinderHom (h₀' i) (h₁' i)
  have hBlock := ordinaryBlockDecomposition hα h
  have hBlock' := ordinaryBlockDecomposition hα' h'
  choose s hs _ using fun d ↦ existsUnique_blockIso (hBlock' d) (hBlock d)
  let σ : ordinaryDiagram a' ≅ ordinaryDiagram a :=
    NatIso.ofComponents s (fun {x y} f ↦ by
      apply blockProjection_hom_ext (hBlock y)
      rintro ⟨i⟩
      change ((_ ≫ (s y).hom) ≫ (α i).app y) = (_ ≫ (α i).app y)
      rw [Category.assoc, hs y ⟨i⟩, Category.assoc, (α i).naturality f,
        ← Category.assoc, hs x ⟨i⟩]
      exact (α' i).naturality f)
  have hsα (i : J) : σ.hom ≫ α i = α' i := by
    ext d
    exact hs d ⟨i⟩
  have hi : IsIso (HomotopyCategory.homMk (nerve.edgeMk σ.hom)) :=
    (isIso_homMk_nerve_iff _).2 (by rw [nerve.homEquiv_edgeMk]; exact σ.isIso_hom)
  have hi' : Nonempty (Edge.mk' (SSet.yonedaEquiv (NerveSimplices.edge σ.hom))).InvStruct := by
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
    exact ⟨I.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨k, hk⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension _).1 hi'
  let E : D ⊗ coherentIso.{u} ⟶ FinitePointed.nerve.{u} := uncurry (k ≫ ordinaryNerve.inv)
  have endpoint {v : coherentIso.{u} _⦋0⦌} {f : D ⟶ FinitePointed.nerve.{u}}
      (hv : SSet.const (X := (Δ[0] : SSet.{u})) v ≫ k = NerveSimplices.point (ordinaryDiagram f)) :
      lift (𝟙 D) (SSet.const v) ≫ E = f := by
    let j : D ⟶ D ⊗ Δ[0] := lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D)
    have hj : lift (𝟙 D) (SSet.const v) = j ≫ (D ◁ (SSet.const (X := Δ[0]) v)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [j, SSet.comp_const]
    rw [hj, Category.assoc, show E = uncurry (k ≫ ordinaryNerve.inv) from rfl,
      ← uncurry_natural_left, ← Category.assoc, hv, ← ordinaryDiagram_point,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, uncurry_const_functionSpaceVertexEquiv,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hk₀ : SSet.const (X := (Δ[0] : SSet.{u})) coherentIso.x₀ ≫ k =
      NerveSimplices.point (ordinaryDiagram a') := by
    rw [← SSet.yonedaEquiv_symm_zero, ← coherentIso.hom.δ_one_yonedaEquiv_symm, Category.assoc,
      hk, NerveSimplices.edge_source]
  have hk₁ : SSet.const (X := (Δ[0] : SSet.{u})) coherentIso.x₁ ≫ k =
      NerveSimplices.point (ordinaryDiagram a) := by
    rw [← SSet.yonedaEquiv_symm_zero, ← coherentIso.hom.δ_zero_yonedaEquiv_symm, Category.assoc,
      hk, NerveSimplices.edge_target]
  refine ⟨E, endpoint hk₀, endpoint hk₁, fun i ↦ ?_⟩
  let Q : D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u} := uncurry (NerveSimplices.triangle σ.hom (α i) ≫ ordinaryNerve.inv)
  refine ⟨Q, ?_, ?_, ?_⟩
  · dsimp only [Q, E]
    rw [← uncurry_natural_left, ← uncurry_natural_left, ← Category.assoc,
      NerveSimplices.triangle_face01, ← Category.assoc (SSet.yonedaEquiv.symm coherentIso.hom.edge) k, hk]
  · dsimp only [Q]
    rw [← uncurry_natural_left, ← Category.assoc, NerveSimplices.triangle_face12,
      ← hα i, Category.assoc, Iso.hom_inv_id, Category.comp_id, uncurry_curry]
  · dsimp only [Q]
    rw [← uncurry_natural_left, ← Category.assoc, NerveSimplices.triangle_face02, hsα i,
      ← hα' i, Category.assoc, Iso.hom_inv_id, Category.comp_id, uncurry_curry]


end EnvelopeCoherence

section EnvelopeTensor

open MonoidalEnvelope ConcatenationUniqueness
open StrictConcatenation (IsConcat)
open FinitePointed (ρ allToOne)
open HigherToposTheory.SliceClassification (areHomotopic_of_homotopy homEdge_yoneda)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)

private abbrev envelopeTwo := FinitePointed.obj.{u} 2
private abbrev envelopeOne := FinitePointed.obj.{u} 1

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordered projection cylinders realize the binary tensor of the envelope. -/
private theorem orderedConcatenation_isEnvelopeTensor
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {F : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat 2 p (OrderedBinary.finTwoToPair _ ≫ F)) :
    let qEnv := monoidalEnvelopeProj p
    let D := nerveFiber qEnv envelopeTwo
    let U := nerveFiber qEnv envelopeOne
    ∃ e : U ≅ (actSub p : SSet.{u}),
      e.hom ≫ (actSub p).ι = nerveFiberι qEnv envelopeOne ≫ RelativeEnvelope.source (𝟙 _) p ∧
      ∃ (A : ULift.{u} (Fin 2) → (D ⟶ U)) (L : D ⟶ U),
        (∀ i, ∃ H, IsEdgeTransport qEnv (nerve.edgeMk (ρ envelopeTwo i)) (A i) H) ∧
        (∃ H, IsEdgeTransport qEnv (nerve.edgeMk (allToOne envelopeTwo)) L H) ∧
        AreHomotopic (lift (A ⟨0⟩ ≫ e.hom) (A ⟨1⟩ ≫ e.hom) ≫ F) (L ≫ e.hom) := by
  intro qEnv D U
  obtain ⟨_, hqEnv, _⟩ := monoidalEnvelope_isSymmetricMonoidal p hp
  obtain ⟨_, _, _, e, he⟩ := symmetricEnvelopeFiber C p hp
  have he' : e.hom ≫ (actSub p).ι =
      nerveFiberι qEnv envelopeOne ≫ RelativeEnvelope.source (𝟙 _) p := he
  obtain ⟨E, hSrc, hProj⟩ := exists_envelopeIso_preserves_projections p
  change E.hom ≫ qEnv = q' p at hProj
  have hSrc' : E.inv ≫ π₁ p = RelativeEnvelope.source (𝟙 _) p :=
    (Iso.inv_comp_eq E).2 hSrc.symm
  have hProj' : E.inv ≫ q' p = qEnv := (Iso.inv_comp_eq E).2 hProj.symm
  choose A H hH using fun i : ULift.{u} (Fin 2) ↦ exists_isEdgeTransport hqEnv (nerve.edgeMk (ρ envelopeTwo i))
  obtain ⟨L, B, hB⟩ := exists_isEdgeTransport hqEnv (nerve.edgeMk (allToOne envelopeTwo))
  let S (d : D _⦋0⦌) : ActiveArrow.{u} :=
    ((nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p).app (op ⦋0⦌) d).obj 0
  have hS (d : D _⦋0⦌) :
      (nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p).app (op ⦋0⦌) d =
        ComposableArrows.mk₀ (S d) := ComposableArrows.ext₀ rfl
  have hSright (d : D _⦋0⦌) : (S d).obj.right = envelopeTwo := by
    have hx := strictFiber_over (p := qEnv) (s := ComposableArrows.mk₀ envelopeTwo) d
    have hh : (nerveFiberι qEnv envelopeTwo ≫ qEnv).app (op ⦋0⦌) d =
        ComposableArrows.mk₀ (S d).obj.right := by
      have key : nerveFiberι qEnv envelopeTwo ≫ qEnv =
          (nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p) ≫ nerveMap activeTarget := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (nerveFiberι qEnv envelopeTwo ≫ ·) hProj'.symm
      rw [key]
      change (nerveMap activeTarget).app (op ⦋0⦌)
        ((nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p).app (op ⦋0⦌) d) = _
      rw [hS]
      exact ComposableArrows.ext₀ rfl
    exact congrArg (fun z : FinitePointed.nerve.{u} _⦋0⦌ ↦ z.obj 0) (hh.symm.trans hx)
  let src := RelativeEnvelope.source (𝟙 _) p
  let a : D ⟶ C := nerveFiberι qEnv envelopeTwo ≫ src
  -- Take the source in the operad of each actual envelope projection.
  let P (i : Fin 2) : D ⊗ Δ[1] ⟶ C := H ⟨i⟩ ≫ src
  let α (i : Fin 2) : D ⟶ (actSub p : SSet.{u}) := A ⟨i⟩ ≫ e.hom
  let β (i : Fin 2) : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} := P i ≫ p
  have hP₀ (i) : ι₀ ≫ P i = a := by
    change ι₀ ≫ H ⟨i⟩ ≫ src = _
    rw [reassoc_of% (hH ⟨i⟩).ι₀_comp]
    rfl
  have hP₁ (i) : ι₁ ≫ P i = α i ≫ (actSub p).ι := by
    change ι₁ ≫ H ⟨i⟩ ≫ src = _
    rw [reassoc_of% (hH ⟨i⟩).ι₁_comp]
    change A ⟨i⟩ ≫ (nerveFiberι qEnv envelopeOne ≫ src) =
      (A ⟨i⟩ ≫ e.hom) ≫ (actSub p).ι
    rw [Category.assoc, he']
  have hdata (d : D _⦋0⦌) (i : Fin 2) :=
    envelopeTransport_source hp E hSrc hProj (ρ envelopeTwo ⟨i⟩) (hH ⟨i⟩) d (hS d) (hSright d)
  have hData : HasProjectionData p a (a ≫ p) α β := by
    refine ⟨rfl, ?_, fun i ↦ ⟨_, hP₀ i, hP₁ i, rfl, fun d ↦ ?_⟩⟩
    · intro d
      have hSleft : (a ≫ p).app (op ⦋0⦌) d = ComposableArrows.mk₀ (S d).obj.left := by
        have hb : a ≫ p = (nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p) ≫ nerveMap activeSource := by
          dsimp only [a, src]
          rw [← hSrc', Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (fun z ↦ nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ z)
            (pullback.condition (f := p) (g := nerveMap activeSource))
        rw [hb]
        change (nerveMap activeSource).app (op ⦋0⦌)
          ((nerveFiberι qEnv envelopeTwo ≫ E.inv ≫ π₂ p).app (op ⦋0⦌) d) = _
        rw [hS]
        exact ComposableArrows.ext₀ rfl
      choose N γ b hc hγ hb hz _ _ using hdata d
      let βd := (S d).obj.hom ≫ eqToHom (hSright d)
      have hβd : βd.toFun ⁻¹' {none} = {none} :=
        FinitePointed.active_comp _ _ _ _ _ (S d).property
          (FinitePointed.active_iso _ _ (eqToIso (hSright d)))
      obtain ⟨s, hs⟩ := exists_inertFactorPartitionEquiv βd hβd (fun i ↦ N i.down)
        (fun i ↦ γ i.down) (fun i ↦ b i.down) (fun i ↦ hγ i.down) (fun i ↦ hb i.down)
        fun i ↦ (hc i.down).trans (Category.assoc _ _ _).symm
      refine ⟨_, N, γ, hSleft, ⟨fun i ↦ hγ i.down, s, hs⟩, fun i ↦ ?_⟩
      simpa only [β, P, src, Category.assoc] using hz i
    · obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hdata d i
      exact hc
  let A₂ : D ⟶ ∏ᶜ (fun _ : Fin 2 ↦ (actSub p : SSet.{u})) := Pi.lift α
  let W : D ⟶ C := lift (α 0) (α 1) ≫ F ≫ (actSub p).ι
  let bW : D ⟶ FinitePointed.nerve.{u} := A₂ ≫ Limits.Pi.map (C := SSet.{u}) (fun _ : Fin 2 ↦ (actSub p).ι ≫ p) ≫ StrictConcatenation.finConcatNerve 2
  let βW (i : Fin 2) : D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} := (A₂ ▷ Δ[1]) ≫
    (Limits.Pi.map (C := SSet.{u}) (fun _ : Fin 2 ↦ (actSub p).ι ≫ p) ▷ Δ[1]) ≫ StrictConcatenation.finProjNerve 2 i
  have pair_eq : A₂ ≫ OrderedBinary.finTwoToPair _ = lift (α 0) (α 1) := by
    rw [OrderedBinary.finTwoToPair, CartesianMonoidalCategory.comp_lift, Pi.lift_comp_π, Pi.lift_comp_π]
  have hW₀ := precompProjectionData A₂ (concatProjectionData hF)
  have hW : HasProjectionData p W bW α βW := by
    change HasProjectionData p
      (A₂ ≫ (OrderedBinary.finTwoToPair _ ≫ F) ≫ (actSub p).ι) bW
      (fun i : Fin 2 ↦ A₂ ≫ Pi.π _ i) βW at hW₀
    have key :
        A₂ ≫ (OrderedBinary.finTwoToPair _ ≫ F) ≫ (actSub p).ι = W := by
      dsimp only [W]
      calc
        _ = (A₂ ≫ OrderedBinary.finTwoToPair _) ≫ F ≫ (actSub p).ι := by
          simp only [Category.assoc]
        _ = _ := congrArg (· ≫ F ≫ (actSub p).ι) pair_eq
    rw [key] at hW₀
    convert hW₀ using 1
    funext i
    exact (Pi.lift_comp_π α i).symm
  choose Q hQ₀ hQ₁ hQp _ using hW.2.2
  have hb₀ (i) : ι₀ ≫ β i = a ≫ p := by rw [← Category.assoc]; exact congrArg (· ≫ p) (hP₀ i)
  have hb₁ (i) : ι₁ ≫ β i = α i ≫ (actSub p).ι ≫ p := by
    rw [← Category.assoc, hP₁, Category.assoc]
  have hbW₀ (i) : ι₀ ≫ βW i = bW := by rw [← hQp, ← Category.assoc, hQ₀, hW.1]
  have hbW₁ (i) : ι₁ ≫ βW i = α i ≫ (actSub p).ι ≫ p := by
    rw [← hQp, ← Category.assoc, hQ₁, Category.assoc]
  -- Move the envelope source to the ordered base, keeping its projection targets.
  obtain ⟨σ, σ₀, σ₁, hs⟩ := exists_coherentBlockComparison (D := D) (fun i ↦ α i ≫ (actSub p).ι ≫ p)
    β βW hb₀ hbW₀ hb₁ hbW₁ hData.2.1 hW.2.1
  choose T hT₂ hT₀ hT₁ using hs
  obtain ⟨k, hk₁, hkp⟩ := liftCoherentEndpoint (D := D) hp.categoricalFibrations coherentIso.x₁ a σ σ₁.symm
  let a' := lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ k
  have ha' : a' ≫ p = bW := by
    dsimp only [a']
    rw [Category.assoc, hkp]
    exact σ₀
  have hData' : HasProjectionData p a' bW α βW := by
    have hd := HasProjectionData.transport (D := D) hp hData ha' (k := k) rfl hk₁ T
      (fun i ↦
        (congrArg ((D ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ ·) hkp).trans
          (hT₂ i).symm)
      (fun i ↦ (hT₀ i).symm)
    have legs : (fun i ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ T i) = βW :=
      funext hT₁
    rw [legs] at hd
    exact hd
  let : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  let homotopic {f g : D ⟶ C} (K : D ⊗ coherentIso.{u} ⟶ C)
      (h₀ : lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K = f)
      (h₁ : lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ K = g) : AreHomotopic f g :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ _ _).2 ⟨K, h₀, h₁⟩
  obtain ⟨k', hk'₀, hk'₁, _⟩ := exists_verticalEquivalence hp hW hData'
  -- The source of the coCartesian fold edge is an equivalence in the operad.
  have hFold : AreHomotopic a (L ≫ e.hom ≫ (actSub p).ι) := by
    let J : SSet.Homotopy a (L ≫ e.hom ≫ (actSub p).ι) :=
      homotopyOfCylinder (B ≫ src)
        (by rw [reassoc_of% hB.ι₀_comp]; rfl)
        (by rw [reassoc_of% hB.ι₁_comp]; exact congrArg (L ≫ ·) he'.symm)
    apply areHomotopic_of_homotopy J
    intro d
    have hh := envelopeTransport_source hp E hSrc hProj _ hB d (hS d) (hSright d)
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hh
    rw [← isEquivalenceEdge_edge_iff, homEdge_yoneda]
    exact h ((FinitePointed.preimage_none_eq_iff _).2 rfl)
  refine ⟨e, he', A, L, fun i ↦ ⟨_, hH i⟩, ⟨_, hB⟩, ?_⟩
  apply HABook.OperadicComparison.activeAreHomotopic p
  change AreHomotopic W _
  exact (homotopic k' hk'₀ hk'₁).trans ((homotopic k rfl hk₁).trans hFold)


end EnvelopeTensor

section ConcatenatedCone

open ConcatenationUniqueness
open SmashPattern (ordinary Decomposition)
open FinitePointed (ρ allToOne)
open StrictConcatenation (IsConcat)
open HigherAlgebra.Monoidal.RelativeTensorFunctor (cocartesian_square_areHomotopic rightConeContraction)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)

/-- Refine the inert block transports into the transports to the individual colors. -/
private theorem exists_refinedProjectionTransports
    {C O : SSet.{u}} [O.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    {r : O ⟶ FinitePointed.nerve.{u}} {J : Type u}
    {N : FinitePointed.{u}} {M : J → FinitePointed.{u}}
    {W : O _⦋0⦌} {X : J → O _⦋0⦌}
    {colors : (i : J) → ordinary (M i) → O _⦋0⦌}
    {f : ∀ i, N ⟶ M i} {g : ∀ i, Edge W (X i)}
    (hW : r.app (op ⦋0⦌) W = ComposableArrows.mk₀ N)
    (hg : ∀ i, IsCocartesianLift r (g i) (f i))
    {e : ∀ i j, Edge (X i) (colors i j)}
    (he : ∀ i j, IsCocartesianLift r (e i j) (ρ (M i) j))
    (β : (Σ i : J, ordinary (M i)) ≃ ordinary N)
    (hf : ∀ s, (f s.1).toFun (some (β s)) = some s.2)
    (hi : ∀ i, FinitePointed.IsInert (f i))
    {P : ∀ i, strictFiber q W ⟶ strictFiber q (X i)}
    (hP : ∀ i, ∃ H, IsEdgeTransport q (g i) (P i) H)
    {R : ∀ i j, strictFiber q (X i) ⟶ strictFiber q (colors i j)}
    (hR : ∀ i j, ∃ H, IsEdgeTransport q (e i j) (R i j) H) :
    let T (j : ordinary N) := colors (β.symm j).1 (β.symm j).2
    ∃ es : ∀ j, Edge W (T j), IsDirectSum r T W es ∧
      ∀ j, ∃ H, IsEdgeTransport q (es j) (P (β.symm j).1 ≫ R (β.symm j).1 (β.symm j).2) H := by
  intro T
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 inferInstance
  choose es htriangle using fun j : ordinary N ↦
    exists_compStruct (g (β.symm j).1) (e (β.symm j).1 (β.symm j).2)
  refine ⟨es, ⟨hW, fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · refine ⟨?_, (isCocartesianEdge_iff_of_compStruct (htriangle j).some
      (hg (β.symm j).1).2).1 (he (β.symm j).1 (β.symm j).2).2⟩
    have key := hf (β.symm j)
    rw [Equiv.apply_symm_apply] at key
    have hh := (hg (β.symm j).1).1.comp (htriangle j).some (he (β.symm j).1 (β.symm j).2).1
    simpa only [comp_ρ_eq (hi (β.symm j).1) key] using hh
  · obtain ⟨H, hH⟩ := hP (β.symm j).1
    obtain ⟨L, hL⟩ := hR (β.symm j).1 (β.symm j).2
    exact hH.exists_comp (htriangle j).some hL

private theorem unaryProjection_edgeOver_id
    {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {X : O _⦋0⦌}
    {N : FinitePointed.{u}} (hN : N = FinitePointed.obj 1)
    (hX : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ N) (j : ordinary N) :
    EdgeOver r (Edge.id X) (ρ N j) := by
  subst N
  have key : ρ (FinitePointed.obj 1) j = 𝟙 (FinitePointed.obj 1) := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      have hij : i = j := Subsingleton.elim _ _
      change (if some i = some j then some ⟨0⟩ else none) = some i
      rw [ite_eq_left (congrArg some hij)]
      exact congrArg some (Subsingleton.elim _ _)
  rw [key]
  exact EdgeOver.id hX

set_option backward.isDefEq.respectTransparency false in
/-- The first unary block carries the moving cone. Every color in the second
block receives the transport of its constant cone. -/
private theorem isColimitDiagram_pushforward_of_twoBlocks
    {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hc : IsInfinityOperad (q ≫ r))
    {D Z : O _⦋0⦌} {X : Fin 2 → O _⦋0⦌} {N : FinitePointed.{u}} {M : Fin 2 → FinitePointed.{u}}
    (hD : r.app (op ⦋0⦌) D = ComposableArrows.mk₀ N)
    (hX₀ : r.app (op ⦋0⦌) (X 0) = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {f : ∀ i, N ⟶ M i} {g : ∀ i, Edge D (X i)}
    (hblocks : Decomposition (fun i : ULift.{u} (Fin 2) ↦ f i.down))
    (hg : ∀ i, IsCocartesianLift r (g i) (f i))
    {P : ∀ i, strictFiber q D ⟶ strictFiber q (X i)}
    (hP : ∀ i, ∃ H, IsEdgeTransport q (g i) (P i) H)
    {d : simplicialRightCone K ⟶ strictFiber q (X 0)} (hd : IsColimitDiagram d)
    {v : (strictFiber q (X 1)) _⦋0⦌} {b : simplicialRightCone K ⟶ strictFiber q D}
    (hb₀ : AreHomotopic (b ≫ P 0) d) (hb₁ : AreHomotopic (b ≫ P 1) (SSet.const v))
    (hZ : r.app (op ⦋0⦌) Z = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {m : Edge D Z} (hm : ∃ (A B : FinitePointed.{u}) (f : A ⟶ B),
      SSet.yonedaEquiv.symm m.edge ≫ r = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none})
    {mBang : strictFiber q D ⟶ strictFiber q Z}
    (hBang : ∃ H, IsEdgeTransport q m mBang H)
    (hcompat : ∀ (T : ordinary N → O _⦋0⦌) (e : ∀ j, Edge D (T j)),
      (∀ j, r.app (op ⦋0⦌) (T j) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
      IsDirectSum r T D e → EdgeOver r m (allToOne N) →
      ∀ (G : (∏ᶜ fun j ↦ strictFiber q (T j)) ⟶ strictFiber q Z), IsTensorFunctor q e m G →
        ∀ (i : ordinary N) (s : strictFiber q (T i) ⟶ ∏ᶜ fun j ↦ strictFiber q (T j)),
          s ≫ Pi.π _ i = 𝟙 _ → (∀ j, j ≠ i → ∃ c, s ≫ Pi.π _ j = SSet.const c) →
          ∀ a : simplicialRightCone K ⟶ strictFiber q (T i),
            IsColimitDiagram a → IsColimitDiagram (a ≫ s ≫ G)) :
    IsColimitDiagram (b ≫ mBang) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 inferInstance
  let : ∀ Y : O _⦋0⦌, (strictFiber q Y).Quasicategory := fun Y ↦ quasicategory_strictFiber Y
  obtain ⟨β, hβ⟩ := hblocks.2
  have hX₀' := (hg 0).1.target
  have hM₀ : M 0 = FinitePointed.obj 1 := congrArg
    (fun z : FinitePointed.nerve.{u} _⦋0⦌ ↦ z.obj 0) (hX₀'.symm.trans hX₀)
  choose Y E hE using fun (i : Fin 2) (j : ordinary (M i)) ↦
    hr.1 (M i) (FinitePointed.obj 1) (ρ (M i) j) (FinitePointed.isInert_ρ _ _) (X i) (hg i).1.target
  let colors (i : ULift.{u} (Fin 2)) (j : ordinary (M i.down)) :=
    if i.down = 0 then X i.down else Y i.down j
  let e (i : ULift.{u} (Fin 2)) (j : ordinary (M i.down)) : Edge (X i.down) (colors i j) :=
    if h : i.down = 0 then
      Edge.mk (Edge.id (X i.down)).edge (Edge.id (X i.down)).src_eq
        ((Edge.id (X i.down)).tgt_eq.trans (ite_eq_left h).symm)
    else
      Edge.mk (E i.down j).edge (E i.down j).src_eq ((E i.down j).tgt_eq.trans (ite_eq_right h).symm)
  have hcolor (i : ULift.{u} (Fin 2)) (j : ordinary (M i.down)) :
      r.app (op ⦋0⦌) (colors i j) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    dsimp only [colors]
    split_ifs with h
    · rw [h]; exact hX₀
    · exact (hE _ j).1.target
  have he (i : ULift.{u} (Fin 2)) (j : ordinary (M i.down)) :
      IsCocartesianLift r (e i j) (ρ (M i.down) j) := by
    by_cases h : i.down = 0
    · have hM : M i.down = FinitePointed.obj 1 := (congrArg M h).trans hM₀
      have heq : (e i j).edge = (Edge.id (X i.down)).edge := by
        simp only [e, dite_eq_left h]
        rfl
      refine ⟨?_, ?_⟩
      · change r.app (op ⦋1⦌) (e i j).edge = _
        rw [heq]
        exact unaryProjection_edgeOver_id hM (hg i.down).1.target j
      · rw [heq, yonedaEquiv_symm_id_edge]
        exact isCocartesianEdge_const_of_fibration _
    · have heq : (e i j).edge = (E i.down j).edge := by
        simp only [e, dite_eq_right h]
        rfl
      refine ⟨?_, ?_⟩
      · change r.app (op ⦋1⦌) (e i j).edge = _
        rw [heq]
        exact (hE i.down j).1
      · rw [heq]
        exact (hE i.down j).2
  choose R H hR using fun i j ↦ exists_isEdgeTransport hq (e i j)
  obtain ⟨es, hsum, htrans⟩ := exists_refinedProjectionTransports hD (fun i ↦ hg i.down)
    he β hβ hblocks.1 (fun i ↦ hP i.down) (fun i j ↦ ⟨H i j, hR i j⟩)
  obtain ⟨l, hl⟩ := exists_edgeOver m hD hZ
  have hedge := (symm_edge_comp_eq_nerveEdge_iff m l).2 hl
  rw [hedge] at hm
  have hlact := (HigherAlgebra.FactorizationSystems.exists_nerveEdge_iff
    (W := fun (A B : FinitePointed.{u}) (g : A ⟶ B) ↦ g.toFun ⁻¹' {none} = {none})).1 hm
  have hfold := hl.trans (congrArg ComposableArrows.mk₁ ((FinitePointed.preimage_none_eq_iff l).1 hlact))
  let j₀ : ordinary (M 0) := Equiv.cast (congrArg ordinary hM₀.symm) ⟨0⟩
  let i₀ := β ⟨⟨0⟩, j₀⟩
  have hi₀ : β.symm i₀ = ⟨⟨0⟩, j₀⟩ := β.symm_apply_apply _
  -- Transport along the first unary refinement is the identity, including its fiber.
  have first (j : ordinary (M 0)) :
      AreHomotopic (b ≫ P 0 ≫ R ⟨0⟩ j) (d ≫ R ⟨0⟩ j) := by
    simpa only [Category.assoc] using hb₀.comp_right (R ⟨0⟩ j)
  have rest (i : ULift.{u} (Fin 2)) (j : ordinary (M i.down)) (hi : i.down ≠ 0) :
      ∃ v', AreHomotopic (b ≫ P i.down ≫ R i j) (SSet.const v') := by
    have hi' : i.down = 1 := by
      rcases Fin.eq_zero_or_eq_succ i.down with hz | ⟨k, hk⟩
      · exact (hi hz).elim
      · have hk₀ : k = 0 := Subsingleton.elim _ _
        exact hk.trans (congrArg Fin.succ hk₀)
    have hcast (k : Fin 2) (hk : k = 1) :
        ∃ v', AreHomotopic (b ≫ P k) (SSet.const v') := by
      subst k
      exact ⟨v, hb₁⟩
    obtain ⟨v', hv'⟩ := hcast i.down hi'
    exact ⟨(R i j).app (op ⦋0⦌) v', by simpa only [Category.assoc, SSet.const_comp] using hv'.comp_right (R i j)⟩
  let T (j : ordinary N) := colors (β.symm j).1 (β.symm j).2
  let Q (j : ordinary N) := P (β.symm j).1.down ≫ R (β.symm j).1 (β.symm j).2
  have hfirst : ∃ a : simplicialRightCone K ⟶ strictFiber q (T i₀),
      IsColimitDiagram a ∧ AreHomotopic (b ≫ Q i₀) a := by
    change ∃ a : simplicialRightCone K ⟶ strictFiber q (colors (β.symm i₀).1 (β.symm i₀).2),
      IsColimitDiagram a ∧ AreHomotopic (b ≫ P (β.symm i₀).1.down ≫ R (β.symm i₀).1 (β.symm i₀).2) a
    rw [hi₀]
    have hE : e ⟨0⟩ j₀ = Edge.id (X 0) := by
      apply Edge.ext
      rfl
    have hcol : IsColimitDiagram (d ≫ R ⟨0⟩ j₀) := by
      have hR₀ : IsEdgeTransport q (Edge.id (X 0)) (R ⟨0⟩ j₀) (H ⟨0⟩ j₀) :=
        hE ▸ hR ⟨0⟩ j₀
      have hhom := hR₀.areHomotopic hq (isEdgeTransport_id q (X 0))
      exact (isColimitDiagram_iff_of_areHomotopic (by
        simpa only [Category.comp_id] using hhom.comp_left d)).2 hd
    exact ⟨_, hcol, first j₀⟩
  have hrest (j : ordinary N) (hj : j ≠ i₀) :
      ∃ v' : (strictFiber q (T j)) _⦋0⦌, AreHomotopic (b ≫ Q j) (SSet.const v') := by
    apply rest
    intro hi
    apply hj
    apply β.symm.injective
    rw [hi₀]
    have unique (s : Σ i : ULift.{u} (Fin 2), ordinary (M i.down)) (hs : s.1.down = 0) :
        s = ⟨⟨0⟩, j₀⟩ := by
      obtain ⟨⟨k⟩, t⟩ := s
      change k = 0 at hs
      subst k
      have ht : t = j₀ := by
        let e₀ := Equiv.cast (congrArg ordinary hM₀)
        exact e₀.injective (Subsingleton.elim _ _)
      exact congrArg (fun z ↦ Sigma.mk (⟨0⟩ : ULift.{u} (Fin 2)) z) ht
    exact unique (β.symm j) hi
  choose values hvalues using hrest
  obtain ⟨a, ha, hha⟩ := hfirst
  exact isColimitDiagram_pushforward_of_one_variable hr hq hc hsum hBang
    (hcompat T es (fun j ↦ hcolor _ _) hsum hfold) htrans i₀ values ha b hha hvalues

/-- A componentwise coCartesian cylinder between two cones in strict fibers
compares the target cone to transport of the source along the apex component. -/
private theorem areHomotopic_transportCone_atApex
    {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory] {q : C ⟶ O}
    (hq : IsCocartesianFibration q) {S T : O _⦋0⦌}
    {c d : simplicialRightCone K ⟶ C}
    {b : simplicialRightCone K ⟶ strictFiber q S}
    {d' : simplicialRightCone K ⟶ strictFiber q T}
    (hb : b ≫ pullback.fst _ _ = c) (hd' : d' ≫ pullback.fst _ _ = d)
    (hc : c ≫ q = SSet.const S) (hd : d ≫ q = SSet.const T)
    (A : SSet.Homotopy c d)
    (hA : ∀ x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge A x).edge))
    {g : Edge S T} (hg : ((homEdge A (simplicialRightConeVertex K)).map q).edge = g.edge)
    {F H} (hF : IsEdgeTransport q g F H) : AreHomotopic (b ≫ F) d' := by
  have hconst (v : O _⦋0⦌) (x : (simplicialRightCone K) _⦋0⦌) :
      (SSet.const v : simplicialRightCone K ⟶ O).app (op ⦋0⦌) x = v := by
    have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm x) v)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  have hS : S = (c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K) := by rw [hc, hconst]
  have hT : T = (d ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K) := by rw [hd, hconst]
  subst S
  subst T
  obtain rfl : (homEdge A (simplicialRightConeVertex K)).map q = g := Edge.ext hg
  let Hc : SSet.Homotopy c (b ≫ pullback.fst _ _) :=
    homotopyOfCylinder (CartesianMonoidalCategory.fst _ Δ[1] ≫ c) (by rw [ι₀_fst_assoc])
      (by rw [ι₁_fst_assoc]; exact hb.symm)
  let Hd : SSet.Homotopy d (d' ≫ pullback.fst _ _) :=
    homotopyOfCylinder (CartesianMonoidalCategory.fst _ Δ[1] ≫ d) (by rw [ι₀_fst_assoc])
      (by rw [ι₁_fst_assoc]; exact hd'.symm)
  have hs : Hc.h ≫ q = rightConeContraction K ≫ c ≫ q := by
    change (CartesianMonoidalCategory.fst _ _ ≫ c) ≫ q = _
    rw [Category.assoc]
    exact (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hc).trans
      ((SSet.comp_const _ _).trans
        ((SSet.comp_const _ _).symm.trans (congrArg (rightConeContraction K ≫ ·) hc.symm)))
  have ht : Hd.h ≫ q = rightConeContraction K ≫ d ≫ q := by
    change (CartesianMonoidalCategory.fst _ _ ≫ d) ≫ q = _
    rw [Category.assoc]
    exact (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hd).trans
      ((SSet.comp_const _ _).trans
        ((SSet.comp_const _ _).symm.trans (congrArg (rightConeContraction K ≫ ·) hd.symm)))
  have hco {f k : simplicialRightCone K ⟶ C} (L : SSet.Homotopy f k)
      (hL : L.h = CartesianMonoidalCategory.fst _ _ ≫ f) (x : (simplicialRightCone K) _⦋0⦌) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge L x).edge) := by
    let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
    rw [homEdge_yoneda, hL, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact isCocartesianEdge_const_of_fibration _
  exact cocartesian_square_areHomotopic hq A hA Hc hs (hco Hc rfl) Hd ht (hco Hd rfl) hF

private theorem strictFiber_fst_comp_eq_const {C O : SSet.{u}} (q : C ⟶ O) (X : O _⦋0⦌) :
    pullback.fst q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ q = SSet.const X :=
  pullback.condition.trans (SSet.comp_const _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the two block cylinders to the cone. Its inert base projections are
the images of the actual apex components. -/
private theorem exists_coneBlockTransports
    {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : HasInertLifts r) (hq : IsCocartesianFibration q)
    {D : O _⦋0⦌} {X : Fin 2 → O _⦋0⦌}
    (b : simplicialRightCone K ⟶ strictFiber q D)
    (d : ∀ i, simplicialRightCone K ⟶ strictFiber q (X i))
    {W : simplicialRightCone K ⟶ C} {base : simplicialRightCone K ⟶ FinitePointed.nerve.{u}}
    {a : Fin 2 → (simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u}))}
    {β : Fin 2 → (simplicialRightCone K ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData (q ≫ r) W base a β)
    (hb : b ≫ pullback.fst _ _ = W)
    (hd : ∀ i, d i ≫ pullback.fst _ _ = a i ≫ (actSub (q ≫ r)).ι) :
    ∃ (N : FinitePointed.{u}) (M : Fin 2 → FinitePointed.{u}) (f : ∀ i, N ⟶ M i),
      r.app (op ⦋0⦌) D = ComposableArrows.mk₀ N ∧
      Decomposition (fun i : ULift.{u} (Fin 2) ↦ f i.down) ∧
      ∃ (g : ∀ i, Edge D (X i)) (P : ∀ i, strictFiber q D ⟶ strictFiber q (X i)),
        (∀ i, IsCocartesianLift r (g i) (f i)) ∧
        (∀ i, ∃ H, IsEdgeTransport q (g i) (P i) H) ∧
        ∀ i, AreHomotopic (b ≫ P i) (d i) := by
  let apex := simplicialRightConeVertex K
  obtain ⟨N, M, f, hbase, hblocks, hproj⟩ := h.2.1 apex
  choose H h₀ h₁ hp hco using h.2.2
  let A (i : Fin 2) : SSet.Homotopy W (a i ≫ (actSub (q ≫ r)).ι) :=
    homotopyOfCylinder (H i) (h₀ i) (h₁ i)
  have hW : W ≫ q = SSet.const D := by
    rw [← hb, Category.assoc, strictFiber_fst_comp_eq_const, SSet.comp_const]
  have ha (i) : (a i ≫ (actSub (q ≫ r)).ι) ≫ q = SSet.const (X i) := by
    rw [← hd i, Category.assoc, strictFiber_fst_comp_eq_const, SSet.comp_const]
  have hconst (Y : O _⦋0⦌) :
      (SSet.const Y : simplicialRightCone K ⟶ O).app (op ⦋0⦌) apex = Y := by
    have key := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm apex) Y)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at key
  have hsrc : q.app (op ⦋0⦌) (W.app (op ⦋0⦌) apex) = D :=
    (ConcreteCategory.congr_hom (congr_app hW (op ⦋0⦌)) apex).trans (hconst _)
  have htgt (i) : q.app (op ⦋0⦌) ((a i ≫ (actSub (q ≫ r)).ι).app (op ⦋0⦌) apex) = X i :=
    (ConcreteCategory.congr_hom (congr_app (ha i) (op ⦋0⦌)) apex).trans (hconst _)
  let g (i : Fin 2) : Edge D (X i) :=
    let α := (homEdge (A i) apex).map q
    Edge.mk α.edge (α.src_eq.trans hsrc) (α.tgt_eq.trans (htgt i))
  have hmap (i) : ((homEdge (A i) apex).map q).edge = (g i).edge := rfl
  have hLift (i) : IsCocartesianLift (q ≫ r) (homEdge (A i) apex) (f i) := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ?_⟩
    · rw [homEdge_yoneda]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hp i)).trans (hproj i))
    · rw [homEdge_yoneda]
      exact hco i apex
  have hg (i) : IsCocartesianLift r (g i) (f i) := hr.isCocartesianLift_map hq (hblocks.1 ⟨i⟩) (hLift i) |>.1
  have hCoc (i) (x : (simplicialRightCone K) _⦋0⦌) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge (A i) x).edge) := by
    obtain ⟨N', M', f', _, hblocks', hproj'⟩ := h.2.1 x
    have hLift' : IsCocartesianLift (q ≫ r) (homEdge (A i) x) (f' i) := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ?_⟩
      · rw [homEdge_yoneda]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hp i)).trans (hproj' i))
      · rw [homEdge_yoneda]
        exact hco i x
    exact (hr.isCocartesianLift_map hq (hblocks'.1 ⟨i⟩) hLift').2
  choose P L hL using fun i ↦ exists_isEdgeTransport hq (g i)
  have hD : r.app (op ⦋0⦌) D = ComposableArrows.mk₀ N := by
    exact (congrArg (r.app (op ⦋0⦌)) hsrc.symm).trans
      ((ConcreteCategory.congr_hom (congr_app h.1 (op ⦋0⦌)) apex).trans hbase)
  exact ⟨N, M, f, hD, hblocks, g, P, hg, fun i ↦ ⟨L i, hL i⟩,
    fun i ↦ areHomotopic_transportCone_atApex hq hb (hd i) hW (ha i) (A i) (hCoc i) (hmap i) (hL i)⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact concatenated cone in the fiber criterion preserves colimits after
an active pushforward to a color. -/
private theorem isColimitDiagram_pushforward_of_concat
    {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r)
    (hq : IsCocartesianFibration q) (hc : IsInfinityOperad (q ≫ r))
    {F : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶
      (actSub (q ≫ r) : SSet.{u})}
    (hF : IsConcat 2 (q ≫ r) (OrderedBinary.finTwoToPair _ ≫ F))
    {X D Z : O _⦋0⦌} (hX : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {d : simplicialRightCone K ⟶ strictFiber q X}
    {a : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})}
    (ha : d ≫ pullback.fst _ _ = a ≫ (actSub (q ≫ r)).ι)
    (hd : IsColimitDiagram d) (y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌)
    {b : simplicialRightCone K ⟶ strictFiber q D}
    (hb : b ≫ pullback.fst _ _ = CartesianMonoidalCategory.lift a (SSet.const y) ≫ F ≫ (actSub (q ≫ r)).ι)
    (hZ : r.app (op ⦋0⦌) Z = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {m : Edge D Z} (hm : ∃ (A B : FinitePointed.{u}) (f : A ⟶ B),
      SSet.yonedaEquiv.symm m.edge ≫ r = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none})
    {mBang : strictFiber q D ⟶ strictFiber q Z}
    (hBang : ∃ H, IsEdgeTransport q m mBang H)
    (hcompat : ∀ (N : FinitePointed.{u}) (T : ordinary N → O _⦋0⦌) (e : ∀ j, Edge D (T j)),
      (∀ j, r.app (op ⦋0⦌) (T j) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
      IsDirectSum r T D e → EdgeOver r m (allToOne N) →
      ∀ (G : (∏ᶜ fun j ↦ strictFiber q (T j)) ⟶ strictFiber q Z), IsTensorFunctor q e m G →
        ∀ (i : ordinary N) (s : strictFiber q (T i) ⟶ ∏ᶜ fun j ↦ strictFiber q (T j)),
          s ≫ Pi.π _ i = 𝟙 _ → (∀ j, j ≠ i → ∃ c, s ≫ Pi.π _ j = SSet.const c) →
          ∀ a : simplicialRightCone K ⟶ strictFiber q (T i),
            IsColimitDiagram a → IsColimitDiagram (a ≫ s ≫ G)) :
    IsColimitDiagram (b ≫ mBang) := by
  let J := simplicialRightCone K
  let Y := q.app (op ⦋0⦌) y.val
  let YX : Fin 2 → O _⦋0⦌ := ![X, Y]
  let α : Fin 2 → (J ⟶ (actSub (q ≫ r) : SSet.{u})) := ![a, SSet.const y]
  let W := CartesianMonoidalCategory.lift a (SSet.const y) ≫ F ≫ (actSub (q ≫ r)).ι
  let A₂ := Pi.lift α
  have hPair : A₂ ≫ OrderedBinary.finTwoToPair _ = CartesianMonoidalCategory.lift a (SSet.const y) := by
    rw [OrderedBinary.finTwoToPair, CartesianMonoidalCategory.comp_lift, Pi.lift_comp_π, Pi.lift_comp_π]
    rfl
  let y' : (Δ[0] : SSet.{u}) ⟶ strictFiber q Y :=
    pullback.lift (SSet.yonedaEquiv.symm y.val) (𝟙 _) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, Category.id_comp])
  let v := SSet.yonedaEquiv y'
  have hv : (SSet.const v : J ⟶ strictFiber q Y) ≫ pullback.fst _ _ =
      (SSet.const y : J ⟶ (actSub (q ≫ r) : SSet.{u})) ≫ (actSub (q ≫ r)).ι := by
    rw [SSet.const_comp, SSet.const_comp]
    apply congrArg (fun z ↦ (SSet.const z : J ⟶ C))
    change (pullback.fst q (SSet.const Y)).app (op ⦋0⦌) (SSet.yonedaEquiv y') = y.val
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)
  let ds (i : Fin 2) : J ⟶ strictFiber q (YX i) := Fin.cases (motive := fun i ↦
    J ⟶ strictFiber q (YX i)) d (fun i ↦ Fin.cases (motive := fun i ↦ J ⟶ strictFiber q (YX i.succ))
      (SSet.const v) (fun k ↦ Fin.elim0 k) i) i
  have hds (i) : ds i ≫ pullback.fst _ _ = α i ≫ (actSub (q ≫ r)).ι := by
    fin_cases i
    · exact ha
    · exact hv
  have hData := precompProjectionData A₂ (concatProjectionData hF)
  have hW : A₂ ≫ ((OrderedBinary.finTwoToPair _ ≫ F) ≫ (actSub (q ≫ r)).ι) = W := by
    calc
      _ = (A₂ ≫ OrderedBinary.finTwoToPair _) ≫ F ≫ (actSub (q ≫ r)).ι := by simp only [Category.assoc]
      _ = _ := congrArg (· ≫ F ≫ (actSub (q ≫ r)).ι) hPair
  have heq : (fun i ↦ A₂ ≫ Pi.π _ i) = α := funext (fun i ↦ Pi.lift_comp_π _ i)
  rw [hW, heq] at hData
  obtain ⟨N, M, f, hD, hblocks, g, P, hg, hP, hds'⟩ :=
    exists_coneBlockTransports hr.1 hq b ds hData hb hds
  exact isColimitDiagram_pushforward_of_twoBlocks hr hq hc hD hX hblocks hg hP hd (hds' 0) (hds' 1)
    hZ hm hBang (hcompat N)

end ConcatenatedCone

private theorem range_le_activeSub_of_const
    {A C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {f : A ⟶ C} {M : FinitePointed.{u}} (h : f ≫ p = SSet.const (ComposableArrows.mk₀ M)) :
    Subcomplex.range f ≤ actSub p := by
  rintro n _ ⟨s, rfl⟩ a
  have hn : SSet.yonedaEquiv.symm (C.map a.op (f.app n s)) =
      SSet.yonedaEquiv.symm (A.map a.op s) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply f a.op s).symm
  refine ⟨M, M, 𝟙 M, ?_, rfl⟩
  rw [hn, Category.assoc, h]
  refine (SSet.comp_const _ _).trans ?_
  change SSet.const (ComposableArrows.mk₀ M) = SSet.yonedaEquiv.symm (nerve.edgeMk (𝟙 M)).edge
  rw [nerve.edgeMk_id]
  exact (yonedaEquiv_symm_id_edge (X := FinitePointed.nerve.{u}) (nerveEquiv.symm M)).symm

private noncomputable def strictFiberToActive
    {C O : SSet.{u}} (q : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{u}) (X : O _⦋0⦌) :
    strictFiber q X ⟶ (actSub (q ≫ r) : SSet.{u}) :=
  Subcomplex.lift (pullback.fst q (SSet.const X)) (by
    apply range_le_activeSub_of_const (M := (r.app (op ⦋0⦌) X).obj 0)
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

private theorem vertex_mem_activeSub {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (x : C _⦋0⦌) : x ∈ (actSub p).obj (op ⦋0⦌) := by
  have h : (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ C) ≫ p =
      SSet.const (ComposableArrows.mk₀ ((p.app (op ⦋0⦌) x).obj 0)) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  apply (range_le_activeSub_of_const h) (op ⦋0⦌)
  refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
  rw [SSet.yonedaEquiv_symm_zero]
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
  exact ConcreteCategory.congr_hom (C.map_id _) x

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A colimit in the unary apex fiber extends the given diagram over the
prescribed active cone. Its operadic colimit property is preserved by the
coCartesian cylinder. -/
public theorem operadicColimitLiftPrescribedCone : HASpec.OperadicColimitLiftPrescribedCone.{u} := by
  unfold HASpec.OperadicColimitLiftPrescribedCone
  intro inert active ρ β isInfinityOperad activeEdge isOperadCocartesianFibration vertex
    one fiber inc isSum induced isTensor admitsColimits preservesColimits preservesColimitsInEach
    _activePart actMap ActFin isOplus isWeakOperadicColimit isOperadicColimit
    K O C hO hC r q hr hq hcompat qAct p p₀ hp hx
  have hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q := Subcomplex.lift_ι _ _
  -- Choose the terminal colimit in the original unary fiber.
  let X := (p₀.app (op ⦋0⦌) (simplicialRightConeVertex K)).val
  let a := simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ p₀ ≫ (actSub r).ι
  have ea : a = SSet.const X := by
    rw [← SSet.yonedaEquiv_symm_zero]
    apply (Equiv.eq_symm_apply _).2
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ p₀ ≫ (actSub r).ι) = X
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    rfl
  let e := pullback.congrHom (f₁ := q) rfl ea
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1).1
  let : (pullback q a).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q a)
  let : (fiber q X).Quasicategory := quasicategory_strictFiber X
  have col : ∀ d : K ⟶ pullback q a, ∃ c : simplicialRightCone K ⟶ pullback q a,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
    intro d
    obtain ⟨c, hc, hcc⟩ := hcompat.1 X hx (d ≫ e.hom)
    refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c).2 hcc⟩
    rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨c, T, hcc, ht₁, ht₀, htp, hta, hco⟩ :=
    exists_prescribedActiveConeCylinder r q hq.1 qAct hqAct p p₀ hp.symm col
  let cX := c ≫ e.hom
  have hcX : IsColimitDiagram cX := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) c).2 hcc
  have he : e.hom ≫ pullback.fst q (SSet.const X) = pullback.fst q a :=
    by simp only [e, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  let cAct := cX ≫ strictFiberToActive q r X
  have hcAct : cAct ≫ (actSub (q ≫ r)).ι = cX ≫ pullback.fst _ _ := by
    have h : strictFiberToActive q r X ≫ (StrictConcatenation.actSub (q ≫ r)).ι =
        pullback.fst q (SSet.const X) := Subcomplex.lift_ι _ _
    exact (Category.assoc _ _ _).trans (congrArg (cX ≫ ·) h)
  have ht₁' : leftCylinderEndpoint 1 (simplicialRightCone K) ≫ T = cAct := by
    apply (cancel_mono (actSub (q ≫ r)).ι).1
    rw [Category.assoc, hcAct]
    exact ht₁.trans ((congrArg (c ≫ ·) he.symm).trans (Category.assoc _ _ _).symm)
  have hApex : IsEquivalenceEdge
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (simplicialRightConeVertex K)) ≫
        T ≫ (actSub (q ≫ r)).ι ≫ q) := by
    have htip : (SSet.const (simplicialRightConeVertex K) :
        (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ simplicialRightConePoint.app K := by
      have hpoint : (SSet.const (simplicialRightConeVertex K) :
          (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) = simplicialRightConePoint.app K := by
        rw [← SSet.yonedaEquiv_symm_zero, simplicialRightConeVertex, Equiv.symm_apply_apply]
      rw [← hpoint, SSet.comp_const]
    rw [htip, ← CartesianMonoidalCategory.lift_whiskerLeft_assoc]
    change IsEquivalenceEdge
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ T ≫
        (StrictConcatenation.actSub (q ≫ r)).ι ≫ q)
    rw [reassoc_of% hta, CartesianMonoidalCategory.lift_snd_assoc]
    simp only [SSet.const_comp]
    exact isEquivalenceEdge_const _
  -- Apply the fiber criterion to the terminal end of the cylinder.
  have hcriterion := operadicColimitFiberCriterion O C r q hr hq
  obtain ⟨G, F, hG, hF, hFG⟩ := hcriterion.1
  have hstrict : StrictConcatenation.IsConcat 2 (q ≫ r) (OrderedBinary.finTwoToPair _ ≫ F) := by
    apply OrderedBinary.strictFinTwo_of_ordered (q ≫ r) _ _ OrderedBinary.orderedConcatNerve
      OrderedBinary.orderedProjNerve
    · rw [← OrderedComparison.orderedBaseLiteral.1]
      exact hF.1
    · intro i
      rw [← OrderedComparison.orderedBaseLiteral.2 i]
      fin_cases i
      · exact hF.2.1
      · exact hF.2.2
  have hEnd := (hcriterion.2 G F hG hF hFG X K cX).2 (by
    intro Ybar Z hz W oplusY m hm mBang hBang
    let y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌ := ⟨Ybar, vertex_mem_activeSub _ _⟩
    have hb : (cX ≫ oplusY) ≫ pullback.fst _ _ =
        CartesianMonoidalCategory.lift cAct (SSet.const y) ≫ F ≫ (actSub (q ≫ r)).ι := by
      rw [Category.assoc, pullback.lift_fst]
      change cAct ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫ F ≫ (actSub (q ≫ r)).ι = _
      have hPair :
          cAct ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) =
            CartesianMonoidalCategory.lift cAct (SSet.const y) := by
        rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F ≫ (actSub (q ≫ r)).ι) hPair)
    rw [← Category.assoc]
    refine isColimitDiagram_pushforward_of_concat hr hq.1 hq.2 hstrict hx hcAct.symm hcX y hb
      hz hm ?_ (fun N U g hU hsum hfold B hB ↦ ?_)
    · obtain ⟨H, h₀, h₁, hq, hco⟩ := hBang
      exact ⟨H, h₀, h₁, hq, hco⟩
    · obtain ⟨P, L, hP, hL, hPL⟩ := hB
      have pack {S S'} {m : Edge S S'} {F : strictFiber q S ⟶ strictFiber q S'} :
          (∃ H, IsEdgeTransport q m F H) → induced q m F := by
        rintro ⟨H, h₀, h₁, hq, hco⟩
        exact ⟨H, h₀, h₁, hq, hco⟩
      exact hcompat.2 N U W Z g m hU hz hsum hfold B ⟨P, L, fun j ↦ pack (hP j), pack hL, hPL⟩)
  -- Transfer the operadic colimit back along the prescribed cylinder.
  have hinert : HasInertLifts r := hr.1
  have hfibration := hinert.isOperadFibration_of_isCocartesianFibration hq.1
  have hInvariant := (operadicColimitCocartesianInvariance O C r q hr hq.2 hfibration K T hco hApex).2 hq.1
  let d := leftCylinderEndpoint 0 (simplicialRightCone K) ≫ T
  have hOrdered := hInvariant.2 (by
    erw [show CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ T = cAct from ht₁']
    exact hEnd)
  have everyF := ((operadicColimitDiagram.2 O C r q hr hq.2 hfibration K d).1).1 hOrdered F hF
  -- The same ordered functor witnesses the envelope tensor and weak tests.
  refine ⟨d, htp, ht₀, F, ?_, fun z ↦ ?_⟩
  · obtain ⟨e, he, P, L, hP, hL, h⟩ := orderedConcatenation_isEnvelopeTensor hq.2 hstrict
    refine ⟨e, he, P, L, ?_, ?_, h⟩
    · intro i
      obtain ⟨H, h₀, h₁, hq, hco⟩ := hP i
      exact ⟨H, h₀, h₁, hq, hco⟩
    · obtain ⟨H, h₀, h₁, hq, hco⟩ := hL
      exact ⟨H, h₀, h₁, hq, hco⟩
  · let d' := d ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ F
    -- Use the raw base maps for the unary inclusions.
    let v' : strictFiber (q ≫ r) unaryArity ⟶ (actSub (q ≫ r) : SSet.{u}) :=
      Subcomplex.lift (pullback.fst _ _) (range_le_activeSub_of_const (pullback.condition.trans (SSet.comp_const _ _)))
    let w' : strictFiber r unaryArity ⟶ (actSub r : SSet.{u}) :=
      Subcomplex.lift (pullback.fst _ _) (range_le_activeSub_of_const (pullback.condition.trans (SSet.comp_const _ _)))
    let m : strictFiber (q ≫ r) unaryArity ⟶ strictFiber r unaryArity :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
    have hm : m ≫ w' = v' ≫ qAct := by
      apply (cancel_mono (actSub r).ι).1
      rw [Category.assoc, Category.assoc, hqAct, ← Category.assoc v']
      change m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
      exact pullback.lift_fst _ _ _
    apply (envelopeWeak_iff_restrictedComparison
      (simplicialRightConeDiagram.app K) d' qAct v' (Subcomplex.lift_ι _ _)).2
    exact (ActiveFiberComparison.trivialKanFibrations_targets_iff m hm (simplicialRightConeDiagram.app K) d').1 (everyF z)


end HABook
