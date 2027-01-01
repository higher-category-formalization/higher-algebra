module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Operad.PointedSmashEquivalence
public import HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatRecognition
import HigherAlgebra.Quasicategory.FiberFullSubcategory
import HigherToposTheory.Chapter5.AdjointFunctorCategories.FixedSourceIdentity
import all HigherToposTheory.Chapter5.StronglySaturatedPresentability
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import all HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import HigherToposTheory.Chapter2.FibrationClasses
import all HigherAlgebra.Module.PushforwardRestriction
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter4.RightAnodynePushoutGluing
import LeanFormalizations.Quasicategories.CategoricalGluing
public import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherToposTheory.Chapter7.CellLikePullback.FunctorToposAlgebraicProduct
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import all HigherAlgebra.Operad.ActiveFiberComparison
import HigherAlgebra.Operad.BifunctorEdges
import all HigherAlgebra.Operad.SemiInert
import HigherAlgebra.Quasicategory.MappingSpaceComponents
public import HigherAlgebra.Module.NullArrowRestriction
import all HigherAlgebra.Operad.InertFactorizations
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.SmashPattern
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.ArrowCocartesianEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import all HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.EquivalenceCylinderExtension
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Modules over a trivial algebra

The semi-inert lifting argument starts by separating an inert projection
from an active semi-inert operation.
-/

public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits Opposite SSet
open CartesianMonoidalCategory (lift)
open MonoidalCategory
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge edgeSource edgeTarget nerveEdge)
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open HigherAlgebra.FinitePointed (IsInert ρ)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

private theorem exists_active_semiInert_factor {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : HasInertLifts r)
    {x y : O _⦋0⦌} (e : Edge x y) (he : IsSemiInertEdge r e) :
    ∃ (z : O _⦋0⦌) (i : Edge x z) (a : Edge z y),
      IsInertEdge r (SSet.yonedaEquiv.symm i.edge) ∧ IsSemiInertEdge r a ∧
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), EdgeOver r a f ∧ FinitePointed.IsActive f) ∧
      Nonempty (Edge.CompStruct i a e) := by
  obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (r.app (op ⦋1⦌) e.edge)
  have hOver : EdgeOver r e f := hf
  obtain ⟨K, j, b, hj, hb, hfb⟩ := FinitePointed.inert_active_factorization_system.1 M N f
  obtain ⟨z, i, hi⟩ := hr M K j hj x hOver.source
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff j b f).2 hfb
  obtain ⟨a, ha, ⟨σ⟩⟩ := exists_edge_of_compStruct hi.2 e τ hi.1 hOver
  have hi' := isInertEdge_iff.2 ⟨M, K, j, hj, hi⟩
  exact ⟨z, i, a, hi', (isSemiInertEdge_iff_of_compStruct σ hi').2 he,
    ⟨K, N, b, ha, hb⟩, ⟨σ⟩⟩

private theorem exists_cocartesianLift_of_active_case {O C : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : HasInertLifts r) (hC : HasInertLifts (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (activeLift : ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y),
      IsSemiInertEdge r e →
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), EdgeOver r e f ∧ FinitePointed.IsActive f) →
      ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    (he : IsSemiInertEdge r e) :
    ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  obtain ⟨_, i, a, hi, ha, hactive, ⟨τ⟩⟩ := exists_active_semiInert_factor hr e he
  obtain ⟨w, i', hi', hii'⟩ := hq.exists_inertLift hC x i hi
  have hw : q.app (op ⦋0⦌) w = _ :=
    (i'.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) hii').trans i.tgt_eq)
  obtain ⟨z, a', haa', hco⟩ := activeLift w (a.ofEq hw.symm rfl)
    (by cases hw; exact ha) (by cases hw; exact hactive)
  have hz : q.app (op ⦋0⦌) z = y :=
    (a'.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) haa').trans a.tgt_eq)
  let e' := e.ofEq rfl hz.symm
  have τ' : Edge.CompStruct (i'.map q) (a'.map q) e' :=
    Edge.CompStruct.mk τ.simplex (τ.d₂.trans hii'.symm) (τ.d₀.trans haa'.symm) τ.d₁
  obtain ⟨d, ⟨σ⟩, hd⟩ := exists_compStruct_map_eq q i' a' τ'
  exact ⟨z, d, hd, (isCocartesianEdge_iff_of_compStruct σ
    ((hq.isInertEdge_iff _).1 hi').1).1 hco⟩

/-- A pointed map with at most one ordinary preimage and unary target is null or inert. -/
private theorem null_or_inert_of_atMostOnePreimage {M : FinitePointed.{u}}
    (f : M ⟶ FinitePointed.obj 1) (hf : FinitePointed.atMostOnePreimage f) :
    (∀ x, f.toFun x = none) ∨ IsInert f := by
  classical
  by_cases h : ∃ x, f.toFun x = some ⟨0⟩
  · right
    obtain ⟨x, hx⟩ := h
    intro i
    have hi : i = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim i.down 0)
    subst i
    exact ⟨x, hx, fun y hy ↦ hf _ _ _ hy hx⟩
  · left
    intro x
    cases hx : f.toFun x with
    | none => rfl
    | some i =>
      have hi : i = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim i.down 0)
      exact False.elim (h ⟨x, hi ▸ hx⟩)

private abbrev emptyProjection (M : FinitePointed.{u}) : M ⟶ FinitePointed.obj 0 :=
  ⟨fun _ ↦ none, rfl⟩

private theorem exists_nullaryFactorization {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {x y w : O _⦋0⦌} {M : FinitePointed.{u}}
    {a : Edge x y} {f : M ⟶ FinitePointed.obj 1} (ha : EdgeOver r a f)
    (hf : ∀ t, f.toFun t = none) {p : Edge x w}
    (hp : IsCocartesianLift r p (emptyProjection M)) :
    ∃ b : Edge w y, EdgeOver r b pointedArrowHom ∧
      Nonempty (Edge.CompStruct p b a) := by
  have hfactor : emptyProjection M ≫ pointedArrowHom = f :=
    Pointed.Hom.ext (funext fun x ↦ pointedArrowHom.map_point.trans (hf x).symm)
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hfactor
  exact exists_edge_of_compStruct hp.2 a τ hp.1 ha

private theorem exists_lift_unary_semiInert_block {O C : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hC : HasInertLifts (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (U : ((Δ[1] : SSet.{u}) ⟶ C) → Prop)
    (unitLift : ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y),
      EdgeOver r e pointedArrowHom →
      ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
        U (SSet.yonedaEquiv.symm d.edge))
    {x : C _⦋0⦌} {y : O _⦋0⦌} {M : FinitePointed.{u}} {e : Edge (q.app (op ⦋0⦌) x) y}
    {f : M ⟶ FinitePointed.obj 1} (he : EdgeOver r e f)
    (hc : IsInert f → IsInertEdge r (SSet.yonedaEquiv.symm e.edge))
    (hf : FinitePointed.atMostOnePreimage f) :
    ∃ (B : FinitePointed.{u}) (l : M ⟶ B) (k : B ⟶ FinitePointed.obj 1)
      (w z : C _⦋0⦌) (a : Edge x w) (b : Edge w z),
      IsInert l ∧ l ≫ k = f ∧ IsCocartesianLift (q ≫ r) a l ∧
      EdgeOver (q ≫ r) b k ∧ FinitePointed.IsActive k ∧
      (IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∨ U (SSet.yonedaEquiv.symm b.edge)) ∧
      ∃ e' : Edge (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) z),
        e'.edge = e.edge ∧ Nonempty (Edge.CompStruct (a.map q) (b.map q) e') := by
  rcases null_or_inert_of_atMostOnePreimage f hf with hnull | hinert
  · let l := emptyProjection M
    have hl : IsInert l := fun i ↦ Fin.elim0 i.down
    have hx : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ M := he.source
    obtain ⟨w, a, ha⟩ := hC M _ l hl x hx
    have ha' : IsCocartesianLift r (a.map q) l := by
      refine ⟨ha.1, ?_⟩
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hq.1.2 _ (isInertEdge_iff.2 ⟨_, _, _, hl, ha⟩)).2
    obtain ⟨v, hv, ⟨τ⟩⟩ := exists_nullaryFactorization he hnull ha'
    obtain ⟨z, b, hb, hu⟩ := unitLift w v hv
    have hz : q.app (op ⦋0⦌) z = y :=
      (b.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) hb).trans v.tgt_eq)
    have he' : EdgeOver (q ≫ r) b pointedArrowHom := by
      change r.app (op ⦋1⦌) (q.app (op ⦋1⦌) b.edge) = _
      rw [hb]
      exact hv
    refine ⟨_, l, pointedArrowHom, w, z, a, b, hl, Pointed.Hom.ext (funext fun t ↦
      pointedArrowHom.map_point.trans (hnull t).symm), ha, he', ?_, Or.inr hu, e.ofEq rfl hz.symm, rfl,
      ⟨Edge.CompStruct.mk τ.simplex τ.d₂ (τ.d₀.trans hb.symm) τ.d₁⟩⟩
    exact (FinitePointed.active_iff_exists _ _ _).2 ⟨fun i ↦ Fin.elim0 i.down,
      fun i ↦ Fin.elim0 i.down⟩
  · obtain ⟨w, a, ha, hqa⟩ := hq.exists_inertLift hC x e (hc hinert)
    have ha' : IsCocartesianLift (q ≫ r) a f := by
      refine ⟨?_, ha.2⟩
      change r.app (op ⦋1⦌) (q.app (op ⦋1⦌) a.edge) = _
      rw [hqa]
      exact he
    refine ⟨_, f, 𝟙 _, w, w, a, Edge.id w, hinert, Category.comp_id _, ha',
      EdgeOver.id ha'.1.target, FinitePointed.active_iso _ _ (Iso.refl _), Or.inl ?_,
      a.map q, hqa, ?_⟩
    · exact (isEquivalenceEdge_edge_iff (Edge.id w)).2
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    · rw [Edge.map_id]
      exact ⟨Edge.CompStruct.compId _⟩

open HigherAlgebra.Operad.SmashPattern (Decomposition ordinary)

private theorem decomposition_of_active_unary_blocks {M N : FinitePointed.{u}}
    {f : M ⟶ N} (hf : FinitePointed.IsActive f)
    {B : ordinary N → FinitePointed.{u}} {l : ∀ i, M ⟶ B i}
    {k : ∀ i, B i ⟶ FinitePointed.obj 1}
    (hl : ∀ i, IsInert (l i)) (hk : ∀ i, FinitePointed.IsActive (k i))
    (hfac : ∀ i, l i ≫ k i = f ≫ ρ N i) :
    Decomposition l := by
  classical
  obtain ⟨v, hv⟩ := (FinitePointed.active_iff_exists M N f).1 hf
  choose w hw using fun i ↦ (FinitePointed.active_iff_exists _ _ (k i)).1 (hk i)
  have uniquePreimage (i : ordinary N) (j : ordinary (B i)) :
      ∃ a : ordinary M, (l i).toFun (some a) = some j := by
    obtain ⟨(_ | a), ha, -⟩ := hl i j
    · exact False.elim (Option.some_ne_none j (ha.symm.trans (l i).map_point))
    · exact ⟨a, ha⟩
  choose a ha using uniquePreimage
  have hIndex (i : ordinary N) (j : ordinary (B i)) : v (a i j) = i := by
    apply Option.some.inj
    rw [← hv]
    apply (FinitePointed.comp_ρ_toFun_eq_some_iff f i (w i j) _).1
    rw [← hfac]
    change (k i).toFun ((l i).toFun (some (a i j))) = _
    rw [ha, hw]
  let m (t : Σ i, ordinary (B i)) := a t.1 t.2
  have hm : Function.Bijective m := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ e
      change a i j = a i' j' at e
      have h : i = i' := (hIndex i j).symm.trans ((congrArg v e).trans (hIndex i' j'))
      subst i'
      have hj : j = j' := Option.some.inj ((ha i j).symm.trans
        ((congrArg (fun t ↦ (l i).toFun (some t)) e).trans (ha i j')))
      subst j'
      rfl
    · intro x
      let i := v x
      have h : (l i).toFun (some x) ≠ none := by
        intro hz
        have h' := (FinitePointed.comp_ρ_toFun_eq_some_iff f i ⟨0⟩ (some x)).2 (hv x)
        rw [← hfac] at h'
        change (k i).toFun ((l i).toFun (some x)) = _ at h'
        rw [hz, (k i).map_point] at h'
        exact Option.some_ne_none _ h'.symm
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h
      refine ⟨⟨i, j⟩, ?_⟩
      obtain ⟨y, hy, huniq⟩ := hl i j
      exact Option.some.inj ((huniq _ (ha i j)).trans (huniq _ hj).symm)
  exact ⟨hl, Equiv.ofBijective m hm, fun t ↦ ha t.1 t.2⟩

private theorem exists_iso_of_decompositions {J : Type u} {M N : FinitePointed.{u}}
    {K : J → FinitePointed.{u}} {l : ∀ j, M ⟶ K j} {r : ∀ j, N ⟶ K j}
    (hl : Decomposition l) (hr : Decomposition r) :
    ∃ g : M ≅ N, ∀ j, g.hom ≫ r j = l j := by
  obtain ⟨hl, a, ha⟩ := hl
  obtain ⟨hr, b, hb⟩ := hr
  let e := a.symm.trans b
  let g : M ⟶ N := ⟨Option.map e, rfl⟩
  let h : N ⟶ M := ⟨Option.map e.symm, rfl⟩
  have gInv : g ≫ h = 𝟙 M := Pointed.Hom.ext (funext fun x ↦ by
    cases x with
    | none => rfl
    | some x => exact congrArg some (e.symm_apply_apply x))
  have hInv : h ≫ g = 𝟙 N := Pointed.Hom.ext (funext fun x ↦ by
    cases x with
    | none => rfl
    | some x => exact congrArg some (e.apply_symm_apply x))
  refine ⟨⟨g, h, gInv, hInv⟩, fun j ↦ Pointed.Hom.ext (funext ?_)⟩
  rintro (_ | x)
  · exact ((r j).map_point).trans (l j).map_point.symm
  · change (r j).toFun (some (e x)) = (l j).toFun (some x)
    apply Option.ext
    intro y
    have he : e (a ⟨j, y⟩) = b ⟨j, y⟩ := congrArg b (a.symm_apply_apply ⟨j, y⟩)
    constructor
    · intro hx
      have hx' := Option.some.inj ((hr j y).unique hx (hb ⟨j, y⟩))
      rw [e.injective (hx'.trans he.symm)]
      exact ha ⟨j, y⟩
    · intro hx
      have hx' := Option.some.inj ((hl j y).unique hx (ha ⟨j, y⟩))
      rw [hx', he]
      exact hb ⟨j, y⟩

private theorem exists_equivalence_of_inert_decompositions {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {J : Type u} {M N : FinitePointed.{u}} {K : J → FinitePointed.{u}}
    {l : ∀ j, M ⟶ K j} {r : ∀ j, N ⟶ K j} (hl : Decomposition l) (hr : Decomposition r)
    {x y : X _⦋0⦌} {z : J → X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    {a : ∀ j, Edge x (z j)} {b : ∀ j, Edge y (z j)}
    (ha : ∀ j, IsCocartesianLift p (a j) (l j))
    (hb : ∀ j, IsCocartesianLift p (b j) (r j)) :
    ∃ (e : M ≅ N) (c : Edge x y), EdgeOver p c e.hom ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm c.edge) ∧
      ∀ j, Nonempty (Edge.CompStruct c (b j) (a j)) := by
  obtain ⟨e, he⟩ := exists_iso_of_decompositions hl hr
  obtain ⟨hl, A, hA⟩ := hl
  obtain ⟨hr, B, hB⟩ := hr
  have he' (j) : e.inv ≫ l j = r j := by
    rw [← he j, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have SX {P : FinitePointed.{u}} (f : P ⟶ M) {w : X _⦋0⦌}
      (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ P) :
      IsMappingSpaceProduct p l f w x z a :=
    isMappingSpaceProduct_of_isInert hp.1 hp.2.1 A hl hA ha hx f hw
  have SY {P : FinitePointed.{u}} (f : P ⟶ N) {w : X _⦋0⦌}
      (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ P) :
      IsMappingSpaceProduct p r f w y z b :=
    isMappingSpaceProduct_of_isInert hp.1 hp.2.1 B hr hB hb hy f hw
  obtain ⟨c, hc, hca⟩ := (SY e.hom hx).exists_edge a (fun j ↦ (he j).symm ▸ (ha j).1)
  obtain ⟨d, hd, hdb⟩ := (SX e.inv hy).exists_edge b (fun j ↦ (he' j).symm ▸ (hb j).1)
  obtain ⟨cd, ⟨τcd⟩⟩ := exists_compStruct c d
  obtain ⟨dc, ⟨τdc⟩⟩ := exists_compStruct d c
  have hcd : homMk c ≫ homMk d = 𝟙 _ := by
    rw [homMk_comp_homMk τcd, ← HomotopyCategory.homMk_id]
    have hOver : EdgeOver p cd (𝟙 M) := e.hom_inv_id ▸ hc.comp τcd hd
    refine (SX (𝟙 M) hx).homMk_eq hOver (EdgeOver.id hx) fun j ↦ ?_
    rw [← homMk_comp_homMk τcd, Category.assoc, homMk_comp_homMk (hdb j).some,
      homMk_comp_homMk (hca j).some, HomotopyCategory.homMk_id, Category.id_comp]
  have hdc : homMk d ≫ homMk c = 𝟙 _ := by
    rw [homMk_comp_homMk τdc, ← HomotopyCategory.homMk_id]
    have hOver : EdgeOver p dc (𝟙 N) := e.inv_hom_id ▸ hd.comp τdc hc
    refine (SY (𝟙 N) hy).homMk_eq hOver (EdgeOver.id hy) fun j ↦ ?_
    rw [← homMk_comp_homMk τdc, Category.assoc, homMk_comp_homMk (hca j).some,
      homMk_comp_homMk (hdb j).some, HomotopyCategory.homMk_id, Category.id_comp]
  have : IsIso (homMk c) := ⟨⟨homMk d, hcd, hdc⟩⟩
  exact ⟨e, c, hc, (isEquivalenceEdge_edge_iff c).2 inferInstance, hca⟩

private theorem exists_cocartesianLift_of_projected_concatenation {O C : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hO : IsInfinityOperad r) (hC : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {M N A D : FinitePointed.{u}} {B : ordinary N → FinitePointed.{u}}
    {f : M ⟶ N} {g : A ⟶ D}
    {x xSum ySum : C _⦋0⦌} {y : O _⦋0⦌}
    {e : Edge (q.app (op ⦋0⦌) x) y} (he : EdgeOver r e f)
    {d : Edge xSum ySum} (hd : EdgeOver (q ≫ r) d g)
    (hdCo : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    {w z : ordinary N → C _⦋0⦌} {l : ∀ j, M ⟶ B j} {lSum : ∀ j, A ⟶ B j}
    {rSum : ordinary N → (D ⟶ FinitePointed.obj 1)} {k : ∀ j, B j ⟶ FinitePointed.obj 1}
    (hl : Decomposition l) (hlSum : Decomposition lSum) (hrSum : Decomposition rSum)
    {a : ∀ j, Edge x (w j)} {aSum : ∀ j, Edge xSum (w j)} {bSum : ∀ j, Edge ySum (z j)}
    {c : ∀ j, Edge y (q.app (op ⦋0⦌) (z j))} {b : ∀ j, Edge (w j) (z j)}
    (ha : ∀ j, IsCocartesianLift (q ≫ r) (a j) (l j))
    (haSum : ∀ j, IsCocartesianLift (q ≫ r) (aSum j) (lSum j))
    (hbSum : ∀ j, IsCocartesianLift (q ≫ r) (bSum j) (rSum j))
    (hc : ∀ j, IsCocartesianLift r (c j) (ρ N j))
    (hk : ∀ j, l j ≫ k j = f ≫ ρ N j)
    (hkSum : ∀ j, lSum j ≫ k j = g ≫ rSum j)
    (hSquares : ∀ j, homMk d ≫ homMk (bSum j) = homMk (aSum j) ≫ homMk (b j))
    (hProj : ∀ j, homMk e ≫ homMk (c j) =
      homMk ((a j).map q) ≫ homMk ((b j).map q)) :
    ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hsρ : Decomposition (ρ N) := by
    refine ⟨FinitePointed.isInert_ρ N, Equiv.sigmaUnique _ _, fun j ↦ ?_⟩
    exact (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) j.1 j.2 (some j.1)).2 rfl
  have hProjSum (j) : IsCocartesianLift r ((bSum j).map q) (rSum j) := by
    refine ⟨(hbSum j).1, ?_⟩
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (hq.1.2 _ (isInertEdge_iff.2 ⟨_, _, _, hrSum.1 j, hbSum j⟩)).2
  obtain ⟨E, s, hs, hsEq, hsa⟩ :=
    exists_equivalence_of_inert_decompositions hC hl hlSum he.source hd.source ha haSum
  obtain ⟨F, t, ht, htEq, htb⟩ :=
    exists_equivalence_of_inert_decompositions hO hrSum hsρ hd.target he.target hProjSum hc
  obtain ⟨y', t', ht', htt'⟩ := hq.exists_inertLift hC.1 ySum t
    (OperadicModuleTildeAlgebras.isInertEdge_of_isEquivalenceEdge htEq)
  have hy' : q.app (op ⦋0⦌) y' = y :=
    (t'.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) htt').trans t.tgt_eq)
  let e' := e.ofEq rfl hy'.symm
  have hComp (j) : (E.hom ≫ g ≫ F.hom) ≫ ρ N j = f ≫ ρ N j := by
    have hSource := ((ha j).1.unique (hs.comp (hsa j).some (haSum j).1)).symm
    have hTarget := ((hProjSum j).1.unique (ht.comp (htb j).some (hc j).1)).symm
    rw [Category.assoc E.hom, Category.assoc g, hTarget, ← hkSum, ← Category.assoc, hSource, hk]
  have hf : E.hom ≫ (g ≫ F.hom) = f := by
    apply Pointed.Hom.ext
    funext a
    apply Option.ext
    intro j
    rw [← FinitePointed.comp_ρ_toFun_eq_some_iff _ j ⟨0⟩ a, hComp,
      FinitePointed.comp_ρ_toFun_eq_some_iff]
  have hOverT' : EdgeOver r (t'.map q) F.hom := by
    change r.app (op ⦋1⦌) (q.app (op ⦋1⦌) t'.edge) = _
    rw [htt']
    exact ht
  obtain ⟨dt, ⟨σdt⟩⟩ := exists_compStruct d t'
  obtain ⟨sdt, ⟨σsdt⟩⟩ := exists_compStruct s dt
  have hOverD : EdgeOver r (d.map q) g := hd
  have hOverS : EdgeOver r (s.map q) E.hom := hs
  have hOver : EdgeOver r (sdt.map q) f :=
    hf ▸ hOverS.comp (σsdt.map q) (hOverD.comp (σdt.map q) hOverT')
  have hEq : homMk (sdt.map q) = homMk e' := by
    let c' (j) := (c j).ofEq hy'.symm rfl
    have hcc' (j) : IsCocartesianLift r (c' j) (ρ N j) := hc j
    have hOver' : EdgeOver r e' f := he
    refine (hO.2.1 M N f _ _ he.source hOver'.target _ c' hcc').homMk_eq hOver hOver'
      fun j ↦ ?_
    have hB : homMk (t'.map q) ≫ homMk (c' j) = homMk ((bSum j).map q) := by
      apply homMk_comp_homMk
      exact Edge.CompStruct.mk (htb j).some.simplex ((htb j).some.d₂.trans htt'.symm)
        (htb j).some.d₀ (htb j).some.d₁
    have hA := homMk_comp_homMk ((hsa j).some.map q)
    have hSq := congrArg ((mapHomotopyCategory q).map) (hSquares j)
    rw [Functor.map_comp, Functor.map_comp] at hSq
    change homMk (d.map q) ≫ homMk ((bSum j).map q) =
        homMk ((aSum j).map q) ≫ homMk ((b j).map q) at hSq
    have hProj' : homMk e' ≫ homMk (c' j) =
        homMk ((a j).map q) ≫ homMk ((b j).map q) := by
      dsimp only [e', c']
      cases hy'
      exact hProj j
    rw [← homMk_comp_homMk (σsdt.map q), ← homMk_comp_homMk (σdt.map q),
      Category.assoc, Category.assoc, hB, hSq, ← Category.assoc, hA, hProj']
  have hIsoS := (isEquivalenceEdge_edge_iff s).1 hsEq
  have hCoS := isCocartesianEdge_of_isIso_homMk q s
  have hCoT' := ((hq.isInertEdge_iff _).1 ht').1
  have hCoDT := (isCocartesianEdge_iff_of_compStruct σdt hdCo).1 hCoT'
  have hCompBase : Nonempty (Edge.CompStruct (s.map q) (dt.map q) e') :=
    nonempty_compStruct_iff.2 ((homMk_comp_homMk (σsdt.map q)).trans hEq)
  obtain ⟨v, ⟨τ⟩, hv⟩ := exists_compStruct_map_eq q s dt hCompBase.some
  exact ⟨y', v, hv, (isCocartesianEdge_iff_of_compStruct τ hCoS).1 hCoDT⟩

private abbrev squareSlice (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem exists_edges_of_projection_square {X : SSet.{u}}
    {x y w z : X _⦋0⦌} {d : Edge x y} {b : Edge w z}
    (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = SSet.yonedaEquiv.symm d.edge)
    (h₁ : ι₁ ≫ H = SSet.yonedaEquiv.symm b.edge) :
    ∃ a : Edge x w, ∃ c : Edge y z,
      SSet.yonedaEquiv.symm a.edge = squareSlice 0 ≫ H ∧
      SSet.yonedaEquiv.symm c.edge = squareSlice 1 ≫ H ∧
      homMk d ≫ homMk c = homMk a ≫ homMk b := by
  have hCorner (i j : Fin 2) :
      stdSimplex.δ j ≫ squareSlice i =
        stdSimplex.δ i.rev ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j.rev)) := by
    have hδ (k : Fin 2) :
        (stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm k.rev) := by
      fin_cases k
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const, hδ, Fin.rev_rev]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const, hδ]
  let a : Edge x w := Edge.mk (SSet.yonedaEquiv (squareSlice 0 ≫ H))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hCorner 0 1, Category.assoc,
            show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2).rev)) = ι₀ from rfl,
            h₀, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact d.src_eq)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hCorner 0 0, Category.assoc,
            show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2).rev)) = ι₁ from rfl,
            h₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact b.src_eq)
  let c : Edge y z := Edge.mk (SSet.yonedaEquiv (squareSlice 1 ≫ H))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hCorner 1 1, Category.assoc,
            show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2).rev)) = ι₀ from rfl,
            h₀, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact d.tgt_eq)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hCorner 1 0, Category.assoc,
            show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2).rev)) = ι₁ from rfl,
            h₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact b.tgt_eq)
  have ha : SSet.yonedaEquiv.symm a.edge = squareSlice 0 ≫ H := Equiv.symm_apply_apply _ _
  have hc : SSet.yonedaEquiv.symm c.edge = squareSlice 1 ≫ H := Equiv.symm_apply_apply _ _
  exact ⟨a, c, ha, hc, HigherToposTheory.homMk_comp_eq_of_square h₀.symm ha hc h₁.symm⟩

open StrictConcatenation (actSub IsConcat finConcatObj finProjNerve finConcatNerve
  orderedBlockProjection)

private theorem lift_active_edge {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u})
    {x y : X _⦋0⦌} {a : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N}
    (ha : EdgeOver s a f) (hf : FinitePointed.IsActive f) :
    ∃ A : (Δ[1] : SSet.{u}) ⟶ (actSub s : SSet.{u}),
      A ≫ (actSub s).ι = SSet.yonedaEquiv.symm a.edge := by
  open ActiveFiberComparison in
  let g : (Δ[1] : SSet.{u}) ⟶ activeNerve.{u} :=
    nerveEdge (show (⟨M⟩ : WideSubcategory activeArity.{u}) ⟶ ⟨N⟩ from ⟨f, hf⟩)
  let e := SSet.yonedaEquiv.symm a.edge
  open ActiveFiberComparison in
  have hg : g ≫ activeNerveIncl = e ≫ s :=
    (nerveEdge_comp_nerveMap (wideSubcategoryInclusion activeArity) _).trans
      ((symm_edge_comp_eq_nerveEdge_iff a f).2 ha).symm
  open ActiveFiberComparison in
  have hr₀ : Subcomplex.range e ≤ activeNerveRange.preimage s := by
    rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ← hg, Subcomplex.range_comp]
    exact (Subcomplex.image_monotone (f := activeNerveIncl)
      (le_top : Subcomplex.range g ≤ ⊤)).trans (Subcomplex.image_top _).le
  have hr : Subcomplex.range e ≤ actSub s := by
    rw [ActiveFiberComparison.actSub_eq_preimage]
    exact hr₀
  exact ⟨Subcomplex.lift e hr, Subcomplex.lift_ι _ _⟩

/-- The consequence of HA 3.1.1.10 used for semi-inert lifts. The inputs have unary target
and are either equivalences or the chosen nullary unit edges. -/
@[expose] def ConcatenatesUnaryUnitEdges {O C : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    (q : C ⟶ O) (U : ((Δ[1] : SSet.{u}) ⟶ C) → Prop) : Prop :=
  ∀ (n : ℕ) (b : Fin n → ((Δ[1] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u})))
    (F : (∏ᶜ fun _ : Fin n ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u})),
    IsConcat n (q ≫ r) F →
    (∀ j, (q ≫ r).app (op ⦋0⦌) (edgeTarget (b j ≫ (actSub (q ≫ r)).ι)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1)) →
    (∀ j, IsEquivalenceEdge (b j ≫ (actSub (q ≫ r)).ι) ∨ U (b j ≫ (actSub (q ≫ r)).ι)) →
    IsCocartesianEdge q (Pi.lift b ≫ F ≫ (actSub (q ≫ r)).ι)

set_option maxHeartbeats 1200000 in
private theorem exists_unary_concatenation {O C : SSet.{u}} [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hC : IsInfinityOperad (q ≫ r))
    {U : ((Δ[1] : SSet.{u}) ⟶ C) → Prop} (hConcat : ConcatenatesUnaryUnitEdges r q U)
    {n : ℕ} {B : ULift.{u} (Fin n) → FinitePointed.{u}}
    {k : ∀ j, B j ⟶ FinitePointed.obj 1}
    {w z : ULift.{u} (Fin n) → C _⦋0⦌} {b : ∀ j, Edge (w j) (z j)}
    (hb : ∀ j, EdgeOver (q ≫ r) (b j) (k j)) (hk : ∀ j, FinitePointed.IsActive (k j))
    (hU : ∀ j, IsEquivalenceEdge (SSet.yonedaEquiv.symm (b j).edge) ∨ U (SSet.yonedaEquiv.symm (b j).edge)) :
    ∃ (A D : FinitePointed.{u}) (g : A ⟶ D) (x y : C _⦋0⦌) (d : Edge x y)
      (lSum : ∀ j, A ⟶ B j) (rSum : ULift.{u} (Fin n) → (D ⟶ FinitePointed.obj 1))
      (aSum : ∀ j, Edge x (w j)) (bSum : ∀ j, Edge y (z j)),
      EdgeOver (q ≫ r) d g ∧ IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) ∧
      Decomposition lSum ∧ Decomposition rSum ∧
      (∀ j, IsCocartesianLift (q ≫ r) (aSum j) (lSum j)) ∧
      (∀ j, IsCocartesianLift (q ≫ r) (bSum j) (rSum j)) ∧
      (∀ j, lSum j ≫ k j = g ≫ rSum j) ∧
      (∀ j, homMk d ≫ homMk (bSum j) = homMk (aSum j) ≫ homMk (b j)) := by
  let s := q ≫ r
  let A := actSub s
  choose a ha using fun j : Fin n ↦ lift_active_edge s (hb ⟨j⟩) (hk ⟨j⟩)
  obtain ⟨F, hF⟩ := StrictConcatenation.exists_isConcat hC n
  let P : SSet.{u} := ∏ᶜ fun _ : Fin n ↦ (A : SSet.{u})
  let pAct := A.ι ≫ s
  let π : P ⟶ ∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u} :=
    Limits.Pi.map (fun _ : Fin n ↦ pAct)
  let v : (Δ[1] : SSet.{u}) ⟶ P := Pi.lift a
  let sum := v ≫ F ≫ A.ι
  let xSum := C.δ 1 (SSet.yonedaEquiv sum)
  let ySum := C.δ 0 (SSet.yonedaEquiv sum)
  let d : Edge xSum ySum := Edge.mk' (SSet.yonedaEquiv sum)
  have hd : SSet.yonedaEquiv.symm d.edge = sum := Equiv.symm_apply_apply _ _
  have hs : sum ≫ s = v ≫ π ≫ finConcatNerve n := by
    rw [Category.assoc, Category.assoc, hF.1]
  have hp (j : Fin n) : v ≫ π ≫ Pi.π _ j = SSet.yonedaEquiv.symm (b ⟨j⟩).edge ≫ s := by
    rw [Pi.map_π, ← Category.assoc, Pi.lift_comp_π, ← Category.assoc, ha]
  let M (i : Fin 2) (j : Fin n) :=
    ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app (op ⦋0⦌)
      ((v ≫ π).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).obj 0
  have hM₀ (j : Fin n) : M 0 j = B ⟨j⟩ := by
    have h := ConcreteCategory.congr_hom (congr_app (hp j) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    change _ = s.app _ (edgeSource (SSet.yonedaEquiv.symm (b ⟨j⟩).edge)) at h
    rw [edgeSource_yonedaEquiv_symm, (hb ⟨j⟩).source] at h
    exact congrArg (fun t : FinitePointed.nerve.{u} _⦋0⦌ ↦ t.obj 0) h
  have hM₁ (j : Fin n) : M 1 j = FinitePointed.obj 1 := by
    have h := ConcreteCategory.congr_hom (congr_app (hp j) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    change _ = s.app _ (edgeTarget (SSet.yonedaEquiv.symm (b ⟨j⟩).edge)) at h
    rw [edgeTarget_yonedaEquiv_symm, (hb ⟨j⟩).target] at h
    exact congrArg (fun t : FinitePointed.nerve.{u} _⦋0⦌ ↦ t.obj 0) h
  let L := finConcatObj (fun j : Fin n ↦ B ⟨j⟩)
  let R := finConcatObj (fun _ : Fin n ↦ FinitePointed.obj 1)
  let l (j : ULift.{u} (Fin n)) : L ⟶ B j := orderedBlockProjection (fun i ↦ B ⟨i⟩) j.down
  let m (j : ULift.{u} (Fin n)) : R ⟶ FinitePointed.obj 1 :=
    orderedBlockProjection (fun _ : Fin n ↦ FinitePointed.obj 1) j.down
  have hBase (i : Fin 2) :
      (sum ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        ComposableArrows.mk₀ (finConcatObj (M i)) := by
    rw [hs, ← Category.assoc]
    exact StrictConcatenation.finConcatNerve_vertex _
  have hd₀ : s.app (op ⦋0⦌) xSum = ComposableArrows.mk₀ L := by
    have h := hBase 0
    change s.app _ (edgeSource sum) = _ at h
    rw [← hd, edgeSource_yonedaEquiv_symm, funext hM₀] at h
    exact h
  have hd₁ : s.app (op ⦋0⦌) ySum = ComposableArrows.mk₀ R := by
    have h := hBase 1
    change s.app _ (edgeTarget sum) = _ at h
    rw [← hd, edgeTarget_yonedaEquiv_symm, funext hM₁] at h
    exact h
  obtain ⟨g, hg⟩ := exists_edgeOver (p := s) d hd₀ hd₁
  have hProjs (j : ULift.{u} (Fin n)) :
      ∃ (a' : Edge xSum (w j)) (b' : Edge ySum (z j)),
        IsCocartesianLift s a' (l j) ∧ IsCocartesianLift s b' (m j) ∧
        homMk d ≫ homMk b' = homMk a' ≫ homMk (b j) := by
    obtain ⟨H₀, h₀, h₁, hH, hCo⟩ := hF.2 j.down
    let H := (v ▷ Δ[1]) ≫ H₀
    have hh₀ : ι₀ ≫ H = SSet.yonedaEquiv.symm d.edge := by
      rw [hd, ← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀]
    have hh₁ : ι₁ ≫ H = SSet.yonedaEquiv.symm (b j).edge := by
      rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁, ← Category.assoc,
        Pi.lift_comp_π, ha]
    obtain ⟨a', b', ha', hb', hab⟩ := exists_edges_of_projection_square H hh₀ hh₁
    have hLeg (i : Fin 2) : squareSlice i ≫ H ≫ s =
        nerveEdge (orderedBlockProjection (M i) j.down) := by
      dsimp only [H, squareSlice]
      rw [Category.assoc, hH, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp]
      change _ ≫ (π ▷ Δ[1]) ≫ finProjNerve n j.down = _
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact StrictConcatenation.finProjNerve_slice _ _
    have hLegCo (i : Fin 2) : IsCocartesianEdge s (squareSlice i ≫ H) := by
      dsimp only [H, squareSlice]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hCo _
    refine ⟨a', b', ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ha'.symm ▸ hLegCo 0⟩,
      ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, hb'.symm ▸ hLegCo 1⟩, hab⟩
    · rw [ha', Category.assoc, hLeg, show M 0 = fun i ↦ B ⟨i⟩ from funext hM₀]
    · rw [hb', Category.assoc, hLeg, show M 1 = fun _ ↦ FinitePointed.obj 1 from funext hM₁]
  choose a' b' hA' hB' hab using hProjs
  refine ⟨L, R, g, _, _, d, l, m, a', b', hg, ?_,
    StrictConcatenation.orderedBlockDecomposition _, StrictConcatenation.orderedBlockDecomposition _,
    hA', hB', fun j ↦ ?_, hab⟩
  · rw [hd]
    apply hConcat n a F hF
    · intro j
      rw [ha, edgeTarget_yonedaEquiv_symm]
      exact (hb ⟨j⟩).target
    · intro j
      rw [ha]
      exact hU ⟨j⟩
  · obtain ⟨d', ⟨τ⟩⟩ := exists_compStruct d (b' j)
    have τ' := nonempty_compStruct_iff.2 ((hab j).symm.trans (homMk_comp_homMk τ))
    exact ((hg.comp τ (hB' j).1).unique ((hA' j).1.comp τ'.some (hb j))).symm

/-- The lifting step of HA 3.4.2.3. For the active factor, separate the retained unary
inputs from the nullary unit operations. Concatenate their lifts and compare both
ends with the original decompositions. For the general lemma, unit objects supply lifts of nullary
operations. HA 3.1.1.6 treats the equivalence blocks and HA 3.1.1.10 gives the
concatenation of the resulting unit and equivalence edges.
We take both inputs explicitly because the library cannot import Book theorems. -/
theorem exists_cocartesianLift_semiInert {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hO : IsInfinityOperad r) (hC : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {U : ((Δ[1] : SSet.{u}) ⟶ C) → Prop}
    (unitLift : ∀ (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y),
      EdgeOver r e pointedArrowHom →
      ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
        U (SSet.yonedaEquiv.symm d.edge))
    (hConcat : ConcatenatesUnaryUnitEdges r q U)
    (x : C _⦋0⦌) {y : O _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) x) y)
    (he : IsSemiInertEdge r e) :
    ∃ (z : C _⦋0⦌) (d : Edge x z), q.app (op ⦋1⦌) d.edge = e.edge ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
  refine exists_cocartesianLift_of_active_case hO.1 hC.1 hq ?_ x e he
  rintro x y e he ⟨M, N, f, hf, hAct⟩
  choose y' c hc using fun j : ordinary N ↦
    hO.1 N _ (ρ N j) (FinitePointed.isInert_ρ N j) y hf.target
  choose u τ using fun j ↦ exists_compStruct e (c j)
  have hBase (j) : EdgeOver r (u j) (f ≫ ρ N j) := hf.comp (τ j).some (hc j).1
  have hSmall : FinitePointed.atMostOnePreimage f := by
    have h := he.1
    rw [show r.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from hf] at h
    exact h
  have huSmall (j) : FinitePointed.atMostOnePreimage (f ≫ ρ N j) := fun i v w hv hw ↦
    hSmall j v w ((FinitePointed.comp_ρ_toFun_eq_some_iff f j i v).1 hv)
      ((FinitePointed.comp_ρ_toFun_eq_some_iff f j i w).1 hw)
  have huInert (j) (h : IsInert (f ≫ ρ N j)) :
      IsInertEdge r (SSet.yonedaEquiv.symm (u j).edge) := by
    refine he.2 (c j) (u j) (τ j).some
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N j, hc j⟩) ?_
    rw [show r.app (op ⦋1⦌) (u j).edge = ComposableArrows.mk₁ (f ≫ ρ N j) from hBase j]
    exact h
  choose B l k w z a b hl hfac ha hb hk hU d hd hτ using fun j ↦
    exists_lift_unary_semiInert_block hC.1 hq U unitLift (hBase j) (huInert j) (huSmall j)
  have hDec := decomposition_of_active_unary_blocks hAct hl hk hfac
  have hZ (j) : y' j = q.app (op ⦋0⦌) (z j) :=
    (u j).tgt_eq.symm.trans ((congrArg (O.δ 0) (hd j).symm).trans (d j).tgt_eq)
  let c' (j) := (c j).ofEq rfl (hZ j)
  have hc' (j) : IsCocartesianLift r (c' j) (ρ N j) := hc j
  have hProj (j) : homMk e ≫ homMk (c' j) =
      homMk ((a j).map q) ≫ homMk ((b j).map q) := by
    have t : Edge.CompStruct e (c' j) (d j) :=
      Edge.CompStruct.mk (τ j).some.simplex (τ j).some.d₂ (τ j).some.d₀
        ((τ j).some.d₁.trans (hd j).symm)
    rw [homMk_comp_homMk t, homMk_comp_homMk (hτ j).some]
  obtain ⟨_, _, _, _, _, sum, lSum, rSum, aSum, bSum, hSum, hSumCo, hDecL, hDecR,
      hLS, hRS, hFactor, hSquares⟩ := exists_unary_concatenation hC hConcat hb hk hU
  exact exists_cocartesianLift_of_projected_concatenation hO hC hq hf hSum hSumCo
    hDec hDecL hDecR ha hLS hRS hc' hfac hFactor hSquares hProj

section EquivalenceArrowSubcategory

open HigherToposTheory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories (arrowEndpoint)
open CartesianMonoidalCategory (snd)
open MonoidalClosed

variable {O : SSet.{u}} [O.Quasicategory]

/-- The full subcategory of the semi-inert arrow object on equivalence edges. -/
@[expose] def equivalenceArrowSubcategory (r : O ⟶ FinitePointed.nerve.{u}) :
    (KO r : SSet.{u}).Subcomplex :=
  fullSubcategory (KO r : SSet.{u}) fun v ↦
    IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).val)

private theorem isoClass_equivalenceArrowVertex (v : (Arr O) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (arrowVertexEdge v))) ↔
      IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm v) := by
  rw [← isEquivalenceEdge_edge_iff]
  change IsEquivalenceEdge (SSet.yonedaEquiv.symm (arrowVertexEdge v)) ↔ _
  rw [EquivalenceCylinderBoundaryReduction.arrowVertexEdge, Equiv.symm_apply_apply]
  rfl

private theorem equivalenceArrowSubcategory_eq_preimage (r : O ⟶ FinitePointed.nerve.{u}) :
    equivalenceArrowSubcategory r = (equivalenceArrows O).preimage (KO r).ι := by
  ext n s
  change s ∈ (equivalenceArrowSubcategory r).obj n ↔ (KO r).ι.app n s ∈ (equivalenceArrows O).obj n
  refine (mem_fullSubcategory_obj _ s).trans ?_
  rw [equivalenceArrows, mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  rw [← NatTrans.naturality_apply]
  exact (isoClass_equivalenceArrowVertex ((KO r).ι.app _ ((KO r : SSet.{u}).map v.op s))).symm

private theorem equivalenceArrows_le_KO (r : O ⟶ FinitePointed.nerve.{u}) :
    equivalenceArrows O ≤ KO r := by
  intro n s h
  refine (mem_fullSubcategory_obj _ _).2 ?_
  intro v
  have h' := (mem_fullSubcategory_obj _ _).1 h v
  have he := (isoClass_equivalenceArrowVertex ((Arr O).map v.op s)).1 h'
  have hi := isInertEdge_of_isEquivalenceEdge (p := r) he
  refine ⟨?_, fun σ hσ h₀ _ ↦ isInertEdge_of_simplex σ (hσ.symm ▸ hi) h₀⟩
  obtain ⟨M, N, f, hf, hin⟩ := hi.1
  exact ⟨M, N, f, hf, fun i x y hx hy ↦
    (hin i).unique hx hy⟩

private theorem exists_equivalenceArrowSubcategoryIso
    (r : O ⟶ FinitePointed.nerve.{u}) :
    ∃ (e : (equivalenceArrowSubcategory r : SSet.{u}) ≅ (equivalenceArrows O : SSet.{u})),
      e.hom ≫ (equivalenceArrows O).ι = (equivalenceArrowSubcategory r).ι ≫ (KO r).ι := by
  rw [equivalenceArrowSubcategory_eq_preimage]
  let E := equivalenceArrows O
  let K := KO r
  let p := K.ι
  let v := E.fromPreimage p
  let w : (E : SSet.{u}) ⟶ (K : SSet.{u}) :=
    K.lift E.ι (by rintro n _ ⟨t, rfl⟩; exact equivalenceArrows_le_KO r n t.property)
  have hw : w ≫ K.ι = E.ι := Subcomplex.lift_ι _ _
  let w' : (E : SSet.{u}) ⟶ (E.preimage p : SSet.{u}) :=
    (E.preimage p).lift w (by
      rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, hw]
      rintro n _ ⟨t, rfl⟩
      exact t.property)
  have hw' : w' ≫ (E.preimage p).ι = w := Subcomplex.lift_ι _ _
  refine ⟨⟨v, w', ?_, ?_⟩, Subcomplex.fromPreimage_ι _ _⟩
  · apply (cancel_mono ((E.preimage p).ι ≫ p)).1
    rw [Category.id_comp, Category.assoc v, ← Category.assoc w', hw', hw]
    exact Subcomplex.fromPreimage_ι _ _
  · apply (cancel_mono E.ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc, hw', hw]

/-- Source evaluation on the actual equivalence-arrow subcategory is a trivial Kan fibration. -/
theorem trivialKanFibrations_equivalenceArrowSource (r : O ⟶ FinitePointed.nerve.{u}) :
    trivialKanFibrations ((equivalenceArrowSubcategory r).ι ≫ e₀ r) := by
  let E := equivalenceArrows O
  let p := E.ι ≫ arrowEndpoint O 0
  have h : trivialKanFibrations (cylinderSource (𝟙 O)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro X Y i hi
    let : Mono i := hi
    have hId : SimplicialMap.IsCategoricalEquivalence (𝟙 O) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (MorphismProperty.id_mem _ _)
    exact (extension_iff_lifting (𝟙 O) i).1 (hasEquivalenceCylinderExtension (𝟙 O) hId i)
  have h' : trivialKanFibrations p := by
    let e : (equivalenceCylinderObject (𝟙 O)) ⟶ (E : SSet.{u}) := pullback.snd _ _
    have : IsIso e := inferInstanceAs (IsIso (pullback.snd (𝟙 O) (E.ι ≫ arrowEndpoint O 1)))
    apply (trivialKanFibrations.cancel_left_of_respectsIso e p).1
    exact (Category.assoc e E.ι (arrowEndpoint O 0)) ▸ h
  obtain ⟨k, hk⟩ := exists_equivalenceArrowSubcategoryIso r
  have hke : k.hom ≫ p = (equivalenceArrowSubcategory r).ι ≫ e₀ r := by
    change k.hom ≫ E.ι ≫ arrowEndpoint O 0 = _
    rw [← Category.assoc, hk, Category.assoc]
    rfl
  rw [← hke]
  exact (trivialKanFibrations.cancel_left_of_respectsIso k.hom p).2 h'

/-- The diagonal factors through the equivalence arrows and sections their source map. -/
theorem exists_diagonal_equivalenceArrows (r : O ⟶ FinitePointed.nerve.{u})
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O)) :
    ∃ δ' : O ⟶ (equivalenceArrowSubcategory r : SSet.{u}),
      δ' ≫ (equivalenceArrowSubcategory r).ι = δ ∧
      δ' ≫ (equivalenceArrowSubcategory r).ι ≫ e₀ r = 𝟙 O ∧
      δ' ≫ (equivalenceArrowSubcategory r).ι ≫ e₁ r = 𝟙 O := by
  have hRange : Subcomplex.range δ ≤ equivalenceArrowSubcategory r := by
    rintro n _ ⟨t, rfl⟩
    refine (mem_fullSubcategory_obj _ _).2 ?_
    intro v
    rw [← δ.naturality_apply]
    let x := O.map v.op t
    have hApp :
        (functionSpaceVertexEquiv Δ[1] O).symm
          ((δ ≫ (KO r).ι).app (op ⦋0⦌) x) = SSet.const x := by
      rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, hδ, uncurry_curry,
        CartesianMonoidalCategory.lift_snd]
    change IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm
      ((δ ≫ (KO r).ι).app (op ⦋0⦌) x))
    rw [hApp, const_eq_yonedaEquiv_symm_edgeId]
    exact (isEquivalenceEdge_edge_iff _).2
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  let δ' := (equivalenceArrowSubcategory r).lift δ hRange
  have hδ' : δ' ≫ (equivalenceArrowSubcategory r).ι = δ := Subcomplex.lift_ι _ _
  have hEval (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      δ ≫ (KO r).ι ≫ evalAtVertex v O = 𝟙 O := by
    rw [← Category.assoc, hδ, comp_evalAtVertex, uncurry_curry,
      CartesianMonoidalCategory.lift_snd]
  refine ⟨δ', hδ', ?_, ?_⟩
  · rw [← Category.assoc, hδ']
    exact hEval _
  · rw [← Category.assoc, hδ']
    exact hEval _

/-- The section of source evaluation is a categorical equivalence. -/
theorem categoricalEquivalences_diagonal_equivalenceArrows (r : O ⟶ FinitePointed.nerve.{u})
    (δ : O ⟶ (equivalenceArrowSubcategory r : SSet.{u}))
    (hδ : δ ≫ (equivalenceArrowSubcategory r).ι ≫ e₀ r = 𝟙 O) :
    categoricalEquivalences δ := by
  have hSource : SSet.categoricalEquivalences ((equivalenceArrowSubcategory r).ι ≫ e₀ r) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_equivalenceArrowSource r)
  exact SSet.categoricalEquivalences.of_postcomp δ _ hSource
    (hδ.symm ▸ MorphismProperty.id_mem SSet.categoricalEquivalences O)

/-- A square whose two displayed arrows are equivalences is coCartesian for source
evaluation on semi-inert arrows. This supplies the ambient preservation premise
of the corrected HA 3.4.2.2. -/
theorem isCocartesianEdge_equivalenceArrowInclusion (r : O ⟶ FinitePointed.nerve.{u})
    (d : (Δ[1] : SSet.{u}) ⟶ (equivalenceArrowSubcategory r : SSet.{u})) :
    IsCocartesianEdge (e₀ r) (d ≫ (equivalenceArrowSubcategory r).ι) := by
  let g := d ≫ (equivalenceArrowSubcategory r).ι
  let e := g ≫ (KO r).ι
  have hVertex (i : Fin 2) :
      IsEquivalenceEdge (lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry e) := by
    rw [← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    let a := d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    exact (mem_fullSubcategory_obj_zero _ _).1 a.property
  have hg : IsCocartesianEdge (arrowEndpoint O 0) e :=
    (HigherAlgebra.Quasicategory.isCocartesianEdge_arrowEndpoint_zero_iff_isPushoutSquare e).2
      (isPushoutSquare_of_isEquivalenceEdge_ι (uncurry e) (hVertex 0) (hVertex 1))
  change IsCocartesianEdge ((KO r).ι ≫ arrowEndpoint O 0) g
  exact HigherAlgebra.Operads.isCocartesianEdge_comp _ _ _
    (HigherAlgebra.Quasicategory.isCocartesianEdge_fullSubcategory_ι g) hg

end EquivalenceArrowSubcategory

section EquivalenceArrowFibers

open HigherToposTheory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (fixedSourceArrows fixedSourceArrowsInclusion
  fixedSourceArrowsHomEquiv fixedSourceArrowsHomEquiv_uncurry arrowEndpoint IsInitial)
open HigherToposTheory.PresentableFibrations (strictFiber)
open CartesianMonoidalCategory (snd)
open MonoidalClosed

variable {O : SSet.{u}} [O.Quasicategory]

private theorem isInitial_of_fullSubcategoryFiber_map {X S : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (x : S _⦋0⦌)
    (v : (strictFiber ((fullSubcategory X P).ι ≫ p) x) _⦋0⦌)
    (hv : IsInitial (strictFiber p x)
      ((baseChangeMap (rfl : (fullSubcategory X P).ι ≫ p = _) (SSet.const x)).app (op ⦋0⦌) v)) :
    IsInitial (strictFiber ((fullSubcategory X P).ι ≫ p) x) v := by
  let Q : ObjectProperty (strictFiber p x).HomotopyCategory :=
    P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const x)))
  let i : strictFiber ((fullSubcategory X P).ι ≫ p) x ⟶ strictFiber p x :=
    baseChangeMap rfl (SSet.const x)
  have : Mono i := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback
    (isPullback_baseChangeMap rfl _) (inferInstanceAs (Mono (fullSubcategory X P).ι))
  have hr : Subcomplex.range i ≤ fullSubcategory (strictFiber p x) Q :=
    range_le_fullSubcategory_of_vertices _ _ fun c ↦ prop_baseChangeMap_ι c
  obtain ⟨j, hj⟩ := exists_comp_baseChangeMap_ι (P := P) (fullSubcategory (strictFiber p x) Q).ι
    fun v ↦ prop_fullSubcategory v
  let k := Subcomplex.lift i hr
  have hk : k ≫ (fullSubcategory (strictFiber p x) Q).ι = i := Subcomplex.lift_ι _ _
  have hkj : k ≫ j = 𝟙 _ := by
    apply (cancel_mono i).1
    rw [Category.assoc, hj, hk, Category.id_comp]
  have : IsIso k := ⟨j, hkj, by
    apply (cancel_mono (fullSubcategory (strictFiber p x) Q).ι).1
    rw [Category.assoc, hk, hj, Category.id_comp]⟩
  have hinit : IsInitial (fullSubcategory (strictFiber p x) Q : SSet.{u}) (k.app (op ⦋0⦌) v) :=
    HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.isInitial_fullSubcategory_of_isInitial
      Q hv (k.app (op ⦋0⦌) v).property
  have := HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.isInitial_of_iso (asIso k).symm hinit
  change IsInitial _ ((inv k).app (op ⦋0⦌) (k.app (op ⦋0⦌) v)) at this
  have hki : (inv k).app (op ⦋0⦌) (k.app (op ⦋0⦌) v) = v :=
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id k) (op ⦋0⦌)) v
  exact hki ▸ this

/-- The diagonal identity in the strict fiber of semi-inert arrows at `x`. -/
noncomputable def semiInertFiberIdentity {r : O ⟶ FinitePointed.nerve.{u}}
    (δ : O ⟶ (KO r : SSet.{u})) (hδ₀ : δ ≫ e₀ r = 𝟙 O) (x : O _⦋0⦌) :
    (pullback (e₀ r) (SSet.const (X := Δ[0]) x)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const x ≫ δ) (𝟙 (Δ[0] : SSet.{u}))
    (by rw [Category.assoc, hδ₀, Category.comp_id, Category.id_comp]))

set_option backward.isDefEq.respectTransparency false in
theorem isInitial_semiInertFiberIdentity {r : O ⟶ FinitePointed.nerve.{u}}
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (x : O _⦋0⦌) :
    IsInitial (pullback (e₀ r) (SSet.const (X := Δ[0]) x)) (semiInertFiberIdentity δ hδ₀ x) := by
  let p := arrowEndpoint O 0
  let P : ObjectProperty (Arr O).HomotopyCategory := fun v ↦
    SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))
  let i : strictFiber (e₀ r) x ⟶ fixedSourceArrows x :=
    baseChangeMap (rfl : (KO r).ι ≫ p = e₀ r) (SSet.const x)
  have hi : i ≫ fixedSourceArrowsInclusion x = pullback.fst (e₀ r) (SSet.const x) ≫ (KO r).ι :=
    baseChangeMap_fst (rfl : (KO r).ι ≫ p = e₀ r) (SSet.const x)
  have hId : i.app (op ⦋0⦌) (semiInertFiberIdentity δ hδ₀ x) = fixedSourceIdentityVertex x := by
    apply SSet.yonedaEquiv.symm.injective
    apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    refine Eq.trans ?_ (fixedSourceIdentityVertex_cylinder x).symm
    rw [fixedSourceArrowsHomEquiv_uncurry, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hi]
    dsimp only [semiInertFiberIdentity]
    rw [Equiv.symm_apply_apply, ← Category.assoc, pullback.lift_fst, Category.assoc, hδ,
      uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      SSet.comp_const]
  apply isInitial_of_fullSubcategoryFiber_map P x _
  change IsInitial (fixedSourceArrows x) (i.app _ _)
  rw [hId]
  exact isInitial_fixedSourceIdentityVertex x


/-- The equivalence arrows out of a vertex are exactly the initial objects in
the fiber of semi-inert arrows with that source. -/
theorem equivalenceArrowFiber_isInitial_iff {r : O ⟶ FinitePointed.nerve.{u}}
    [InnerFibration (e₀ r)]
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (x : O _⦋0⦌) (v : (pullback (e₀ r) (SSet.const (X := Δ[0]) x)) _⦋0⦌) :
    IsInitial _ v ↔ IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm
      (((pullback.fst (e₀ r) (SSet.const x)) ≫ (KO r).ι).app (op ⦋0⦌) v)) := by
  let I := semiInertFiberIdentity δ hδ₀ x
  let P : ObjectProperty (KO r : SSet.{u}).HomotopyCategory := fun o ↦
    IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv o).val)
  let T := strictFiber (e₀ r) x
  let j : T ⟶ Arr O := pullback.fst (e₀ r) (SSet.const x) ≫ (KO r).ι
  let : T.Quasicategory := quasicategory_strictFiber x
  have hI : IsInitial T I := isInitial_semiInertFiberIdentity δ hδ hδ₀ x
  have hIe : (functionSpaceVertexEquiv Δ[1] O).symm (j.app (op ⦋0⦌) I) = SSet.const x := by
    dsimp only [I, semiInertFiberIdentity]
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, pullback.lift_fst, Category.assoc, hδ,
      SSet.yonedaEquiv_comp]
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry,
      CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const]
  have hId : IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (j.app (op ⦋0⦌) I)) := by
    rw [hIe, const_eq_yonedaEquiv_symm_edgeId]
    exact (EdgeClass.isEquivalenceEdge_edge_iff _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
  constructor
  · intro hv
    obtain ⟨hi⟩ := ((SimplicialMap.isHInitial_iff_isInitial I).2 hI).isInitial_homotopyCategory
    obtain ⟨hv'⟩ := ((SimplicialMap.isHInitial_iff_isInitial v).2 hv).isInitial_homotopyCategory
    have heq (a : (Arr O) _⦋0⦌) :
        edgeOfArrowVertex a = (functionSpaceVertexEquiv _ _).symm a := by
      apply (functionSpaceVertexEquiv _ _).injective
      rw [PullbackStableSaturation.DiagonalTransport.functionSpaceVertex_arrowVertex,
        arrowVertex_edgeOfArrowVertex, Equiv.apply_symm_apply]
    rw [← heq] at hId ⊢
    exact isEquivalenceEdge_of_arrowIso ((mapHomotopyCategory j).mapIso (hi.uniqueUpToIso hv')) hId
  · intro hv
    let a : (equivalenceArrowSubcategory r : SSet.{u}) ⟶ O :=
      (equivalenceArrowSubcategory r).ι ≫ e₀ r
    let A := strictFiber a x
    let i : A ⟶ T := baseChangeMap (rfl : (equivalenceArrowSubcategory r).ι ≫ e₀ r = a)
      (SSet.const x)
    have liftVertex (w : T _⦋0⦌)
        (hw : IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm (j.app (op ⦋0⦌) w))) :
        ∃ w' : A _⦋0⦌, i.app (op ⦋0⦌) w' = w := by
      obtain ⟨g, hg⟩ := exists_comp_baseChangeMap_ι (P := P) (SSet.yonedaEquiv.symm w) (by
        intro z
        change IsEquivalenceEdge ((functionSpaceVertexEquiv Δ[1] O).symm
          ((SSet.yonedaEquiv.symm w ≫ j).app (op ⦋0⦌) z))
        rw [show SSet.yonedaEquiv.symm w = SSet.const w from SSet.yonedaEquiv_symm_zero w,
          SSet.const_comp]
        exact hw)
      exact ⟨SSet.yonedaEquiv g, (SSet.yonedaEquiv_comp g i).symm.trans
        (congrArg SSet.yonedaEquiv hg |>.trans (Equiv.apply_symm_apply _ _))⟩
    obtain ⟨I', hI'⟩ := liftVertex I hId
    obtain ⟨v', hv'⟩ := liftVertex v hv
    let π : A ⟶ (Δ[0] : SSet.{u}) := pullback.snd a (SSet.const x)
    have hf : trivialKanFibrations π :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (trivialKanFibrations_equivalenceArrowSource r)
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
    let : InnerFibration π := ⟨fun _ _ j hj ↦
      (trivialKanFibrations_eq_rlp_monomorphisms.le _ hf) j (innerHornInclusions_le_monomorphisms j hj)⟩
    let : A.Quasicategory := quasicategory_of_innerFibration π
    have hπ := SSet.categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)
    obtain ⟨hFF⟩ := (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hπ).ordinary
    have hp : π.app (op ⦋0⦌) I' = π.app (op ⦋0⦌) v' :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    let e : HomotopyCategory.mk I' ≅ HomotopyCategory.mk v' :=
      hFF.preimageIso (eqToIso (congrArg HomotopyCategory.mk hp))
    have d := (mapHomotopyCategory i).mapIso e
    change HomotopyCategory.mk (i.app _ I') ≅ HomotopyCategory.mk (i.app _ v') at d
    rw [hI', hv'] at d
    exact (isInitial_iff_of_vertexIso d).1 hI

end EquivalenceArrowFibers

section PushforwardSection

open HigherToposTheory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (IsPushforward)

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

/-- The slice right adjoint, applied to the pullback along the target projection,
supplies the pushforward representing maps over the target projection. -/
theorem exists_isPushforward {K O C : SSet.{u}} (a b : K ⟶ O) (q : C ⟶ O) :
    ∃ (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a ⟶ C)
      (hev : ev ≫ q = pullback.snd π a ≫ b), IsPushforward K a b q P π ev hev := by
  let X := Over.mk (pullback.fst b q)
  let adj := ssetPullbackPushforwardAdj a
  let Y := (ssetPushforward a).obj X
  let ev₀ := adj.counit.app X
  let ev : pullback Y.hom a ⟶ C := ev₀.left ≫ pullback.snd b q
  have hev : ev ≫ q = pullback.snd Y.hom a ≫ b := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ b) (Over.w ev₀)
  refine ⟨Y.left, Y.hom, ev, hev, fun T f ↦ ?_⟩
  let mk : {g : T ⟶ Y.left // g ≫ Y.hom = f} ≃ (Over.mk f ⟶ Y) :=
    { toFun g := Over.homMk g.1 g.2
      invFun g := ⟨g.left, Over.w g⟩
      left_inv _ := rfl
      right_inv _ := by ext; rfl }
  let forget :
      ((Over.pullback a).obj (Over.mk f) ⟶ X) ≃
          {F : pullback f a ⟶ C // F ≫ q = pullback.snd f a ≫ b} :=
    { toFun g := ⟨g.left ≫ pullback.snd b q, by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ b) (Over.w g)⟩
      invFun F := Over.homMk (pullback.lift (pullback.snd f a) F.1 F.2.symm)
        (pullback.lift_fst _ _ _)
      left_inv g := by
        apply Over.OverMorphism.ext
        let h : pullback.snd f a ≫ b = (g.left ≫ pullback.snd b q) ≫ q := by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          exact (congrArg (· ≫ b) (Over.w g)).symm
        change pullback.lift (pullback.snd f a) (g.left ≫ pullback.snd b q) h = g.left
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          exact (Over.w g).symm
        · rw [pullback.lift_snd]
      right_inv F := Subtype.ext (pullback.lift_snd _ _ _) }
  let e := mk.trans ((adj.homEquiv (Over.mk f) X).symm.trans forget)
  convert e.bijective using 1
  funext g
  apply Subtype.ext
  change transpose ev g.1 g.2 = ((adj.homEquiv (Over.mk f) X).symm (mk g)).left ≫ _
  rw [adj.homEquiv_counit]
  change transpose ev g.1 g.2 = ((Over.pullback a).map (mk g)).left ≫ ev₀.left ≫ _
  rw [← Category.assoc]
  congr 1

variable {O C K P : SSet.{u}} {a b : K ⟶ O} {q : C ⟶ O} {π : P ⟶ O}
  {ev : pullback π a ⟶ C} {hev : ev ≫ q = pullback.snd π a ≫ b}

private noncomputable abbrev sectionOfBaseChange (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O)
    {T : SSet.{u}} (g : T ⟶ O) : T ⟶ pullback g a :=
  pullback.lift (𝟙 T) (g ≫ δ) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])

/-- Evaluation of a relative pushforward at the chosen section of its source projection. -/
noncomputable def evaluatePushforwardSection (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O)
    (ev : pullback π a ⟶ C) : P ⟶ C :=
  sectionOfBaseChange δ hδ π ≫ ev

private theorem evaluatePushforwardSection_over (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O)
    (hδb : δ ≫ b = 𝟙 O) (hev : ev ≫ q = pullback.snd π a ≫ b) :
    evaluatePushforwardSection δ hδ ev ≫ q = π := by
  rw [evaluatePushforwardSection, Category.assoc, hev, ← Category.assoc,
    pullback.lift_snd, Category.assoc, hδb, Category.comp_id]

private theorem transpose_evaluatePushforwardSection (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O)
    {T : SSet.{u}} (s : T ⟶ P) {f : T ⟶ O} (hs : s ≫ π = f) :
    sectionOfBaseChange δ hδ f ≫ transpose ev s hs = s ≫ evaluatePushforwardSection δ hδ ev := by
  rw [evaluatePushforwardSection, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp
  · simp [Category.assoc]
    rw [← Category.assoc, hs]

private theorem categoricalEquivalences_sectionOfBaseChange (ha : trivialKanFibrations a)
    (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O) {T : SSet.{u}} (f : T ⟶ O) :
    categoricalEquivalences (sectionOfBaseChange δ hδ f) := by
  have ht : trivialKanFibrations (pullback.fst f a) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback f a).flip ha
  refine categoricalEquivalences.of_postcomp _ (pullback.fst f a)
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ ht)) ?_
  rw [pullback.lift_fst]
  exact MorphismProperty.id_mem _ _

/-- Evaluating at a section of a trivial Kan source projection is a trivial Kan fibration.
For a lifting square, glue the given partial family to the prescribed section, and
extend it along the resulting monomorphic categorical equivalence. -/
theorem trivialKanFibrations_evaluatePushforwardSection
    (ha : trivialKanFibrations a) (δ : O ⟶ K) (hδ : δ ≫ a = 𝟙 O) (hδb : δ ≫ b = 𝟙 O)
    (hq : categoricalFibrations q) (h : IsPushforward K a b q P π ev hev) :
    trivialKanFibrations (evaluatePushforwardSection δ hδ ev) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {u v} square ↦ ?_⟩
  let f := v ≫ q
  have hu : u ≫ π = i ≫ f := by
    rw [← evaluatePushforwardSection_over δ hδ hδb hev, ← Category.assoc,
      square.w, Category.assoc]
  let secA := sectionOfBaseChange δ hδ (i ≫ f)
  let secB := sectionOfBaseChange δ hδ f
  let m := baseChangeMap (r := i) (q := f) rfl a
  have hnat : secA ≫ m = i ≫ secB := by
    apply pullback.hom_ext
    · simp [secA, secB, m]
    · simp [secA, secB, m]
  have hpb : IsPullback secA i m secB := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (i ≫ f) a) (h₂₂ := pullback.fst f a)
      (v₁₃ := i) ?_ hnat (isPullback_baseChangeMap rfl a)
    rw [pullback.lift_fst, pullback.lift_fst]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have : Mono m := (isPullback_baseChangeMap (r := i) (q := f) rfl a).mono_snd_of_mono
  have : Mono secA := mono_of_mono_fac (pullback.lift_fst _ _ _)
  have : Mono secB := mono_of_mono_fac (pullback.lift_fst _ _ _)
  let po := IsPushout.of_hasPushout secA i
  let d := po.desc m secB hnat
  have hd : Mono d := IsPushout.desc_mono_of_isPullback po (show IsPullback secA i m secB from hpb)
  have hPre : categoricalEquivalences (pushout.inr secA i) :=
    categoricalEquivalences_of_isPushout_of_mono po
      (categoricalEquivalences_sectionOfBaseChange ha δ hδ (i ≫ f))
  have hDE : categoricalEquivalences d := by
    refine categoricalEquivalences.of_precomp (pushout.inr secA i) d hPre ?_
    rw [po.inr_desc]
    exact categoricalEquivalences_sectionOfBaseChange ha δ hδ f
  have : HasLiftingProperty d q := hq d ⟨hd, hDE⟩
  have hGlue : secA ≫ transpose ev u hu = i ≫ v := by
    rw [transpose_evaluatePushforwardSection δ hδ u hu, square.w]
  have ht : CommSq (po.desc (transpose ev u hu) v hGlue) d q (pullback.snd f a ≫ b) := by
    refine ⟨po.hom_ext ?_ ?_⟩
    · rw [po.inl_desc_assoc, po.inl_desc_assoc, transpose_comp_q hev]
      exact (baseChangeMap_snd_assoc (r := i) (q := f) rfl a b).symm
    · rw [po.inr_desc_assoc, po.inr_desc_assoc, ← Category.assoc,
        pullback.lift_snd, Category.assoc, hδb, Category.comp_id]
  obtain ⟨g, hg, hG⟩ := exists_transpose_eq h f ht.lift ht.fac_right
  have hGleft : m ≫ transpose ev g hg = transpose ev u hu := by
    rw [hG, ← po.inl_desc m secB hnat, Category.assoc, ht.fac_left, po.inl_desc]
  have hGright : secB ≫ transpose ev g hg = v := by
    rw [hG, ← po.inr_desc m secB hnat, Category.assoc, ht.fac_left, po.inr_desc]
  have hm :
      m = pullback.map (i ≫ f) a f a i (𝟙 K) (𝟙 O)
        (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp]) := by
    apply pullback.hom_ext <;> simp [m]
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply eq_of_transpose_eq h (by rw [Category.assoc, hg]) hu
    rw [← map_transpose i g hg, ← hm, hGleft]
  · exact (transpose_evaluatePushforwardSection δ hδ g hg).symm.trans hGright

end PushforwardSection

section EquivalenceArrowPushforward

open HigherToposTheory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras

/-- The pushforward over the source evaluation of equivalence arrows maps by
diagonal evaluation to the original category. This map is a categorical equivalence. -/
theorem exists_equivalenceArrowPushforward {O C : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) {q : C ⟶ O} (hq : categoricalFibrations q)
    (δ : O ⟶ (KO r : SSet.{u})) (hδ : δ ≫ (KO r).ι = MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] O)) :
    let K := equivalenceArrowSubcategory r
    let a := K.ι ≫ e₀ r
    let b := K.ι ≫ e₁ r
    ∃ (Y : SSet.{u}) (π : Y ⟶ O) (ev : pullback π a ⟶ C)
      (hev : ev ≫ q = pullback.snd π a ≫ b)
      (δ' : O ⟶ (K : SSet.{u})) (ha : δ' ≫ a = 𝟙 O),
      δ' ≫ K.ι = δ ∧ IsPushforward (K : SSet.{u}) a b q Y π ev hev ∧
        categoricalEquivalences (evaluatePushforwardSection δ' ha ev) := by
  intro K a b
  obtain ⟨δ', hδ', ha, hb⟩ := exists_diagonal_equivalenceArrows r δ hδ
  obtain ⟨Y, π, ev, hev, hY⟩ := exists_isPushforward a b q
  refine ⟨Y, π, ev, hev, δ', ha, hδ', hY, ?_⟩
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms.le _
      (trivialKanFibrations_evaluatePushforwardSection
        (trivialKanFibrations_equivalenceArrowSource r) δ' ha hb hq hY))

end EquivalenceArrowPushforward

section FixedInitialBaseChange

open HigherToposTheory
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsInitial)

/-- The fixed point comparison into the essential image of the initial-object
subcategory, after pullback along a categorical fibration. -/
theorem exists_categoricalEquivalences_fixedInitialBaseChange
    {D O P M : SSet.{u}} [D.Quasicategory] [O.Quasicategory] [P.Quasicategory]
    (A : D _⦋0⦌) (hA : IsInitial D A) (φ : D ⊗ O ⟶ P) (hφ : categoricalEquivalences φ)
    (θ : M ⟶ P) (hθ : categoricalFibrations θ) :
    let T := fullSubcategory D (fun x ↦ IsInitial D (HomotopyCategory.objEquiv x))
    let E := essentialImageSubcategory ((T.ι ▷ O) ≫ φ)
    let π := pullback.snd θ φ
    let Mₐ := pullback (π ≫ fst D O) (SSet.const (X := Δ[0]) A)
    ∃ (κ : Mₐ ⟶ pullback θ E.ι), categoricalEquivalences κ ∧
      κ ≫ pullback.fst θ E.ι = pullback.fst _ _ ≫ pullback.fst θ φ := by
  intro T E π Mₐ
  let i : (Δ[0] : SSet.{u}) ⟶ (T : SSet.{u}) := SSet.const
    ⟨A, (mem_fullSubcategory_obj_zero _ _).2 hA⟩
  have hiD : i ≫ T.ι = SSet.const A := SSet.const_comp _ _
  let f := (T.ι ▷ O) ≫ φ
  have hT := fullSubcategory_initialObjects_contractibleKan (X := D) ⟨A, hA⟩
  have hToPoint : categoricalEquivalences (terminal.from (T : SSet.{u})) :=
    categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hT.2)
  have hi : categoricalEquivalences i := SSet.categoricalEquivalences.of_postcomp i _ hToPoint (by
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    rw [terminal.hom_ext (i ≫ terminal.from _) e.hom]
    exact categoricalEquivalences.of_isIso e.hom)
  let : ((T : SSet.{u}) ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd _ O)
  let : (D ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd _ O)
  let : (E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply SimplicialMap.IsFullyFaithful.comp_of_quasicategories _ (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hφ)
    change SimplicialMap.IsFullyFaithful (T.ι ⊗ₘ (𝟙 O))
    exact CellLikePullback.isFullyFaithful_tensorHom (isFullyFaithful_fullSubcategory_ι _) (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.id_mem O))
  let g : (Δ[0] : SSet.{u}) ⊗ O ⟶ (E : SSet.{u}) := (i ▷ O) ≫ toEssentialImage f
  have hg : categoricalEquivalences g := SSet.categoricalEquivalences.comp_mem _ _
    (hi.whiskerRight O) ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      hff.isCategoricalEquivalence_toEssentialImage)
  let v : Mₐ ⟶ M := pullback.fst _ _ ≫ pullback.fst θ φ
  let w : Mₐ ⟶ (Δ[0] : SSet.{u}) ⊗ O :=
    lift (pullback.snd _ _) (pullback.fst _ _ ≫ π ≫ snd D O)
  let i₀ := (SSet.const (X := (Δ[0] : SSet.{u})) A) ▷ O
  have hw : w ≫ i₀ = pullback.fst _ _ ≫ π := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, Category.assoc]
      exact pullback.condition.symm
    · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc]
  have hsq : w ≫ (i₀ ≫ φ) = v ≫ θ := by
    rw [← Category.assoc, hw, Category.assoc]
    simp only [v, π, Category.assoc, pullback.condition]
  let k (u : PullbackCone (i₀ ≫ φ) θ) : u.pt ⟶ pullback θ φ :=
    pullback.lift u.snd (u.fst ≫ i₀) (by rw [Category.assoc, u.condition])
  have hk (u : PullbackCone (i₀ ≫ φ) θ) :
      k u ≫ (π ≫ fst D O) = u.fst ≫ fst _ O ≫ SSet.const A := by
    dsimp only [k, π]
    rw [pullback.lift_snd_assoc, Category.assoc, whiskerRight_fst]
  let l (u : PullbackCone (i₀ ≫ φ) θ) : u.pt ⟶ Mₐ :=
    pullback.lift (k u) (u.fst ≫ fst _ O) (hk u)
  have hl₀ (u : PullbackCone (i₀ ≫ φ) θ) : l u ≫ w = u.fst := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, w, Category.assoc, lift_fst, pullback.lift_snd]
    · simp [l, w, π, k, i₀, Category.assoc]
  have hl₁ (u : PullbackCone (i₀ ≫ φ) θ) : l u ≫ v = u.snd := by
    simp [l, k, v]
  have hs : IsPullback w v (i₀ ≫ φ) θ := by
    refine ⟨⟨hsq⟩, ⟨PullbackCone.IsLimit.mk hsq l hl₀ hl₁ ?_⟩⟩
    intro u z h₀ h₁
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [l, k, v, Category.assoc] using h₁
      · have h₂ := congrArg (· ≫ i₀) h₀
        rw [Category.assoc, hw] at h₂
        simpa [l, k, π, Category.assoc] using h₂
    · simpa [l, w] using congrArg (· ≫ fst _ O) h₀
  have hproj : g ≫ E.ι = i₀ ≫ φ := by
    rw [Category.assoc, toEssentialImage_ι, ← Category.assoc (i ▷ O),
      ← MonoidalCategory.comp_whiskerRight, hiD]
  let κ : Mₐ ⟶ pullback θ E.ι := pullback.lift v (w ≫ g) (by
    rw [Category.assoc w g, hproj]
    exact hsq.symm)
  refine ⟨κ, ?_, pullback.lift_fst _ _ _⟩
  let : ((Δ[0] : SSet.{u}) ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd _ O)
  let hθ' := categoricalFibrations_le_quasicategoryIsofibrations θ hθ
  apply categoricalEquivalences_of_pullbackMap hs (IsPullback.of_hasPullback θ E.ι).flip hθ' hθ'
    (r := g) (p := 𝟙 P) (q := 𝟙 M)
  · rw [Category.comp_id, hproj]
  · rw [Category.comp_id, Category.id_comp]
  · exact hg
  · exact MorphismProperty.id_mem _ _
  · exact MorphismProperty.id_mem _ _
  · exact pullback.lift_snd _ _ _
  · rw [pullback.lift_fst, Category.comp_id]

end FixedInitialBaseChange

section PushforwardBaseChange

open HigherToposTheory
open CartesianMonoidalCategory
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (IsPushforward)

/-- The unrestricted relative function object is represented by the slice
pushforward of the product with the target. -/
theorem exists_unrestrictedPushforward {K O Y : SSet.{u}} (a : K ⟶ O) :
    ∃ (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a ⟶ Y),
      ∀ (T : SSet.{u}) (f : T ⟶ O), Function.Bijective
        (fun j : {j : T ⟶ P // j ≫ π = f} ↦
          baseChangeMap (r := j.val) j.property a ≫ ev) := by
  obtain ⟨P, π, e, he, h⟩ := exists_isPushforward a a (snd Y O)
  refine ⟨P, π, e ≫ fst Y O, fun T f ↦ ?_⟩
  let forget : {F : pullback f a ⟶ Y ⊗ O // F ≫ snd Y O = pullback.snd f a ≫ a} ≃
      (pullback f a ⟶ Y) :=
    { toFun F := F.val ≫ fst Y O
      invFun F := ⟨lift F (pullback.snd f a ≫ a), lift_snd _ _⟩
      left_inv F := by
        apply Subtype.ext
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]
        · rw [lift_snd, F.property]
      right_inv F := lift_fst _ _ }
  have hB := forget.bijective.comp (h T f)
  convert hB using 1
  funext j
  rw [← Category.assoc]
  congr 1

private noncomputable abbrev evaluateFamily {K O A C : SSet.{u}} (p : K ⟶ O) {π : A ⟶ O}
    (ev : pullback π p ⟶ C) {T : SSet.{u}} {f : T ⟶ O} (j : T ⟶ A) (hj : j ≫ π = f) :=
  baseChangeMap hj p ≫ ev

private theorem evaluateFamily_eq_transpose {K O A C : SSet.{u}} (p : K ⟶ O) {π : A ⟶ O}
    (ev : pullback π p ⟶ C) {T : SSet.{u}} {f : T ⟶ O} (j : T ⟶ A) (hj : j ≫ π = f) :
    evaluateFamily p ev j hj = transpose ev j hj := by
  rfl

private theorem evaluateFamily_congr {K O A C T : SSet.{u}} (p : K ⟶ O) {π : A ⟶ O}
    (ev : pullback π p ⟶ C) {f : T ⟶ O} {j j' : T ⟶ A} (hj : j ≫ π = f) (hj' : j' ≫ π = f)
    (h : j = j') : evaluateFamily p ev j hj = evaluateFamily p ev j' hj' := by
  subst h
  rfl

private theorem evaluateFamily_comp {K O A C : SSet.{u}} (p : K ⟶ O) {π : A ⟶ O}
    (ev : pullback π p ⟶ C) {T T' : SSet.{u}} {f : T ⟶ O} (j : T ⟶ A) (hj : j ≫ π = f)
    (i : T' ⟶ T) {f' : T' ⟶ O} (hi : i ≫ f = f') :
    evaluateFamily p ev (i ≫ j) ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hj).trans hi)) =
      baseChangeMap hi p ≫ evaluateFamily p ev j hj := by
  have hcomp : baseChangeMap ((Category.assoc i j π).trans ((congrArg (i ≫ ·) hj).trans hi)) p =
      baseChangeMap hi p ≫ baseChangeMap hj p := by
    apply pullback.hom_ext <;> simp
  exact (congrArg (· ≫ ev) hcomp).trans (Category.assoc _ _ _)

/-- Imposing the map to the target base on the unrestricted relative function
objects is the strict pullback along the prescribed family. -/
theorem exists_isPullback_forgetPushforward {K O C P A Z : SSet.{u}}
    {p b : K ⟶ O} {q : C ⟶ O}
    {π : P ⟶ O} {ev : pullback π p ⟶ C} {hev : ev ≫ q = pullback.snd π p ≫ b}
    (h : IsPushforward K p b q P π ev hev)
    {πA : A ⟶ O} (evA : pullback πA p ⟶ C)
    {πZ : Z ⟶ O} (evZ : pullback πZ p ⟶ O)
    (hA : ∀ (T : SSet.{u}) (f : T ⟶ O), Function.Bijective
      (fun j : {j : T ⟶ A // j ≫ πA = f} ↦ baseChangeMap (r := j.val) j.property p ≫ evA))
    (hZ : ∀ (T : SSet.{u}) (f : T ⟶ O), Function.Bijective
      (fun j : {j : T ⟶ Z // j ≫ πZ = f} ↦ baseChangeMap (r := j.val) j.property p ≫ evZ))
    (c : A ⟶ Z) (hc : c ≫ πZ = πA) (hcev : baseChangeMap hc p ≫ evZ = evA ≫ q)
    (σ : O ⟶ Z) (hσ : σ ≫ πZ = 𝟙 O) (hσev : baseChangeMap hσ p ≫ evZ = pullback.snd (𝟙 O) p ≫ b) :
    ∃ (j : P ⟶ A) (hj : j ≫ πA = π),
      baseChangeMap hj p ≫ evA = ev ∧ IsPullback j π c σ := by
  obtain ⟨⟨j, hj⟩, hjev⟩ := (hA P π).2 ev
  change evaluateFamily p evA j hj = ev at hjev
  change evaluateFamily p evZ σ hσ = pullback.snd (𝟙 O) p ≫ b at hσev
  have hCom {T : SSet.{u}} {f : T ⟶ O} (u : T ⟶ A) (hu : u ≫ πA = f) :
      evaluateFamily p evZ (u ≫ c) (by rw [Category.assoc, hc, hu]) =
        evaluateFamily p evA u hu ≫ q := by
    exact (evaluateFamily_comp p evZ c hc u hu).trans (congrArg (baseChangeMap hu p ≫ ·) hcev)
  have hSec {T : SSet.{u}} (f : T ⟶ O) :
      evaluateFamily p evZ (f ≫ σ) (by rw [Category.assoc, hσ, Category.comp_id]) =
        pullback.snd f p ≫ b := by
    rw [evaluateFamily_comp p evZ σ hσ f (Category.comp_id f), hσev, baseChangeMap_snd_assoc]
  have hw : j ≫ c = π ≫ σ := by
    apply congrArg Subtype.val ((hZ P π).1 (a₁ := ⟨j ≫ c, by rw [Category.assoc, hc, hj]⟩)
      (a₂ := ⟨π ≫ σ, by rw [Category.assoc, hσ, Category.comp_id]⟩) _)
    change evaluateFamily p evZ (j ≫ c) _ = evaluateFamily p evZ (π ≫ σ) _
    rw [hCom j hj, hSec, hjev, hev]
  refine ⟨j, hj, hjev, ⟨⟨hw⟩, ⟨?_⟩⟩⟩
  let f (s : PullbackCone c σ) := s.snd
  have hfor (s : PullbackCone c σ) : s.fst ≫ πA = f s := by
    change s.fst ≫ πA = s.snd
    rw [← hc, ← Category.assoc, s.condition, Category.assoc, hσ, Category.comp_id]
  have hfo (s : PullbackCone c σ) :
      evaluateFamily p evA s.fst (hfor s) ≫ q = pullback.snd (f s) p ≫ b := by
    have hh : (s.snd ≫ σ) ≫ πZ = f s := by rw [Category.assoc, hσ, Category.comp_id]
    have hl : (s.fst ≫ c) ≫ πZ = f s := (congrArg (· ≫ πZ) s.condition).trans hh
    exact (hCom s.fst (hfor s)).symm.trans
      ((evaluateFamily_congr p evZ hl hh s.condition).trans (hSec s.snd))
  have hLift (s : PullbackCone c σ) : ∃ (v : s.pt ⟶ P) (hv : v ≫ π = f s),
      v ≫ j = s.fst := by
    obtain ⟨v, hv, hve⟩ := exists_transpose_eq h (f s) (evaluateFamily p evA s.fst (hfor s)) (hfo s)
    refine ⟨v, hv, congrArg Subtype.val ((hA s.pt (f s)).1 (a₁ := ⟨v ≫ j, by
      rw [Category.assoc, hj, hv]⟩) (a₂ := ⟨s.fst, hfor s⟩) ?_)⟩
    change evaluateFamily p evA (v ≫ j) _ = evaluateFamily p evA s.fst _
    rw [evaluateFamily_comp p evA j hj v hv, hjev]
    exact (evaluateFamily_eq_transpose p ev v hv).trans hve
  choose v hv hjv using hLift
  refine PullbackCone.IsLimit.mk _ v hjv hv (fun s l hl₀ hl₁ ↦ ?_)
  apply eq_of_transpose_eq h hl₁ (hv s)
  calc
    transpose ev l hl₁ = baseChangeMap hl₁ p ≫ evaluateFamily p evA j hj :=
      (congrArg (baseChangeMap hl₁ p ≫ ·) hjev).symm
    _ = evaluateFamily p evA (l ≫ j) _ := (evaluateFamily_comp p evA j hj l hl₁).symm
    _ = evaluateFamily p evA (v s ≫ j) _ :=
      evaluateFamily_congr p evA _ _ (hl₀.trans (hjv s).symm)
    _ = transpose ev (v s) (hv s) :=
      (evaluateFamily_comp p evA j hj (v s) (hv s)).trans (congrArg (baseChangeMap (hv s) p ≫ ·) hjev)

/-- Restrict a pullback square to a subcomplex on the right and its preimage on
the left. When the lower map factors through the chosen target, the resulting
comparison inherits a trivial Kan fibration. -/
theorem trivialKanFibrations_pullbackPreimageRestriction {X Y A B : SSet.{u}}
    {j : X ⟶ A} {f : X ⟶ Y} {φ : A ⟶ B} {k : Y ⟶ B} (hp : IsPullback j f φ k)
    (A₀ : A.Subcomplex) (B₀ : B.Subcomplex)
    (φ₀ : (A₀ : SSet.{u}) ⟶ (B₀ : SSet.{u})) (hφ : φ₀ ≫ B₀.ι = A₀.ι ≫ φ)
    (hφ₀ : trivialKanFibrations φ₀) (k₀ : Y ⟶ (B₀ : SSet.{u})) (hk : k₀ ≫ B₀.ι = k) :
    trivialKanFibrations ((A₀.preimage j).ι ≫ f) := by
  let D := A₀.preimage j
  let g : (D : SSet.{u}) ⟶ (A₀ : SSet.{u}) := Subcomplex.lift (D.ι ≫ j) (by
    rintro n _ ⟨x, rfl⟩
    exact x.property)
  have hg : g ≫ A₀.ι = D.ι ≫ j := Subcomplex.lift_ι _ _
  have hn : IsPullback D.ι g j A₀.ι := by
    exact isPullback_subcomplex_preimage A₀ j
  have hs : g ≫ φ₀ = (D.ι ≫ f) ≫ k₀ := by
    apply (cancel_mono B₀.ι).1
    rw [Category.assoc g, hφ, ← Category.assoc g, hg, Category.assoc, hp.w,
      Category.assoc (D.ι ≫ f), hk]
    exact (Category.assoc _ _ _).symm
  have hsq : IsPullback g (D.ι ≫ f) φ₀ k₀ := by
    refine ⟨⟨hs⟩, ⟨PullbackCone.IsLimit.mk hs (fun u ↦ ?_) ?_ ?_ ?_⟩⟩
    · let x := hp.lift (u.fst ≫ A₀.ι) u.snd (by
        rw [Category.assoc, ← hφ, ← Category.assoc, u.condition, Category.assoc, hk])
      exact hn.lift x u.fst (hp.lift_fst _ _ _)
    · intro u
      exact hn.lift_snd _ _ _
    · intro u
      rw [← Category.assoc, hn.lift_fst]
      exact hp.lift_snd _ _ _
    · intro u m hm₀ hm₁
      apply hn.hom_ext
      · rw [hn.lift_fst]
        apply hp.hom_ext
        · rw [hp.lift_fst, Category.assoc, ← hg, ← Category.assoc, hm₀]
        · rw [hp.lift_snd, Category.assoc, hm₁]
      · rw [hn.lift_snd, hm₀]
  exact trivialKanFibrations.of_isPullback hsq hφ₀

end PushforwardBaseChange

section DiagonalSourceArrows

open HigherToposTheory MonoidalClosed CartesianMonoidalCategory
open HigherAlgebra.Quasicategories
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open LeanFormalizations.Quasicategories (IsInitial)

/-- The identity of a source vertex, in the orientation of the pullback used
by the relative pushforward. -/
theorem exists_initial_semiInertSourceFiber {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration (e₀ r)]
    (δ : O ⟶ (KO r : SSet.{u}))
    (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (hδ₀ : δ ≫ e₀ r = 𝟙 O) (x : O _⦋0⦌) :
    let c := SSet.const (X := (Δ[0] : SSet.{u})) x
    let E := pullback c (e₀ r)
    ∃ v : E _⦋0⦌, IsInitial E v ∧
      SSet.yonedaEquiv.symm v ≫ pullback.snd c (e₀ r) = c ≫ δ ∧
      ∀ w : E _⦋0⦌, IsInitial E w ↔ IsEquivalenceEdge
        ((functionSpaceVertexEquiv Δ[1] O).symm
          ((pullback.snd c (e₀ r) ≫ (KO r).ι).app (op ⦋0⦌) w)) := by
  intro c E
  let e := pullbackSymmetry (e₀ r) c
  let v := semiInertFiberIdentity δ hδ₀ x
  refine ⟨e.hom.app (op ⦋0⦌) v, (isInitial_iff_of_iso e v).1
    (isInitial_semiInertFiberIdentity δ hδ hδ₀ x), ?_, fun w ↦ ?_⟩
  · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullbackSymmetry_hom_comp_snd]
    dsimp only [v, semiInertFiberIdentity]
    rw [Equiv.symm_apply_apply, pullback.lift_fst]
  · refine (isInitial_iff_of_iso e.symm w).trans ?_
    have hw := equivalenceArrowFiber_isInitial_iff δ hδ hδ₀ x (e.inv.app (op ⦋0⦌) w)
    rw [← NatTrans.comp_app_apply, ← Category.assoc, pullbackSymmetry_inv_comp_fst] at hw
    exact hw

private theorem semiInertEdgeMap_cancel_inertTriangle {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {u a d : (Δ[1] : SSet.{u}) ⟶ O}
    (h : IsCompositeTriangle u a d) (hu : IsInertEdge r u) :
    SemiInertEdgeMap r a ↔ SemiInertEdgeMap r d := by
  obtain ⟨x, y, z, i, f, g, rfl, rfl, rfl, ⟨t⟩⟩ := IsTriangle.exists_edges h
  rw [semiInertEdgeMap_iff_isSemiInertEdge, semiInertEdgeMap_iff_isSemiInertEdge]
  exact isSemiInertEdge_iff_of_compStruct t hu

private theorem exists_diagonalSourceTriangles {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {x : O _⦋0⦌}
    (δ : O ⟶ (KO r : SSet.{u}))
    (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (a : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (h₀ : a ≫ e₀ r = SSet.const x) (hLeft : stdSimplex.δ 1 ≫ a = SSet.const x ≫ δ) :
    let α := (functionSpaceVertexEquiv Δ[1] O).symm
      ((a ≫ (KO r).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    ∃ d, IsCompositeTriangle (SSet.const x) α d ∧ IsCompositeTriangle (SSet.const x) (a ≫ e₁ r) d := by
  intro α
  let H := uncurry (a ≫ (KO r).ι)
  let l := lowerSquareTriangle.{u}
  let u := l ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom
  let d := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ H
  refine ⟨d, ⟨l ≫ H, ?_, ?_, ?_⟩, ⟨u ≫ H, ?_, ?_, ?_⟩⟩
  · rw [← h₀]
    change stdSimplex.δ 2 ≫ l ≫ H = (a ≫ (KO r).ι) ≫ evalAtVertex _ O
    rw [← Category.assoc, δ2_lowerSquareTriangle, comp_evalAtVertex]
  · dsimp only [α]
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, ← Category.assoc, δ0_lowerSquareTriangle]
  · rw [← Category.assoc, δ1_lowerSquareTriangle]
  · dsimp only [u]
    rw [← Category.assoc, ← Category.assoc, δ2_lowerSquareTriangle]
    have hswap : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hswap, ← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    have he : (a ≫ (KO r).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (δ ≫ (KO r).ι).app (op ⦋0⦌) x := by
      have h := congrArg SSet.yonedaEquiv (congrArg (· ≫ (KO r).ι) hLeft)
      rw [Category.assoc, Category.assoc, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      exact h
    rw [he, LocalEquivalences.functionSpaceVertexEquiv_symm_app, hδ, uncurry_curry, lift_snd]
  · dsimp only [u]
    rw [← Category.assoc, ← Category.assoc, δ0_lowerSquareTriangle]
    have hswap : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hswap]
    change _ = (a ≫ (KO r).ι) ≫ evalAtVertex _ O
    rw [comp_evalAtVertex]
  · dsimp only [u]
    rw [← Category.assoc, ← Category.assoc, δ1_lowerSquareTriangle]
    congr 1

/-- The target component of an edge out of the diagonal, over a constant
source, is semi-inert. It is inert if the displayed target arrow is inert. -/
theorem semiInertEdgeMap_e₁_of_diagonalSource {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {x : O _⦋0⦌}
    (δ : O ⟶ (KO r : SSet.{u}))
    (hδ : δ ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (a : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (h₀ : a ≫ e₀ r = SSet.const x) (hLeft : stdSimplex.δ 1 ≫ a = SSet.const x ≫ δ) :
    SemiInertEdgeMap r (a ≫ e₁ r) ∧
      (IsInertEdge r ((functionSpaceVertexEquiv Δ[1] O).symm
        ((a ≫ (KO r).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) →
        IsInertEdge r (a ≫ e₁ r)) := by
  obtain ⟨d, hL, hU⟩ := exists_diagonalSourceTriangles δ hδ a h₀ hLeft
  have hi : IsInertEdge r (SSet.const x : (Δ[1] : SSet.{u}) ⟶ O) := isInertEdge_const r x
  refine ⟨(semiInertEdgeMap_cancel_inertTriangle hU hi).2
    ((semiInertEdgeMap_cancel_inertTriangle hL hi).1 ?_), fun hInert ↦ ?_⟩
  · exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1
      (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).property
  · obtain ⟨σ, h₂, h₀, h₁⟩ := hL
    have hD : IsInertEdge r d := h₁ ▸ isInertEdge_of_simplex σ (h₂.symm ▸ hi) (h₀.symm ▸ hInert)
    obtain ⟨τ, h₂', h₀', h₁'⟩ := hU
    exact h₀' ▸ inertTriangle r τ (h₂'.symm ▸ hi) (h₁'.symm ▸ hD)

end DiagonalSourceArrows

section InertTargetProjections

open HigherToposTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (IsInitial)
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory


/-- A composite of a semi-inert arrow and an inert arrow is semi-inert. -/
private theorem isSemiInertEdge_of_postcomposeInert {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    {x y z : O _⦋0⦌} {e : Edge x y} {i : Edge y z} {a : Edge x z}
    (σ : Edge.CompStruct e i a) (he : IsSemiInertEdge r e)
    (hi : IsInertEdge r (SSet.yonedaEquiv.symm i.edge)) : IsSemiInertEdge r a := by
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  obtain ⟨M, N, f, hf, hiOver, -⟩ := isInertEdge_iff.1 hi
  obtain ⟨L, hL⟩ := (nerveEquiv (C := HigherAlgebra.FinitePointed.{u})).symm.surjective (r.app (op ⦋0⦌) x)
  obtain ⟨g, hg⟩ := exists_edgeOver e hL.symm hiOver.source
  have haOver : EdgeOver r a (g ≫ f) := hg.comp σ hiOver
  refine ⟨?_, ?_⟩
  · have h₀ := he.1
    rw [show r.app _ e.edge = ComposableArrows.mk₁ g from hg] at h₀
    rw [show r.app _ a.edge = ComposableArrows.mk₁ (g ≫ f) from haOver]
    change atMostOnePreimage (g ≫ f)
    change atMostOnePreimage g at h₀
    exact atMostOnePreimage.comp_mem g f h₀ (fun j a b ha hb ↦ by
      obtain ⟨t, ht, uniq⟩ := hf j
      exact (uniq a ha).trans (uniq b hb).symm)
  · intro w d b τ hd hb
    obtain ⟨j, ⟨υ⟩⟩ := exists_compStruct i d
    have hj : IsInertEdge r (SSet.yonedaEquiv.symm j.edge) :=
      by
        rw [← υ.d₁, ← stdSimplex.δ_comp_yonedaEquiv_symm]
        exact isInertEdge_of_simplex (SSet.yonedaEquiv.symm υ.simplex)
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, υ.d₂]; exact hi)
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, υ.d₀]; exact hd)
    obtain ⟨ξ⟩ : Nonempty (Edge.CompStruct e j b) := nonempty_compStruct_iff.2 (by
      rw [← HomotopyCategory.homMk_comp_homMk υ, ← Category.assoc,
        HomotopyCategory.homMk_comp_homMk σ, HomotopyCategory.homMk_comp_homMk τ])
    exact he.2 j b ξ hj hb

private def sourceConstantTriangleCoord (i j : Fin 2) : Fin 3 :=
  if i = 0 then 0 else if j = 0 then 1 else 2

private theorem sourceConstantTriangleCoord_mono {i i' j j' : Fin 2} (hi : i ≤ i') (hj : j ≤ j') :
    sourceConstantTriangleCoord i j ≤ sourceConstantTriangleCoord i' j' := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    simp_all [sourceConstantTriangleCoord]

/-- Regard a composition triangle as a square with its source side constant. -/
private def sourceConstantTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := TypeCat.ofHom fun x ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun v ↦ sourceConstantTriangleCoord
      (stdSimplex.asOrderHom x.1 v) (stdSimplex.asOrderHom x.2 v),
      fun _ _ h ↦ sourceConstantTriangleCoord_mono
        ((stdSimplex.asOrderHom x.1).monotone h) ((stdSimplex.asOrderHom x.2).monotone h)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro i
    rfl

private theorem sourceConstantTriangle_bottom :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      sourceConstantTriangle = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro v
  change sourceConstantTriangleCoord (stdSimplex.asOrderHom x v) 0 =
    (2 : Fin 3).succAbove (stdSimplex.asOrderHom x v)
  generalize stdSimplex.asOrderHom x v = a
  fin_cases a <;> decide

private theorem sourceConstantTriangle_top :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      sourceConstantTriangle = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro v
  change sourceConstantTriangleCoord (stdSimplex.asOrderHom x v) 1 =
    (1 : Fin 3).succAbove (stdSimplex.asOrderHom x v)
  generalize stdSimplex.asOrderHom x v = a
  fin_cases a <;> decide

private theorem sourceConstantTriangle_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      sourceConstantTriangle = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro v
  rfl

private theorem sourceConstantTriangle_right :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      sourceConstantTriangle = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro v
  change sourceConstantTriangleCoord 1 (stdSimplex.asOrderHom x v) =
    (0 : Fin 3).succAbove (stdSimplex.asOrderHom x v)
  generalize stdSimplex.asOrderHom x v = a
  fin_cases a <;> decide

/-- Inert postcomposition gives a square of semi-inert arrows over the constant
source and the chosen inert edge at the target. -/
theorem exists_semiInertArrow_inertTargetProjection {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    (v : (KO r : SSet.{u}) _⦋0⦌) {y : O _⦋0⦌}
    (i : Edge ((e₁ r).app (op ⦋0⦌) v) y)
    (hi : IsInertEdge r (SSet.yonedaEquiv.symm i.edge)) :
    ∃ γ : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ 1 ≫ γ = SSet.const v ∧
      γ ≫ e₀ r = SSet.const ((e₀ r).app (op ⦋0⦌) v) ∧
      γ ≫ e₁ r = SSet.yonedaEquiv.symm i.edge := by
  let w := (KO r).ι.app (op ⦋0⦌) v
  let g := (functionSpaceVertexEquiv Δ[1] O).symm w
  have hEdge (k : Fin 2) :
      stdSimplex.δ k ≫ g = SSet.const (((KO r).ι ≫ evalAtVertex
        (stdSimplex.obj₀Equiv.symm (1 - k)) O).app (op ⦋0⦌) v) := by
    let yv := SSet.yonedaEquiv.symm v
    let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
    have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (yv ≫ (KO r).ι) z
    have hz : yv.app (op ⦋0⦌) z = v := by
      change (yv.app (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 _)) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have hz' : ((yv ≫ (KO r).ι).app (op ⦋0⦌)) z = w := congrArg ((KO r).ι.app _) hz
    have h0 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const z) ≫ (Δ[1] ◁ yv) =
        lift (𝟙 Δ[1]) (SSet.const v) := by
      rw [lift_whiskerLeft, SSet.const_comp, hz]
    rw [hz', uncurry_natural_left, ← Category.assoc, h0] at h
    have hk : (stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 - k)) := by
      fin_cases k
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    have hp : stdSimplex.δ k ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) =
        SSet.const v ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 - k))) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const]
        exact hk
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id]
    change stdSimplex.δ k ≫ (functionSpaceVertexEquiv Δ[1] O).symm w = _
    rw [h, ← Category.assoc, hp, Category.assoc, ← comp_evalAtVertex, SSet.const_comp]
  let e : Edge ((e₀ r).app (op ⦋0⦌) v) ((e₁ r).app (op ⦋0⦌) v) :=
    Edge.mk (SSet.yonedaEquiv g)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hEdge 1, SSet.yonedaEquiv_const]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hEdge 0, SSet.yonedaEquiv_const]; rfl)
  have he : IsSemiInertEdge r e := (semiInertEdgeMap_iff_isSemiInertEdge e).1 (by
    change SemiInertEdgeMap r (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g))
    rw [Equiv.symm_apply_apply]
    exact (mem_fullSubcategory_obj_zero _ _).1 v.property)
  obtain ⟨d, ⟨σ⟩⟩ := exists_compStruct e i
  have hd := isSemiInertEdge_of_postcomposeInert σ he hi
  let H := sourceConstantTriangle ≫ SSet.yonedaEquiv.symm σ.simplex
  let h := curry H
  have hAt0 : (functionSpaceVertexEquiv Δ[1] O).symm
      (h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = g := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry,
      ← Category.assoc, sourceConstantTriangle_bottom, stdSimplex.δ_comp_yonedaEquiv_symm,
      σ.d₂]
    exact Equiv.symm_apply_apply _ _
  have hAt1 : (functionSpaceVertexEquiv Δ[1] O).symm
      (h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = SSet.yonedaEquiv.symm d.edge := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry,
      ← Category.assoc, sourceConstantTriangle_top, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
  have hRange : Subcomplex.range h ≤ KO r := range_le_fullSubcategory_of_vertices _ _ (by
    intro z
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (h.app (op ⦋0⦌) _))
    fin_cases j
    · exact hAt0.symm ▸ ((mem_fullSubcategory_obj_zero _ _).1 v.property : SemiInertEdgeMap r g)
    · exact hAt1.symm ▸ (semiInertEdgeMap_iff_isSemiInertEdge d).2 hd)
  let γ := (KO r).lift h hRange
  have hγ : γ ≫ (KO r).ι = h := Subcomplex.lift_ι _ _
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply (cancel_mono (KO r).ι).1
    rw [Category.assoc, hγ, SSet.const_comp, stdSimplex.δ_one_eq_const, SSet.const_comp]
    exact congrArg SSet.const ((functionSpaceVertexEquiv Δ[1] O).symm.injective hAt0)
  · change γ ≫ (KO r).ι ≫ evalAtVertex _ O = _
    rw [← Category.assoc, hγ, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
      sourceConstantTriangle_left, SSet.const_comp]
    apply congrArg SSet.const
    change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm σ.simplex) = _
    have hc : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
      rfl
    rw [hc, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]
  · change γ ≫ (KO r).ι ≫ evalAtVertex _ O = _
    rw [← Category.assoc, hγ, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
      sourceConstantTriangle_right, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]

/-- A semi-inert arrow with a unary target is either null or inert. -/
theorem isNullEdge_or_isInertEdge_of_semiInertUnary {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {x y : O _⦋0⦌} (e : Edge x y) (he : IsSemiInertEdge r e)
    (hy : r.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    IsNullEdge r (SSet.yonedaEquiv.symm e.edge) ∨ IsInertEdge r (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨M, hM⟩ := nerveEquiv.symm.surjective (r.app (op ⦋0⦌) x)
  obtain ⟨f, hf⟩ := exists_edgeOver e hM.symm hy
  have hSemi := he.1
  rw [show r.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from hf] at hSemi
  rcases null_or_inert_of_atMostOnePreimage f hSemi with hn | hi
  · exact Or.inl ⟨M, _, f, (symm_edge_comp_eq_nerveEdge_iff e f).2 hf, hn⟩
  · refine Or.inr (he.2 (Edge.id y) e (Edge.CompStruct.compId e) ?_ (by
      rw [show r.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from hf]
      exact hi))
    have heId : SSet.yonedaEquiv.symm (Edge.id y).edge = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ O) := by
      refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [heId]
    exact isInertEdge_const r y

/-- Once an inert target projection is lifted in the arrow category, it lifts
with the same target evaluation in the strict source fiber. -/
theorem exists_inertTargetProjection_sourceFiber
    {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r)
    (x : O _⦋0⦌) :
    let σ := SSet.const (X := (Δ[0] : SSet.{u})) x
    let E := pullback σ (e₀ r)
    let G := pullback.snd σ (e₀ r) ≫ e₁ r
    ∀ (a : E _⦋0⦌) (N : FinitePointed.{u}) (j : ULift.{u} (Fin N.arity)), (G ≫ r).app (op ⦋0⦌) a = ComposableArrows.mk₀ N → ∃ (b : E _⦋0⦌) (d : Edge a b),
        EdgeOver (G ≫ r) d (ρ N j) ∧ IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ G) := by
  intro σ E G a N j ha
  let v := (pullback.snd σ (e₀ r)).app (op ⦋0⦌) a
  have hv : r.app (op ⦋0⦌) ((e₁ r).app (op ⦋0⦌) v) = ComposableArrows.mk₀ N := ha
  have hx : (e₀ r).app (op ⦋0⦌) v = x := by
    have h := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := σ) (g := e₀ r)) _) a
    let t := (pullback.fst σ (e₀ r)).app (op ⦋0⦌) a
    have ht : t = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change σ.app (op ⦋0⦌) t = (e₀ r).app (op ⦋0⦌) v at h
    rw [ht, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const] at h
    exact h.symm
  obtain ⟨y, i, hi⟩ := hr.1 N _ (ρ N j) (isInert_ρ N j) _ hv
  have hi' : IsInertEdge r (SSet.yonedaEquiv.symm i.edge) := isInertEdge_iff.2
    ⟨N, _, ρ N j, isInert_ρ N j, hi.1, hi.2⟩
  obtain ⟨γ, hγ₀, hγs, hγt⟩ := exists_semiInertArrow_inertTargetProjection v i hi'
  let γ' : (Δ[1] : SSet.{u}) ⟶ E := pullback.lift (stdSimplex.isTerminalObj₀.from Δ[1]) γ (by
    rw [hγs, hx]
    exact SSet.comp_const _ _)
  have hγ'₀ : stdSimplex.δ 1 ≫ γ' = SSet.const a := by
    apply pullback.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, hγ₀, SSet.const_comp]
  have hγ't : γ' ≫ G = SSet.yonedaEquiv.symm i.edge := by
    rw [← Category.assoc, pullback.lift_snd, hγt]
  let d := Edge.mk' (SSet.yonedaEquiv γ')
  have hd : E.δ 1 (SSet.yonedaEquiv γ') = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hγ'₀, SSet.yonedaEquiv_const]
  let d' := d.ofEq hd rfl
  have hγe : SSet.yonedaEquiv.symm d'.edge = γ' := Equiv.symm_apply_apply _ _
  refine ⟨_, d', ?_, hγe.symm ▸ (hγ't.symm ▸ hi')⟩
  have hbase := congrArg (· ≫ r) hγ't
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp, show r.app (op ⦋1⦌) i.edge =
    ComposableArrows.mk₁ (ρ N j) from hi.1, ← hγe, SSet.yonedaEquiv_symm_comp] at hbase
  exact SSet.yonedaEquiv.symm.injective hbase

end InertTargetProjections

section NullSectionAlgebra

open HigherToposTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (IsInitial)


set_option maxHeartbeats 900000 in
/-- Restrict null-arrow diagrams along a simultaneous section of their source
and target evaluations. The resulting algebra is recovered strictly on the
canonical map from algebras together with a source vertex.
Compared with the evaluator in `exists_categoricalEquivalences_nullArrowPushforward`,
this also checks the inert conditions and identifies the strict value at a vertex. -/
theorem exists_algebraByNullSection
    {O C K P : SSet.{u}} {a b : K ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}}
    [O.Quasicategory] [C.Quasicategory]
    {q : C ⟶ O} {π : P ⟶ O}
    {ev : pullback π a ⟶ C} (hev : ev ≫ q = pullback.snd π a ≫ b)
    (t : O ⊗ O ⟶ K) (hta : t ≫ a = fst O O) (htb : t ≫ b = snd O O) :
    let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory F (fun v ↦ IsOperadMap r (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (HomotopyCategory.objEquiv v)).left)
    let Q := fullSubcategory P (fun v ↦ FiberPreservesInert r q K a b P π ev (HomotopyCategory.objEquiv v))
    let evAlg := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    ∃ g : (Q : SSet.{u}) ⟶ (Alg : SSet.{u}),
      (∀ (φ : (Alg : SSet.{u}) ⊗ O ⟶ (Q : SSet.{u}))
        (hf : φ ≫ Q.ι ≫ π = snd (Alg : SSet.{u}) O),
        baseChangeMap (r := φ ≫ Q.ι) ((Category.assoc _ _ _).trans hf) a ≫ ev =
          lift (pullback.snd _ _ ≫ b) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫ evAlg →
        φ ≫ g = fst (Alg : SSet.{u}) O) ∧
      ∀ (v : (Q : SSet.{u}) _⦋0⦌), ∃ j : O ⟶ pullback ((SSet.yonedaEquiv.symm v ≫ Q.ι) ≫ π) a,
        j ≫ pullback.snd _ _ ≫ b = 𝟙 O ∧
        j ≫ pullback.snd _ _ =
          lift (stdSimplex.isTerminalObj₀.from O ≫ (SSet.yonedaEquiv.symm v ≫ Q.ι) ≫ π) (𝟙 O) ≫ t ∧
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (g.app (op ⦋0⦌) v).val).left =
          j ≫ baseChangeMap (r := SSet.yonedaEquiv.symm v ≫ Q.ι) rfl a ≫ ev := by
  intro F Alg Q evAlg
  let D := (Q : SSet.{u})
  let pQ := Q.ι ≫ π
  let sec : O ⊗ D ⟶ K := lift (snd O D ≫ pQ) (fst O D) ≫ t
  have hsa : sec ≫ a = snd O D ≫ pQ := by
    rw [Category.assoc, hta, lift_fst]
  have hsb : sec ≫ b = fst O D := by
    rw [Category.assoc, htb, lift_snd]
  let l := pullback.lift (snd O D ≫ Q.ι) sec ((Category.assoc _ _ _).trans hsa.symm)
  let g₀ := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D).symm
    ⟨l ≫ ev, by
      change (l ≫ ev) ≫ q = fst O D ≫ 𝟙 O
      rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd, hsb, Category.comp_id]⟩
  have hg₀ : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D g₀).val = l ≫ ev :=
    congrArg Subtype.val ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D).apply_symm_apply _)
  have vertexEq (v : D _⦋0⦌) :
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (g₀.app (op ⦋0⦌) v)).left =
        lift (𝟙 O) (SSet.const v) ≫ l ≫ ev := by
    let e := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q)
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
    have hv := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk q)
      (SSet.yonedaEquiv.symm v) g₀
    rw [hg₀, SSet.yonedaEquiv_symm_comp] at hv
    have hV := overMappingSpaceVertexEquiv_symm_apply (Over.mk (𝟙 O)) (Over.mk q)
      (V (g₀.app (op ⦋0⦌) v))
    rw [Equiv.symm_apply_apply] at hV
    change (e Δ[0] (SSet.yonedaEquiv.symm (g₀.app (op ⦋0⦌) v))).val =
      fst O Δ[0] ≫ (V (g₀.app (op ⦋0⦌) v)).left at hV
    rw [hV, ← Category.assoc] at hv
    have hx := congrArg (lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) ≫ ·) hv
    rw [lift_fst_assoc, Category.id_comp] at hx
    change _ = lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) ≫
      (O ◁ SSet.yonedaEquiv.symm v) ≫ l ≫ ev at hx
    rw [← Category.assoc, lift_whiskerLeft,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const] at hx
    exact hx
  have hJ (v : D _⦋0⦌) :
      ∃ j : O ⟶ pullback ((SSet.yonedaEquiv.symm v ≫ Q.ι) ≫ π) a,
        j ≫ pullback.snd _ _ ≫ b = 𝟙 O ∧
        j ≫ pullback.snd _ _ =
          lift (stdSimplex.isTerminalObj₀.from O ≫ (SSet.yonedaEquiv.symm v ≫ Q.ι) ≫ π) (𝟙 O) ≫ t ∧
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (g₀.app (op ⦋0⦌) v)).left =
          j ≫ baseChangeMap (r := SSet.yonedaEquiv.symm v ≫ Q.ι) rfl a ≫ ev ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r (e ≫ j ≫ pullback.snd _ _ ≫ a) := by
    let k := lift (𝟙 O) (SSet.const v)
    let v' := SSet.yonedaEquiv.symm v ≫ Q.ι
    let j : O ⟶ pullback (v' ≫ π) a := pullback.lift
      (stdSimplex.isTerminalObj₀.from O) (k ≫ sec) (by
      change stdSimplex.isTerminalObj₀.from O ≫ (SSet.yonedaEquiv.symm v ≫ pQ) = _
      rw [Category.assoc _ sec a, hsa, lift_snd_assoc, ← Category.assoc,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const])
    refine ⟨j, ?_, ?_, ?_, fun e ↦ ?_⟩
    · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hsb, lift_fst]
    · rw [pullback.lift_snd]
      change k ≫ (lift (snd O D ≫ pQ) (fst O D) ≫ t) = _
      rw [← Category.assoc]
      congr 1
    · rw [vertexEq, ← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, lift_snd_assoc, Category.assoc, baseChangeMap_fst]
        change _ = (j ≫ pullback.fst (v' ≫ π) a) ≫ v'
        rw [pullback.lift_fst]
        dsimp only [v']
        rw [← Category.assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, baseChangeMap_snd, pullback.lift_snd]
    · rw [← Category.assoc j, pullback.lift_snd, Category.assoc k, hsa, lift_snd_assoc,
        SSet.const_comp, SSet.comp_const]
      exact isInertEdge_const r _
  have hg : Subcomplex.range g₀ ≤ Alg := range_le_fullSubcategory_of_vertices _ _ <| by
    intro v
    let V := overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (g₀.app (op ⦋0⦌) v)
    change IsOperadMap r (q ≫ r) V.left
    have hVq : V.left ≫ q = 𝟙 O := Over.w V
    refine ⟨by rw [← Category.assoc, hVq, Category.id_comp], fun e he ↦ ?_⟩
    obtain ⟨j, hj, -, hv, hInert⟩ := hJ v
    have h : FiberPreservesInert r q K a b P π ev v.val :=
      (mem_fullSubcategory_obj_zero _ _).1 v.property
    rw [hv, ← Category.assoc e]
    have hV : SSet.yonedaEquiv.symm v.val = SSet.yonedaEquiv.symm v ≫ Q.ι := by
      rw [SSet.yonedaEquiv_symm_comp]
      rfl
    let R (z : (Δ[0] : SSet.{u}) ⟶ P) : Prop :=
      ∀ d : (Δ[1] : SSet.{u}) ⟶ pullback (z ≫ π) a,
        IsInertEdge r (d ≫ pullback.snd _ _ ≫ a) →
        IsInertEdge r (d ≫ pullback.snd _ _ ≫ b) →
        IsInertEdge (q ≫ r) (d ≫ baseChangeMap (r := z) rfl a ≫ ev)
    have h' : R (SSet.yonedaEquiv.symm v.val) := h
    rw [hV] at h'
    exact h' (e ≫ j) (by rw [Category.assoc]; exact hInert e)
      (by rw [Category.assoc e j, hj, Category.comp_id]; exact he)
  let g : D ⟶ (Alg : SSet.{u}) := Subcomplex.lift g₀ hg
  have hgg : g ≫ Alg.ι = g₀ := Subcomplex.lift_ι _ _
  refine ⟨g, ?_, fun v ↦ ?_⟩
  · intro φ hf hfev
    apply (cancel_mono Alg.ι).1
    rw [Category.assoc, hgg]
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _).injective
    apply Subtype.ext
    rw [overMappingSpaceHomEquiv_naturality, overMappingSpaceHomEquiv_naturality, hg₀]
    let d := snd (Alg : SSet.{u}) O
    let m : O ⊗ ((Alg : SSet.{u}) ⊗ O) ⟶ pullback d a := pullback.lift (snd O _)
      (lift (snd O _ ≫ d) (fst O _) ≫ t)
      (by rw [Category.assoc, hta, lift_fst])
    have hmF : m ≫ pullback.fst d a = snd O _ := pullback.lift_fst _ _ _
    have hmS : m ≫ pullback.snd d a = lift (snd O _ ≫ d) (fst O _) ≫ t := pullback.lift_snd _ _ _
    have hm : (O ◁ φ) ≫ l = m ≫ baseChangeMap (r := φ ≫ Q.ι) ((Category.assoc _ _ _).trans hf) a := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc _ (snd O D),
          whiskerLeft_snd, Category.assoc _ _ Q.ι, Category.assoc _ _ (pullback.fst π a),
          baseChangeMap_fst, ← Category.assoc m, hmF]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, baseChangeMap_snd, hmS]
        dsimp only [sec]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [pQ]
          rw [Category.assoc, lift_fst, ← Category.assoc,
            whiskerLeft_snd, Category.assoc, hf, lift_fst]
        · rw [Category.assoc, lift_snd, whiskerLeft_fst, lift_snd]
    change (O ◁ φ) ≫ l ≫ ev = (O ◁ fst (Alg : SSet.{u}) O) ≫ evAlg
    rw [← Category.assoc, hm, Category.assoc, hfev, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, hmS, Category.assoc, htb,
        lift_snd, whiskerLeft_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, hmF, whiskerLeft_snd]
  · obtain ⟨j, hj, hS, h, -⟩ := hJ v
    refine ⟨j, hj, hS, ?_⟩
    have eq := ConcreteCategory.congr_hom (congr_app hgg (op ⦋0⦌)) v
    exact (congrArg (fun x ↦ (overMappingSpaceVertexEquiv _ _ x).left) eq).trans h

end NullSectionAlgebra

section InitialAlgebraImage

open HigherToposTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (IsInitial)


/-- Under a categorical equivalence out of a product, a vertex is in the
essential image of the initial-object subcategory exactly when its recovered
first coordinate is initial. -/
theorem mem_initialObjectImage_iff {A O P : SSet.{u}}
    [A.Quasicategory] [O.Quasicategory] [P.Quasicategory]
    (φ : A ⊗ O ⟶ P) (hφ : categoricalEquivalences φ) (g : P ⟶ A)
    (hg : φ ≫ g = fst A O) (v : P _⦋0⦌) :
    let T := fullSubcategory A (fun x ↦ IsInitial A (HomotopyCategory.objEquiv x))
    essentialImageProperty ((T.ι ▷ O) ≫ φ) (HomotopyCategory.mk v) ↔
      IsInitial A (g.app (op ⦋0⦌) v) := by
  intro T
  have hi {a b : A _⦋0⦌} (e : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
      IsInitial A a ↔ IsInitial A b := by
    rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
    exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e
  let : (A ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd A O)
  let : (mapHomotopyCategory φ).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hφ
  have hEss : (mapHomotopyCategory φ).EssSurj := inferInstance
  have hgφ (w : (A ⊗ O) _⦋0⦌) :
      g.app (op ⦋0⦌) (φ.app (op ⦋0⦌) w) = w.1 :=
    ConcreteCategory.congr_hom (congr_app hg _) w
  constructor
  · rintro ⟨w, ⟨e⟩⟩
    let z := HomotopyCategory.objEquiv w
    change HomotopyCategory.mk (((T.ι ▷ O) ≫ φ).app (op ⦋0⦌) z) ≅ HomotopyCategory.mk v at e
    have e' := (mapHomotopyCategory g).mapIso e
    change HomotopyCategory.mk (g.app _ (φ.app _ ((T.ι ▷ O).app _ z))) ≅
      HomotopyCategory.mk (g.app _ v) at e'
    rw [hgφ] at e'
    exact (hi e').1 ((mem_fullSubcategory_obj_zero _ _).1 z.1.property)
  · intro hv
    obtain ⟨w, ⟨e⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk v)
    let z := HomotopyCategory.objEquiv w
    change HomotopyCategory.mk (φ.app (op ⦋0⦌) z) ≅ HomotopyCategory.mk v at e
    have e' := (mapHomotopyCategory g).mapIso e
    change HomotopyCategory.mk (g.app _ (φ.app _ z)) ≅ HomotopyCategory.mk (g.app _ v) at e'
    rw [hgφ] at e'
    have hz := (hi e').2 hv
    let z' : ((T : SSet.{u}) ⊗ O) _⦋0⦌ :=
      (⟨z.1, (mem_fullSubcategory_obj_zero _ _).2 hz⟩, z.2)
    exact ⟨HomotopyCategory.mk z', ⟨e⟩⟩

end InitialAlgebraImage

end HigherAlgebra.Module
