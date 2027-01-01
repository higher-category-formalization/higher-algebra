module

public import HASpec.Ch03.S02.S02.I006
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open CategoryTheory Limits Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsEquivalenceEdge evalAtVertex nerveEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HABook

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ FinitePointed.nerve.{u}}

/-- In the naturality square for each inert projection the two horizontal
edges are coCartesian. Thus the unary component tests their common diagonal.
For arity zero the Segal test has no components. -/
private theorem unary_components {F G : O ⟶ C} (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad q) (hF : IsOperadMap r q F) (hG : IsOperadMap r q G)
    (H : SSet.Homotopy F G)
    (hover : ∀ x, SSet.yonedaEquiv.symm (homEdge H x).edge ≫ q =
      SSet.const (r.app (op ⦋0⦌) x))
    (hu : ∀ x, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsIso (homMk (homEdge H x))) (x : O _⦋0⦌) : IsIso (homMk (homEdge H x)) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨M, hx⟩ : ∃ M, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M :=
    nerveEquiv.symm.surjective _ |>.imp fun _ h ↦ h.symm
  have he : EdgeOver q (homEdge H x) (𝟙 M) := by
    apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
    rw [hover, hx]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm).symm
  choose z c hc using fun i ↦ hr.1 M _ (FinitePointed.ρ M i) (FinitePointed.isInert_ρ M i) x hx
  have liftMap {A : O ⟶ C} (hA : IsOperadMap r q A) (i) :
      IsCocartesianLift q ((c i).map A) (FinitePointed.ρ M i) := by
    have hi := (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hc i).1
    constructor
    · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hA.1, hi]
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hA.2 _ ⟨⟨_, _, _, hi, FinitePointed.isInert_ρ M i⟩, (hc i).2⟩).2
  choose d τ using fun i ↦ exists_compStruct (homEdge H x) ((c i).map G)
  apply (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
  refine nonempty_invStruct_of_isCocartesianEdge (p := q) _ ?_
    ⟨(Edge.InvStruct.invStructId _).ofEq (he.trans (nerve.σ₀_mk₀_eq M).symm).symm⟩
  refine (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1
    (by intro i; exact ⟨some i, rfl, fun j hj ↦ hj⟩) he (liftMap hG) (fun i ↦ (τ i).some)).2
    fun i ↦ ?_
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2
    ((homEdge_naturality H (c i)).trans (homMk_comp_homMk (τ i).some))
  have := hu (z i) (hc i).1.target
  exact (isCocartesianEdge_iff_of_compStruct σ (liftMap hF i).2).1
    (isCocartesianEdge_of_isIso_homMk q (homEdge H _))


omit [O.Quasicategory] [C.Quasicategory] in
private theorem evaluation_over {p : C ⟶ O} {Q : (O ⟶ C) → Prop}
    (γ : (Δ[1] : SSet.{u}) ⟶ (mapsOverSubcomplex (𝟙 O) p Q : SSet.{u})) (x : O _⦋0⦌) :
    (γ ≫ mapsOverEvaluation (𝟙 O) p Q x) ≫ p = SSet.const x := by
  obtain ⟨θ, hθ⟩ := exists_comp_fst_eq_mapsOverEvaluation
    (a := 𝟙 O) (p := p) (Q := Q) (v := x) (T := x) rfl
  rw [← hθ, Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]

private theorem all_components {p : C ⟶ O} (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad (p ≫ r))
    {a b : (mapsOverSubcomplex (𝟙 O) p (IsOperadMap (𝟙 O ≫ r) (p ≫ r)) : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (hu : ∀ x, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫
        mapsOverEvaluation (𝟙 O) p (IsOperadMap (𝟙 O ≫ r) (p ≫ r)) x)) (x : O _⦋0⦌) :
    IsIso (homMk (e.map (mapsOverEvaluation (𝟙 O) p (IsOperadMap (𝟙 O ≫ r) (p ≫ r)) x))) := by
  let Q := IsOperadMap (𝟙 O ≫ r) (p ≫ r)
  let j := mapsOverInclusion (𝟙 O) p Q
  let F := (functionSpaceVertexEquiv O C).symm (j.app (op ⦋0⦌) a)
  let G := (functionSpaceVertexEquiv O C).symm (j.app (op ⦋0⦌) b)
  have hF : IsOperadMap r (p ≫ r) F := by
    have h : IsOperadMap (𝟙 O ≫ r) (p ≫ r) F := prop_of_mapsOverSubcomplex (Q := Q) a
    rwa [Category.id_comp] at h
  have hG : IsOperadMap r (p ≫ r) G := by
    have h : IsOperadMap (𝟙 O ≫ r) (p ≫ r) G := prop_of_mapsOverSubcomplex (Q := Q) b
    rwa [Category.id_comp] at h
  let H := HigherToposTheory.functorSimplicialSetEdgeEquiv F G (Edge.mk (e.map j).edge
    (by
      rw [HigherToposTheory.functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        show functionSpaceVertexEquiv O C F = _ from Equiv.apply_symm_apply _ _]
      exact (e.map j).src_eq)
    (by
      rw [HigherToposTheory.functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        show functionSpaceVertexEquiv O C G = _ from Equiv.apply_symm_apply _ _]
      exact (e.map j).tgt_eq))
  have component (y : O _⦋0⦌) : SSet.yonedaEquiv.symm (homEdge H y).edge =
      SSet.yonedaEquiv.symm e.edge ≫ mapsOverEvaluation (𝟙 O) p Q y := by
    refine (homEdge_yoneda H y).trans ?_
    refine Eq.trans ?_ (Category.assoc (SSet.yonedaEquiv.symm e.edge) j (evalAtVertex y C))
    rw [HigherToposTheory.comp_evalAtVertex y (SSet.yonedaEquiv.symm e.edge ≫ j),
      SSet.yonedaEquiv_symm_comp]
    rfl
  apply (isEquivalenceEdge_edge_iff _).1
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← component]
  refine (isEquivalenceEdge_edge_iff _).2 (unary_components hr hq hF hG H ?_ ?_ x)
  · intro y
    rw [component, ← Category.assoc (SSet.yonedaEquiv.symm e.edge ≫ _) p r,
      evaluation_over, SSet.const_comp]
  · intro y hy
    apply (isEquivalenceEdge_edge_iff _).1
    rw [component]
    exact hu y hy

/-- Higher Algebra, Lemma 3.2.2.6. Evaluation at the colors detects
equivalences of algebras relative to a fibration of ∞-operads. -/
public theorem relativeAlgebraEquivalenceIffUnary : HASpec.relativeAlgebraEquivalenceIffUnary.{u} := by
  unfold HASpec.relativeAlgebraEquivalenceIffUnary
  intro inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration Fun map Alg one
    O C _ _ r p (hr : IsInfinityOperad r) (hq : IsInfinityOperad (p ≫ r))
    (hp : IsOperadFibration (p ≫ r) r p) A color γ
  let Q := IsOperadMap (𝟙 O ≫ r) (p ≫ r)
  let ev := mapsOverEvaluation (𝟙 O) p Q
  change (Δ[1] : SSet.{u}) ⟶ (mapsOverSubcomplex (𝟙 O) p Q : SSet.{u}) at γ
  have : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have : (mapsOverSubcomplex (𝟙 O) p Q : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex _ _ _
  change IsEquivalenceEdge γ ↔ ∀ x, r.app (op ⦋0⦌) x = one →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ pullback (p ≫ r) color,
      e ≫ pullback.fst _ _ = γ ≫ ev x ∧ IsEquivalenceEdge e
  constructor
  · intro h x hx
    have w : (γ ≫ ev x) ≫ p ≫ r = stdSimplex.isTerminalObj₀.from _ ≫ color := by
      rw [← Category.assoc (γ ≫ ev x), evaluation_over (Q := Q), SSet.const_comp, hx]
      exact (SSet.comp_const _ _).symm
    let e := pullback.lift _ _ w
    have he : e ≫ pullback.fst _ _ = γ ≫ ev x := pullback.lift_fst _ _ _
    refine ⟨e, he, ?_⟩
    have : InnerFibration (p ≫ r) :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
    have : (pullback (p ≫ r) color).Quasicategory := quasicategory_strictFiber (p := p ≫ r) one
    let d := Edge.mk' (SSet.yonedaEquiv e)
    have : IsIso (homMk (d.map (pullback.fst (p ≫ r) color))) := by
      apply (isEquivalenceEdge_edge_iff _).1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, show d.edge = SSet.yonedaEquiv e from rfl,
        Equiv.symm_apply_apply, he]
      exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h _
    exact isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback (p ≫ r) color) d
  · intro hu
    let d := Edge.mk' (SSet.yonedaEquiv γ)
    refine isIso_homMk_mapsOverSubcomplex (a := 𝟙 O) (p := p) (Q := Q) d
      (all_components hr hq d ?_)
    intro x hx
    obtain ⟨e, he, h⟩ := hu x hx
    change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv γ) ≫ ev x)
    rw [Equiv.symm_apply_apply, ← he]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h _

end HABook
