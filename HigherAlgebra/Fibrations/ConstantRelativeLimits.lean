module

public import HigherAlgebra.Fibrations.CocartesianEdgesOver
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter3.CartesianFibrationExtension
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
-- For the private lemmas `isRelativeLimitDiagram_iff_op` and `innerFibration_op`, which compare
-- relative limits with relative colimits in the opposite simplicial sets.
import all HigherAlgebra.Quasicategory.RelativeLimit

/-!
# Relative limits over constant diagrams

Let `f : X ⟶ S` be an inner fibration, `K` weakly contractible and `c : K◁ ⟶ X` a cone whose image
in `S` is constant. Suppose that `c` carries every edge of `K◁` to a coCartesian edge of
`X ×_S K◁`. Then `c` is a limit relative to `f` if `S` is an ∞-category or if `f` is a coCartesian
fibration.

The edges of `c` are equivalences in a fiber of `f`. If `S` is an ∞-category, then `c` and its image
in `S` are limits relative to the point, and the claim follows by cancellation. If `f` is a
coCartesian fibration, then we extend it, up to equivalence, along a map from `S` to an ∞-category.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S K : SSet.{u}}

private theorem innerFibration_point [X.Quasicategory] (p : X ⟶ Δ[0]) : InnerFibration p :=
  (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance

/-- A cone on a weakly contractible simplicial set is a colimit relative to the point if all its
edges are coCartesian over the point. -/
private theorem isRelativeColimitDiagram_point [X.Quasicategory] (hK : IsWeaklyContractible K)
    (p : X ⟶ Δ[0]) (c : simplicialRightCone K ⟶ X)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCocartesianEdge p (e ≫ c)) :
    IsRelativeColimitDiagram p c := by
  refine (isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
    ((isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
        stdSimplex.isTerminalObj₀)) hK _ fun e ↦ ?_).2 h
  have := h (e ≫ simplicialJoinInl K Δ[0])
  exact Category.assoc e _ _ ▸ this

/-- Let `q : X ⟶ S` be an inner fibration over an ∞-category and `K` weakly contractible. A cone
`c : K▷ ⟶ X` with constant image in `S` is a colimit relative to `q` if all its edges are
equivalences. -/
theorem isRelativeColimitDiagram_of_invStruct_of_comp_eq_const (q : X ⟶ S) [InnerFibration q]
    [S.Quasicategory] (hK : IsWeaklyContractible K) (s : S _⦋0⦌) (c : simplicialRightCone K ⟶ X)
    (hc : c ≫ q = SSet.const s)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K,
      Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ c))).InvStruct) :
    IsRelativeColimitDiagram q c := by
  have hX : X.Quasicategory := quasicategory_of_innerFibration q
  let τ : S ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hτ : InnerFibration τ := innerFibration_point τ
  have hτ' : InnerFibration (q ≫ τ) := innerFibration_point _
  have hcτ (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) :
      IsCocartesianEdge τ (e ≫ c ≫ q) := by
    rw [hc, SSet.comp_const]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const τ _)
  refine (isRelativeColimitDiagram_iff_comp q τ (isRelativeColimitDiagram_point hK τ _ hcτ)).2 ?_
  exact isRelativeColimitDiagram_point hK (q ≫ τ) c fun e ↦ (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct _ _ (h e))

/-- An edge that is coCartesian in the base change along a constant map is an equivalence. We state
this for the opposite edge. -/
private theorem nonempty_invStruct_opEdgeMap {B : SSet.{u}} (f : X ⟶ S) [InnerFibration f]
    (s : S _⦋0⦌) {e : (Δ[1] : SSet.{u}) ⟶ X} {k : (Δ[1] : SSet.{u}) ⟶ B}
    (h : IsCocartesianEdgeOver f (SSet.const s : B ⟶ S) e k) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (opEdgeMap e))).InvStruct := by
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have hq : (pullback f t).Quasicategory := quasicategory_of_innerFibration (pullback.snd f t)
  have he : e ≫ f = stdSimplex.isTerminalObj₀.from _ ≫ t := by
    rw [h.1, SSet.comp_const, SSet.comp_const]
  let a : (Δ[1] : SSet.{u}) ⟶ pullback f t := pullback.lift e _ he
  have hl : IsLocallyCocartesianEdge (pullback.snd f t) a := by
    rw [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback f t),
      pullback.lift_fst]
    exact h.isLocallyCocartesianEdge
  have hc : IsCartesianEdge (opFunctor.map (pullback.snd f t)) (opEdgeMap a) :=
    isCocartesianEdge_of_isLocallyCocartesianEdge ((isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
        stdSimplex.isTerminalObj₀)) hl
  have hqo : (pullback f t).op.Quasicategory := quasicategory_op
  have ht : IsTerminal (Δ[0] : SSet.{u}).op :=
    stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  have hi := (LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
    (opFunctor.map (pullback.snd f t)) ht (Edge.mk' (SSet.yonedaEquiv (opEdgeMap a)))).1 (by
      rw [Edge.mk'_edge, Equiv.symm_apply_apply]
      exact (isCartesianEdge_iff_shared _ _).1 hc)
  refine ⟨(hi.some.map (opFunctor.map (pullback.fst f t))).ofEq ?_⟩
  change (opFunctor.map (pullback.fst f t)).app _ (SSet.yonedaEquiv (opEdgeMap a)) = _
  rw [← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  rw [← opEdgeMap_comp, pullback.lift_fst]

private theorem nonempty_invStruct_oppositeLimitConeDiagram (f : X ⟶ S) [InnerFibration f]
    (s : S _⦋0⦌) (c : simplicialLeftCone K ⟶ X)
    (h : ∀ e, IsCocartesianEdgeOver f (SSet.const s) (e ≫ c) e)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K.op) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ oppositeLimitConeDiagram c))).InvStruct := by
  obtain ⟨e', he'⟩ : ∃ e', opEdgeMap e' = e ≫ (simplicialLeftConeOpIso K).inv :=
    ⟨_, opEdgeMap_unopEdge_self _⟩
  have he : e ≫ oppositeLimitConeDiagram c = opEdgeMap (e' ≫ c) := by
    rw [opEdgeMap_comp, he', Category.assoc]
    rfl
  rw [he]
  exact nonempty_invStruct_opEdgeMap f s (h e')

private theorem oppositeLimitConeDiagram_comp_eq_const {f : X ⟶ S} {s : S _⦋0⦌}
    {c : simplicialLeftCone K ⟶ X} (hc : c ≫ f = SSet.const s) :
    oppositeLimitConeDiagram c ≫ opFunctor.map f = SSet.const (opObjEquiv.symm s) := by
  rw [oppositeLimitConeDiagram, Category.assoc, ← Functor.map_comp, hc]
  rfl

/-- Let `f : X ⟶ S` be an inner fibration over an ∞-category and `K` weakly contractible. A cone
`c : K◁ ⟶ X` with constant image in `S` is a limit relative to `f` if its edges are coCartesian in
`X ×_S K◁`. -/
theorem isRelativeLimitDiagram_of_comp_eq_const (f : X ⟶ S) [InnerFibration f] [S.Quasicategory]
    (hK : IsWeaklyContractible K) (s : S _⦋0⦌) (c : simplicialLeftCone K ⟶ X)
    (hc : c ≫ f = SSet.const s) (h : ∀ e, IsCocartesianEdgeOver f (SSet.const s) (e ≫ c) e) :
    IsRelativeLimitDiagram f c := by
  have hS : S.op.Quasicategory := quasicategory_op
  have := innerFibration_op f
  exact (isRelativeLimitDiagram_iff_op f c).2
    (isRelativeColimitDiagram_of_invStruct_of_comp_eq_const (opFunctor.map f)
      ((isWeaklyContractible_op_iff K).2 hK) _ _ (oppositeLimitConeDiagram_comp_eq_const hc)
      (nonempty_invStruct_oppositeLimitConeDiagram f s c h))

/-- Let `f : X ⟶ S` be a coCartesian fibration over a simplicial set and `K` weakly contractible. A
cone `c : K◁ ⟶ X` with constant image in `S` is a limit relative to `f` if its edges are coCartesian
in `X ×_S K◁`. -/
theorem isRelativeLimitDiagram_of_comp_eq_const_of_isCocartesianFibration {f : X ⟶ S}
    (hf : IsCocartesianFibration f) (hK : IsWeaklyContractible K) (s : S _⦋0⦌)
    (c : simplicialLeftCone K ⟶ X) (hc : c ≫ f = SSet.const s)
    (h : ∀ e, IsCocartesianEdgeOver f (SSet.const s) (e ≫ c) e) : IsRelativeLimitDiagram f c := by
  have hg : IsCartesianFibration (opFunctor.map f) := hf
  have : InnerFibration f := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hf).1
  rw [isRelativeLimitDiagram_iff_op]
  let j : S.op ⟶ SSet.quasicategoryReplacement.obj S.op := SSet.quasicategoryReplacementUnit.app _
  have hj : SimplicialMap.IsCategoricalEquivalence j :=
    SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      (SSet.innerAnodyneExtensions_quasicategoryReplacementUnit S.op)
  obtain ⟨Y, q, hq, hqS, φ, hφ⟩ := hg.exists_extension_of_categoricalEquivalence hj
  have : InnerFibration q := hq.1
  have : (SSet.quasicategoryReplacement.obj S.op).Quasicategory := inferInstance
  let φ₀ : X.op ⟶ pullback q j := φ.left.hom
  have hφ₀ : φ₀ ≫ pullback.snd q j = opFunctor.map f :=
    congrArg MarkedSSet.Hom.hom (Over.w φ)
  let ψ : X.op ⟶ Y := φ₀ ≫ pullback.fst q j
  have hψ : ψ ≫ q = opFunctor.map f ≫ j := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hφ₀]
  let d : simplicialRightCone K.op ⟶ X.op := oppositeLimitConeDiagram c
  have hd : d ≫ opFunctor.map f = SSet.const (opObjEquiv.symm s) :=
    oppositeLimitConeDiagram_comp_eq_const hc
  refine isRelativeColimitDiagram_of_isCartesianEquivalence hg hqS φ hφ _
    (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback q j) _ ?_)
  have key : IsRelativeColimitDiagram q (d ≫ ψ) := by
    refine isRelativeColimitDiagram_of_invStruct_of_comp_eq_const q
      ((isWeaklyContractible_op_iff K).2 hK) (j.app _ (opObjEquiv.symm s)) _ ?_ fun e ↦ ?_
    · exact (Category.assoc d ψ q).trans ((congrArg (d ≫ ·) hψ).trans
        ((Category.assoc d _ j).symm.trans ((congrArg (· ≫ j) hd).trans (SSet.const_comp _ _))))
    · obtain ⟨I⟩ := nonempty_invStruct_oppositeLimitConeDiagram f s c h e
      refine ⟨(I.map ψ).ofEq ?_⟩
      change ψ.app _ (SSet.yonedaEquiv (e ≫ d)) = SSet.yonedaEquiv (e ≫ d ≫ ψ)
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
  exact (Category.assoc d φ₀ (pullback.fst q j)).symm ▸ key

end HigherAlgebra.Quasicategory
