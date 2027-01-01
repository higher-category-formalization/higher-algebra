module

public import HigherAlgebra.Module.NullArrowRestriction
import HigherAlgebra.Module.NullArrowReflection
import HigherAlgebra.Module.InertFiberObjects
import HigherAlgebra.Quasicategory.RelativeLimitPushforwardReflection
import all HigherAlgebra.Operad.AlgebraLimits.Reflection
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherAlgebra.Quasicategory.RelativeLimitRestriction
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherAlgebra.Operad.BifunctorEdges
import all HigherAlgebra.Operad.SemiInert
import HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import all HigherAlgebra.Operad.Generalized.InertProducts

/-!
# Relative limits of operadic modules

Limits over the restriction to null arrows are determined by evaluation at the identity of the
fixed unary source.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

noncomputable section

variable {O C K : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private abbrev sourceFiber {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) : SSet.{u} :=
  pullback (e₀ r) (SSet.const x : Δ[0] ⟶ O)

private abbrev nullSourceFiber {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) : SSet.{u} :=
  pullback ((nullArrows r).ι ≫ e₀ r) (SSet.const x : Δ[0] ⟶ O)

private abbrev sourceFiberMap (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    sourceFiber r x ⟶ (KO r : SSet.{u}) :=
  pullback.fst (e₀ r) (SSet.const x : Δ[0] ⟶ O)

private abbrev nullSourceFiberMap (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    nullSourceFiber r x ⟶ (nullArrows r : SSet.{u}) :=
  pullback.fst ((nullArrows r).ι ≫ e₀ r) (SSet.const x : Δ[0] ⟶ O)

private def nullSourceFiberInclusion (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    nullSourceFiber r x ⟶ sourceFiber r x :=
  pullback.map ((nullArrows r).ι ≫ e₀ r) (SSet.const x : Δ[0] ⟶ O) (e₀ r)
    (SSet.const x : Δ[0] ⟶ O) (nullArrows r).ι (𝟙 _) (𝟙 _) (by simp) (by simp)

omit [O.Quasicategory] in
private theorem nullSourceFiberInclusion_fst (x : O _⦋0⦌) :
    nullSourceFiberInclusion r x ≫ sourceFiberMap r x =
      nullSourceFiberMap r x ≫ (nullArrows r).ι := pullback.lift_fst _ _ _

omit [O.Quasicategory] in
private theorem exists_reflection_sourceFiber
    (H : ReflectionHomotopy (nullArrows r).ι)
    (hH : H.homotopy ≫ e₀ r = fst _ _ ≫ e₀ r) (x : O _⦋0⦌) :
    ∃ Hx : ReflectionHomotopy (nullSourceFiberInclusion r x),
      Hx.homotopy ≫ sourceFiberMap r x = sourceFiberMap r x ▷ Δ[1] ≫ H.homotopy := by
  let D := sourceFiber r x
  let N := nullSourceFiber r x
  let j := sourceFiberMap r x
  let i := nullSourceFiberInclusion r x
  let n := nullSourceFiberMap r x
  let x₀ : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  let s := pullback.snd (e₀ r) x₀
  let t := pullback.snd ((nullArrows r).ι ≫ e₀ r) x₀
  have hi : i ≫ j = n ≫ (nullArrows r).ι := nullSourceFiberInclusion_fst x
  have hs : j ≫ e₀ r = s ≫ x₀ := pullback.condition
  have ht : i ≫ s = t := by simp [i, s, t, x₀, nullSourceFiberInclusion]
  have hR : H.retraction ≫ (nullArrows r).ι ≫ e₀ r = e₀ r := by
    rw [← reassoc_of% H.ι₁_homotopy, hH, ι₁_fst_assoc]
  let F : D ⊗ Δ[1] ⟶ (KO r : SSet.{u}) := j ▷ Δ[1] ≫ H.homotopy
  let s' := fst D Δ[1] ≫ s
  let L : D ⊗ Δ[1] ⟶ D := pullback.lift F s' (by
    dsimp only [F, s']
    rw [Category.assoc, hH, whiskerRight_fst_assoc, hs, Category.assoc])
  let R : D ⟶ N := pullback.lift (j ≫ H.retraction) s (by rw [Category.assoc, hR, hs])
  have L₀ : ι₀ ≫ L = 𝟙 D := by
    apply pullback.hom_ext
    · change ι₀ ≫ L ≫ j = 𝟙 _ ≫ j
      rw [show L ≫ j = j ▷ Δ[1] ≫ H.homotopy from pullback.lift_fst _ _ _, ι₀_comp_assoc,
        H.ι₀_homotopy, Category.comp_id, Category.id_comp]
    · change ι₀ ≫ L ≫ s = 𝟙 _ ≫ s
      rw [show L ≫ s = s' from pullback.lift_snd _ _ _, Category.id_comp]
      exact ι₀_fst_assoc D s
  have L₁ : ι₁ ≫ L = R ≫ i := by
    apply pullback.hom_ext
    · change ι₁ ≫ L ≫ j = R ≫ i ≫ j
      rw [show L ≫ j = j ▷ Δ[1] ≫ H.homotopy from pullback.lift_fst _ _ _, ι₁_comp_assoc,
        H.ι₁_homotopy, hi, ← Category.assoc R,
        show R ≫ n = j ≫ H.retraction from pullback.lift_fst _ _ _, Category.assoc]
    · change ι₁ ≫ L ≫ s = R ≫ i ≫ s
      rw [show L ≫ s = s' from pullback.lift_snd _ _ _, ht,
        show R ≫ t = s from pullback.lift_snd _ _ _]
      exact ι₁_fst_assoc D s
  have LN : i ▷ Δ[1] ≫ L = fst _ _ ≫ i := by
    apply pullback.hom_ext
    · change i ▷ Δ[1] ≫ L ≫ j = fst _ _ ≫ i ≫ j
      rw [show L ≫ j = j ▷ Δ[1] ≫ H.homotopy from pullback.lift_fst _ _ _, ← comp_whiskerRight_assoc,
        hi, comp_whiskerRight_assoc, H.whiskerRight_homotopy, whiskerRight_fst_assoc]
    · change i ▷ Δ[1] ≫ L ≫ s = fst _ _ ≫ i ≫ s
      rw [show L ≫ s = s' from pullback.lift_snd _ _ _]
      exact whiskerRight_fst_assoc _ _ _
  exact ⟨⟨R, L, L₀, L₁, LN⟩, pullback.lift_fst _ _ _⟩

private abbrev fiberTarget (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    sourceFiber r x ⟶ O :=
  sourceFiberMap r x ≫ e₁ r

private abbrev preservesFiberInert (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (x : O _⦋0⦌) (F : sourceFiber r x ⟶ C) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x, IsInertEdgeKO r (e ≫ sourceFiberMap r x) →
    IsInertEdge (q ≫ r) (e ≫ F)

/-- A cone in the source fiber lifting an inert partition of the target. -/
private structure IsFiberInertDecomposition {J : Type u} {x : O _⦋0⦌}
    (d : simplicialLeftCone (nerve (Discrete J)) ⟶ sourceFiber r x) : Prop where
  inertLeg (j : J) : IsInertEdgeKO r (discreteConeLeg j ≫ d ≫ sourceFiberMap r x)
  partition :
    ∃ (N : FinitePointed.{u}) (N' : J → FinitePointed.{u}) (g : ∀ j, N ⟶ N' j),
      FinitePointed.IsInertPartition g ∧
      (d ≫ fiberTarget r x ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex _) =
        ComposableArrows.mk₀ N ∧
      ∀ j, discreteConeLeg j ≫ d ≫ fiberTarget r x ≫ r = nerveEdge (g j)

private theorem IsFiberInertDecomposition.isRelativeLimitDiagram
    {J : Type u} {x : O _⦋0⦌} {d : simplicialLeftCone (nerve (Discrete J)) ⟶ sourceFiber r x}
    (h : IsFiberInertDecomposition d)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (F : sourceFiber r x ⟶ C) (hF : F ≫ q = fiberTarget r x) (hi : preservesFiberInert r q x F) :
    IsRelativeLimitDiagram q (d ≫ F) := by
  obtain ⟨N, N', g, hg, hx, hlegs⟩ := h.partition
  obtain ⟨α, hα⟩ := hg.exists_equiv
  refine hq.isRelativeLimitDiagram_of_isInertEdge
    (x := (d ≫ F).app (op ⦋0⦌) (simplicialLeftConeVertex _)) hc.1 hc.2.1 hr.1 hr.2.1 α hα ?_ ?_ ?_ ?_
  · change (d ≫ F ≫ q ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex _) = _
    rw [← Category.assoc F, hF]
    exact hx
  · exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_const, simplicialLeftConeVertex, SSet.yonedaEquiv_comp])
  · intro j
    simpa only [Category.assoc] using hi (discreteConeLeg j ≫ d)
      (by simpa only [Category.assoc] using h.inertLeg j)
  · intro j
    simp only [Category.assoc]
    rw [← Category.assoc F, hF, hlegs]

private theorem isArrowLimitDiagram_of_inertDecompositions
    {J : Type u} {x : O _⦋0⦌} {H : ReflectionHomotopy (nullSourceFiberInclusion r x)}
    {d : simplicialLeftCone (nerve (Discrete J)) ⟶ sourceFiber r x}
    (hd : IsFiberInertDecomposition d)
    (hR : IsFiberInertDecomposition (d ≫ H.retraction ≫ nullSourceFiberInclusion r x))
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (F : sourceFiber r x ⟶ C) (hF : F ≫ q = fiberTarget r x) (hi : preservesFiberInert r q x F) :
    IsArrowLimitDiagram q (d ▷ Δ[1] ≫ H.homotopy ≫ F) := by
  refine isArrowLimitDiagram_of_ends hq.2 ?_ ?_
  · rw [ι₀_comp_assoc, reassoc_of% H.ι₀_homotopy]
    exact hd.isRelativeLimitDiagram hr hc hq F hF hi
  · rw [ι₁_comp_assoc, reassoc_of% H.ι₁_homotopy]
    simpa only [Category.assoc] using hR.isRelativeLimitDiagram hr hc hq F hF hi

private abbrev arrowAt (x : O _⦋0⦌) (a : (sourceFiber r x) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ O :=
  (functionSpaceVertexEquiv Δ[1] O).symm ((sourceFiberMap r x).app (op ⦋0⦌) a).val

omit [O.Quasicategory] in
private theorem sourceFiber_source (x : O _⦋0⦌) :
    sourceFiberMap r x ≫ e₀ r = SSet.const x := by
  rw [pullback.condition, SSet.comp_const]

private theorem const_at_vertex {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
  exact ConcreteCategory.congr_hom (B.map_id _) b

omit [O.Quasicategory] in
private theorem source_arrowAt (x : O _⦋0⦌) (a : (sourceFiber r x) _⦋0⦌) :
    edgeSource (arrowAt x a) = x := by
  rw [edgeSource, ← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  change (sourceFiberMap r x ≫ e₀ r).app (op ⦋0⦌) a = x
  rw [sourceFiber_source, const_at_vertex]

omit [O.Quasicategory] in
private theorem target_arrowAt (x : O _⦋0⦌) (a : (sourceFiber r x) _⦋0⦌) :
    edgeTarget (arrowAt x a) = (fiberTarget r x).app (op ⦋0⦌) a := by
  rw [edgeTarget, ← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  rfl

private abbrev unaryFiber (r : O ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  pullback r (SSet.const (nerveVertex (FinitePointed.obj 1)) : Δ[0] ⟶ FinitePointed.nerve)

private theorem isEquivalenceEdge_of_over_unary_id [KanComplex (unaryFiber r)]
    (e : (Δ[1] : SSet.{u}) ⟶ O) (he : e ≫ r = nerveEdge (𝟙 (FinitePointed.obj 1))) :
    IsEquivalenceEdge e := by
  let v : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (nerveVertex (FinitePointed.obj 1))
  let g : (Δ[1] : SSet.{u}) ⟶ unaryFiber r :=
    pullback.lift e (stdSimplex.isTerminalObj₀.from _) (by
      rw [he, SSet.comp_const]
      exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm)
  have hg : g ≫ pullback.fst r v = e := pullback.lift_fst _ _ _
  have h :=
    HigherToposTheory.RTopPullbacks.isIso_homMk_of_map_edge
      (pullback.fst r v) (SSet.yonedaEquiv g) (𝟙 ⦋1⦌)
  have hMap : O.map (𝟙 ⦋1⦌).op ((pullback.fst r v).app (op ⦋1⦌) (SSet.yonedaEquiv g)) =
      SSet.yonedaEquiv e := by
    have hId : O.map (𝟙 ⦋1⦌).op = 𝟙 (O.obj (op ⦋1⦌)) := by
      rw [op_id]
      exact O.map_id _
    rw [hId, ConcreteCategory.id_apply, ← SSet.yonedaEquiv_comp, hg]
  change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))
  exact hMap ▸ h

private theorem semiInertEdgeMap_of_isEquivalenceEdge (e : (Δ[1] : SSet.{u}) ⟶ O)
    (he : IsEquivalenceEdge e) : SemiInertEdgeMap r e := by
  have hi := isInertEdge_of_isEquivalenceEdge (p := r) he
  obtain ⟨A, B, f, hf, hfi⟩ := hi.1
  refine ⟨⟨A, B, f, hf, fun i a b ha hb ↦ (hfi i).unique ha hb⟩,
    fun σ h₂ h₀ _ ↦ isInertEdge_of_simplex σ (h₂.symm ▸ hi) h₀⟩

/-- A triangle completing the arrow at a vertex of the source fiber gives an edge of that fiber. -/
private theorem exists_fiberEdge_of_triangle
    {x : O _⦋0⦌} (a : (sourceFiber r x) _⦋0⦌)
    {y : O _⦋0⦌} (t : Edge ((fiberTarget r x).app (op ⦋0⦌) a) y) (f : Edge x y)
    (h : HomotopyCategory.homMk (Edge.mk (SSet.yonedaEquiv (arrowAt x a))
      (by rw [edge_δ_one]; exact source_arrowAt x a) (by rw [edge_δ_zero]; exact target_arrowAt x a)) ≫
        HomotopyCategory.homMk t = HomotopyCategory.homMk f)
    (hf : SemiInertEdgeMap r (SSet.yonedaEquiv.symm f.edge)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x,
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const a ∧
      e ≫ fiberTarget r x = SSet.yonedaEquiv.symm t.edge ∧
      arrowAt x (edgeTarget e) = SSet.yonedaEquiv.symm f.edge := by
  let a' : Edge x ((fiberTarget r x).app (op ⦋0⦌) a) :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x a)) (by rw [edge_δ_one]; exact source_arrowAt x a)
      (by rw [edge_δ_zero]; exact target_arrowAt x a)
  have ha' : SSet.yonedaEquiv.symm a'.edge = arrowAt x a := SSet.yonedaEquiv.symm_apply_apply _
  obtain ⟨σ, hσ⟩ := SliceClassification.exists_square_of_comp_eq a' (Edge.id x) t f
    (by rwa [HomotopyCategory.homMk_id, Category.id_comp])
  let E := curry σ
  have h₀ : E ≫ evalAtVertex v0 O = SSet.const x := by
    rw [comp_evalAtVertex, show uncurry E = σ from uncurry_curry _, ← hσ.top,
      ← const_eq_yonedaEquiv_symm_edgeId]
  have h₁ : E ≫ evalAtVertex v1 O = SSet.yonedaEquiv.symm t.edge := by
    rw [comp_evalAtVertex, show uncurry E = σ from uncurry_curry _, ← hσ.bottom]
  have eval (i : Fin 2) :
      (functionSpaceVertexEquiv Δ[1] O).symm (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, show uncurry E = σ from uncurry_curry _]
  have hsrc : edgeSource E = ((sourceFiberMap r x).app (op ⦋0⦌) a).val := by
    apply (functionSpaceVertexEquiv Δ[1] O).symm.injective
    rw [edgeSource, eval, ← hσ.left, ha']
  have htgt : (functionSpaceVertexEquiv Δ[1] O).symm (edgeTarget E) = SSet.yonedaEquiv.symm f.edge := by
    rw [edgeTarget, eval, ← hσ.right]
  have hrange : Subcomplex.range E ≤ KO r := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (edgeSource E))
      rw [hsrc]
      exact (mem_fullSubcategory_obj_zero _ _).1 ((sourceFiberMap r x).app (op ⦋0⦌) a).property
    · change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (edgeTarget E))
      rw [htgt]
      exact hf
  let E' := Subcomplex.lift E hrange
  have hE' : E' ≫ (KO r).ι = E := Subcomplex.lift_ι _ _
  let l : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x :=
    pullback.lift E' (stdSimplex.isTerminalObj₀.from _) (by
      rw [e₀, reassoc_of% hE', h₀, SSet.comp_const])
  have hl : l ≫ sourceFiberMap r x ≫ (KO r).ι = E := by
    rw [← Category.assoc, pullback.lift_fst, hE']
  refine ⟨l, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply (cancel_mono (KO r).ι).1
      simp only [Category.assoc]
      rw [hl, SSet.const_comp, stdSimplex.δ_one_eq_const, SSet.const_comp]
      exact congrArg SSet.const hsrc
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · change l ≫ sourceFiberMap r x ≫ (KO r).ι ≫ evalAtVertex v1 O = _
    rw [reassoc_of% hl, h₁]
  · change (functionSpaceVertexEquiv Δ[1] O).symm (edgeTarget (l ≫ sourceFiberMap r x ≫ (KO r).ι)) = _
    rw [hl]
    exact htgt

private theorem exists_projection_in_sourceFiber [KanComplex (unaryFiber r)]
    (hr : IsInfinityOperad r) {x : O _⦋0⦌} (a : (sourceFiber r x) _⦋0⦌)
    {N : FinitePointed.{u}} {f : FinitePointed.obj 1 ⟶ N}
    (hf : arrowAt x a ≫ r = nerveEdge f) (j : ULift.{u} (Fin N.arity)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x,
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const a ∧
      IsInertEdgeKO r (e ≫ sourceFiberMap r x) ∧
      (e ≫ fiberTarget r x) ≫ r = nerveEdge (FinitePointed.ρ N j) ∧
      arrowAt x (edgeTarget e) ≫ r = nerveEdge (f ≫ FinitePointed.ρ N j) := by
  let a' : Edge x ((fiberTarget r x).app (op ⦋0⦌) a) :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x a)) (by rw [edge_δ_one]; exact source_arrowAt x a)
      (by rw [edge_δ_zero]; exact target_arrowAt x a)
  have ha' : SSet.yonedaEquiv.symm a'.edge = arrowAt x a := SSet.yonedaEquiv.symm_apply_apply _
  have ha : EdgeOver r a' f := (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rw [ha']; exact hf)
  obtain ⟨y, t, ht⟩ := hr.1 _ _ (FinitePointed.ρ N j) (FinitePointed.isInert_ρ _ _) _ ha.target
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct a' t
  let d' := SSet.yonedaEquiv.symm d.edge
  have hd : d' ≫ r = nerveEdge (f ≫ FinitePointed.ρ N j) :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).2 (ha.comp τ ht.1)
  have hdSemi : SemiInertEdgeMap r d' := by
    by_cases h : f.toFun (some ⟨0⟩) = some j
    · have hg : f ≫ FinitePointed.ρ N j = 𝟙 (FinitePointed.obj 1) := by
        apply Pointed.Hom.ext
        funext z
        cases z with
        | none => exact (f ≫ FinitePointed.ρ N j).map_point
        | some i =>
          have hi : i = (⟨0⟩ : ULift (Fin 1)) := Subsingleton.elim _ _
          rw [hi]
          exact (FinitePointed.comp_ρ_toFun_eq_some_iff f j ⟨0⟩ _).2 h
      rw [hg] at hd
      exact semiInertEdgeMap_of_isEquivalenceEdge d' (isEquivalenceEdge_of_over_unary_id d' hd)
    · refine semiInertEdgeMap_of_isNullEdge hr ⟨_, _, _, hd, fun z ↦ ?_⟩
      cases z with
      | none => exact (f ≫ FinitePointed.ρ N j).map_point
      | some i =>
        have hi : i = (⟨0⟩ : ULift (Fin 1)) := Subsingleton.elim _ _
        rw [hi]
        by_contra hn
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
        exact h ((FinitePointed.comp_ρ_toFun_eq_some_iff f j k _).1 hk)
  obtain ⟨e, he, he₁, hev⟩ := exists_fiberEdge_of_triangle a t d
    (HomotopyCategory.homMk_comp_homMk τ) hdSemi
  refine ⟨e, he, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, sourceFiber_source, SSet.comp_const]
    exact HigherAlgebra.Operad.isInertEdge_const r x
  · change IsInertEdge r (e ≫ fiberTarget r x)
    rw [he₁]
    exact isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ _ _, ht⟩
  · rw [he₁]
    exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 ht.1
  · rw [hev, hd]

private def DeletesImage {M N B : FinitePointed.{u}} (f : M ⟶ N) (b : N ⟶ B) : Prop :=
  ∀ j : ULift.{u} (Fin N.arity), b.toFun (some j) = none ↔
    ∃ i : ULift.{u} (Fin M.arity), f.toFun (some i) = some j

private structure IsFiberDeletion {x : O _⦋0⦌}
    (H : ReflectionHomotopy (nullSourceFiberInclusion r x)) : Prop where
  inert (a : (sourceFiber r x) _⦋0⦌) : IsInertEdgeKO r (H.unit a ≫ sourceFiberMap r x)
  image (a : (sourceFiber r x) _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N)
    (hf : arrowAt x a ≫ r = nerveEdge f) :
    ∃ (B : FinitePointed.{u}) (b : N ⟶ B),
      H.unit a ≫ fiberTarget r x ≫ r = nerveEdge b ∧ DeletesImage f b

private theorem edgeTarget_unit {Y N : SSet.{u}} {i : N ⟶ Y}
    (H : ReflectionHomotopy i) (a : Y _⦋0⦌) :
    edgeTarget (H.unit a) = (H.retraction ≫ i).app (op ⦋0⦌) a := by
  have h := ConcreteCategory.congr_hom (congr_app H.ι₁_homotopy (op ⦋0⦌)) a
  change H.homotopy.app (op ⦋0⦌)
    (a, (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Y ⟶ Δ[1]).app (op ⦋0⦌) a) = _ at h
  rw [const_at_vertex] at h
  change H.homotopy.app (op ⦋0⦌)
    ((SSet.const a : Δ[1] ⟶ Y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
      stdSimplex.obj₀Equiv.symm 1) = _
  rw [const_at_vertex]
  exact h

private theorem exists_deletion_sourceFiber (hr : IsInfinityOperad r) (x : O _⦋0⦌) :
    ∃ (H : ReflectionHomotopy (nullArrows r).ι) (F : ReflectionHomotopy (nullSourceFiberInclusion r x)),
      H.homotopy ≫ e₀ r = fst _ _ ≫ e₀ r ∧
      F.homotopy ≫ sourceFiberMap r x = sourceFiberMap r x ▷ Δ[1] ≫ H.homotopy ∧
      IsFiberDeletion F := by
  obtain ⟨H, hH, hi⟩ := exists_nullArrowReflection hr
  obtain ⟨F, hF⟩ := exists_reflection_sourceFiber H hH x
  have he (a : (sourceFiber r x) _⦋0⦌) :
      F.unit a ≫ sourceFiberMap r x = H.unit ((sourceFiberMap r x).app (op ⦋0⦌) a) := by
    rw [ReflectionHomotopy.unit, Category.assoc, hF, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp, ReflectionHomotopy.unit]
  refine ⟨H, F, hH, hF, ⟨fun a ↦ (he a).symm ▸ (hi _).1, fun a M N f hf ↦ ?_⟩⟩
  obtain ⟨a', B, b, ha', hb, hdel⟩ := (hi ((sourceFiberMap r x).app (op ⦋0⦌) a)).2
  let Q (z : Arrow FinitePointed.{u}) : Prop :=
    ∃ (B : FinitePointed.{u}) (b : z.right ⟶ B),
      F.unit a ≫ fiberTarget r x ≫ r = nerveEdge b ∧ DeletesImage z.hom b
  change Q (Arrow.mk f)
  change arrowAt x a ≫ r = nerveEdge a'.hom at ha'
  have hEq : Arrow.mk a'.hom = Arrow.mk f := ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective (ha'.symm.trans hf))
  rw [← hEq]
  refine ⟨B, b, ?_, hdel⟩
  calc
    F.unit a ≫ fiberTarget r x ≫ r = ((F.unit a ≫ sourceFiberMap r x) ≫ e₁ r) ≫ r := by
      simp only [fiberTarget, Category.assoc]
    _ = _ := (congrArg (fun u ↦ (u ≫ e₁ r) ≫ r) (he a)).trans hb

private theorem isInert_of_over_nerveEdge {Y : SSet.{u}} [Y.Quasicategory]
    {p : Y ⟶ FinitePointed.nerve.{u}} {e : (Δ[1] : SSet.{u}) ⟶ Y}
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hi : IsInertEdge p e) (he : e ≫ p = nerveEdge f) :
    FinitePointed.IsInert f := by
  obtain ⟨⟨M', N', g, hg, hi⟩, _⟩ := hi
  have hEq : Arrow.mk g = Arrow.mk f := ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective (hg.symm.trans he))
  change FinitePointed.IsInert (Arrow.mk f).hom
  exact hEq ▸ (show FinitePointed.IsInert (Arrow.mk g).hom from hi)

open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)

/-- Reflection sends an inert leg in the source fiber to an inert leg. The finite pointed
projections on the two sides satisfy the naturality square. -/
private theorem exists_reflectedProjection {x : O _⦋0⦌}
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x)
    (he : IsInertEdgeKO r (e ≫ sourceFiberMap r x))
    {M N M' N' : FinitePointed.{u}} (k : M ⟶ N) (b : M ⟶ M') (b' : N ⟶ N')
    (hk : e ≫ fiberTarget r x ≫ r = nerveEdge k)
    (hb : H.unit (edgeSource e) ≫ fiberTarget r x ≫ r = nerveEdge b)
    (hb' : H.unit (edgeTarget e) ≫ fiberTarget r x ≫ r = nerveEdge b') :
    ∃ g : M' ⟶ N',
      (e ≫ H.retraction ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x) ≫ r = nerveEdge g ∧
      k ≫ b' = b ≫ g ∧
      IsInertEdgeKO r (e ≫ H.retraction ≫ nullSourceFiberInclusion r x ≫ sourceFiberMap r x) := by
  let D := sourceFiber r x
  let L := H.retraction ≫ nullSourceFiberInclusion r x
  let t := fiberTarget r x
  let G : SSet.Homotopy t (L ≫ t) :=
    { h := H.homotopy ≫ t
      h₀ := by rw [reassoc_of% H.ι₀_homotopy]; rfl
      h₁ := by rw [reassoc_of% H.ι₁_homotopy]; rfl
      rel := by
        ext d ⟨w, _⟩
        exact w.property.elim }
  let E : Edge (edgeSource e) (edgeTarget e) := Edge.mk (SSet.yonedaEquiv e)
    (edge_δ_one e) (edge_δ_zero e)
  have EE : SSet.yonedaEquiv.symm E.edge = e := SSet.yonedaEquiv.symm_apply_apply _
  have ev (v : D _⦋0⦌) : SSet.yonedaEquiv.symm (homEdge G v).edge = H.unit v ≫ t := by
    rw [homEdge_yoneda]
    change lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.homotopy ≫ t =
      (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.homotopy) ≫ t
    exact (Category.assoc _ _ _).symm
  have e₀' : SSet.yonedaEquiv.symm (E.map t).edge = e ≫ t := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, EE]
  have e₁' : SSet.yonedaEquiv.symm (E.map (L ≫ t)).edge = e ≫ L ≫ t := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, EE]
  have hk' : EdgeOver r (E.map t) k := (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by
    rw [e₀', Category.assoc]
    exact hk)
  have hb₀ : EdgeOver r (homEdge G (edgeSource e)) b :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rw [ev, Category.assoc]; exact hb)
  have hb₁ : EdgeOver r (homEdge G (edgeTarget e)) b' :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rw [ev, Category.assoc]; exact hb')
  obtain ⟨g, hg⟩ := exists_edgeOver (E.map (L ≫ t)) hb₀.target hb₁.target
  have hg₁ := (symm_edge_comp_eq_nerveEdge_iff _ _).2 hg
  rw [e₁'] at hg₁
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct (E.map t) (homEdge G (edgeTarget e))
  obtain ⟨τ'⟩ := nonempty_compStruct_iff.2 ((homEdge_naturality G E).symm.trans (homMk_comp_homMk τ))
  have w := (hk'.comp τ hb₁).unique (hb₀.comp τ' hg)
  refine ⟨g, hg₁, w, ⟨?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, sourceFiber_source, SSet.comp_const,
      SSet.comp_const, SSet.comp_const]
    exact HigherAlgebra.Operad.isInertEdge_const r x
  · have ei₀ : IsInertEdge r (e ≫ t) := he.2
    have ui (a : D _⦋0⦌) : IsInertEdge r (H.unit a ≫ t) := (hH.inert a).2
    have hkI : FinitePointed.IsInert k := isInert_of_over_nerveEdge ei₀ (by rwa [Category.assoc])
    have hbI : FinitePointed.IsInert b :=
      isInert_of_over_nerveEdge (ui (edgeSource e)) ((Category.assoc _ _ _).trans hb)
    have hb'I : FinitePointed.IsInert b' :=
      isInert_of_over_nerveEdge (ui (edgeTarget e)) ((Category.assoc _ _ _).trans hb')
    have hgI : FinitePointed.IsInert g := (HigherAlgebra.Operad.compare_fibers hbI g).2.1
      (w ▸ hkI.comp hb'I)
    have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
    have hlong : IsCocartesianEdge r (SSet.yonedaEquiv.symm d.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ (e₀'.symm ▸ ei₀.2)).1
        ((ev _).symm ▸ (ui _).2)
    have hlast := (isCocartesianEdge_iff_of_compStruct τ' ((ev _).symm ▸ (ui _).2)).2 hlong
    change IsInertEdge r (e ≫ L ≫ t)
    exact ⟨⟨_, _, g, hg₁, hgI⟩, e₁' ▸ hlast⟩

/-- Naturality and deletion imply that the projected target legs form a partition. -/
private theorem isInertPartition_of_delete {M : FinitePointed.{u}}
    {f : FinitePointed.obj 1 ⟶ M} {B : FinitePointed.{u}} {b : M ⟶ B}
    {B' : ULift.{u} (Fin M.arity) → FinitePointed.{u}}
    {d : ∀ j, FinitePointed.obj 1 ⟶ B' j} {g : ∀ j, B ⟶ B' j}
    (hb : FinitePointed.IsInert b) (hdel : DeletesImage f b)
    (hd : ∀ j, DeletesImage (f ≫ FinitePointed.ρ M j) (d j))
    (hg : ∀ j, FinitePointed.IsInert (g j))
    (hw : ∀ j, FinitePointed.ρ M j ≫ d j = b ≫ g j) :
    FinitePointed.IsInertPartition g := by
  refine ⟨hg, fun i ↦ ?_⟩
  obtain ⟨v, hv, _⟩ := hb i
  obtain ⟨j, rfl⟩ : ∃ j, v = some j := by
    cases v with
    | none => exact absurd (b.map_point.symm.trans hv) (Option.some_ne_none _).symm
    | some j => exact ⟨j, rfl⟩
  have hnot : ¬ ∃ n : ULift.{u} (Fin 1), f.toFun (some n) = some j :=
    fun h ↦ Option.some_ne_none i (hv.symm.trans ((hdel j).2 h))
  have hj : (d j).toFun (some ⟨0⟩) ≠ none := by
    intro h
    obtain ⟨n, hn⟩ := (hd j ⟨0⟩).1 h
    exact hnot ⟨n, (FinitePointed.comp_ρ_toFun_eq_some_iff f j ⟨0⟩ _).1 hn⟩
  have w (l : ULift.{u} (Fin M.arity)) :
      (d l).toFun ((FinitePointed.ρ M l).toFun (some j)) = (g l).toFun (some i) := by
    have h := congrArg (fun t : M ⟶ B' l ↦ t.toFun (some j)) (hw l)
    change _ = (g l).toFun (b.toFun (some j)) at h
    rwa [hv] at h
  refine ⟨j, ?_, fun l hl ↦ ?_⟩
  · change (g j).toFun (some i) ≠ none
    rw [← w j, FinitePointed.ρ_toFun, ite_eq_left rfl]
    exact hj
  · change (g l).toFun (some i) ≠ none at hl
    by_contra h
    rw [← w l, FinitePointed.ρ_toFun, ite_eq_right (by simpa only [Option.some_inj, eq_comm] using h),
      (d l).map_point] at hl
    exact hl rfl

private theorem target_over {Y : SSet.{u}} (p : Y ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Y) {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : e ≫ p = nerveEdge f) : p.app (op ⦋0⦌) (edgeTarget e) = ComposableArrows.mk₀ N := by
  have h' := ((Category.assoc _ _ _).trans (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) h)).trans
    (HigherAlgebra.Quasicategory.δ_zero_nerveEdge f)
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp] at h'
  exact const_vertex_injective h'

private theorem source_over {Y : SSet.{u}} (p : Y ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Y) {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : e ≫ p = nerveEdge f) : p.app (op ⦋0⦌) (edgeSource e) = ComposableArrows.mk₀ M := by
  have h' := ((Category.assoc _ _ _).trans (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) h)).trans
    (HigherAlgebra.Quasicategory.δ_one_nerveEdge f)
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp] at h'
  exact const_vertex_injective h'

omit [O.Quasicategory] in
private theorem exists_unaryArrowAt
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (a : (sourceFiber r x) _⦋0⦌) :
    ∃ (N : FinitePointed.{u}) (f : FinitePointed.obj 1 ⟶ N), arrowAt x a ≫ r = nerveEdge f := by
  let c := ComposableArrows.arrowEquiv (SSet.yonedaEquiv (arrowAt x a ≫ r))
  have hc : arrowAt x a ≫ r = nerveEdge c.hom := by
    apply SSet.yonedaEquiv.injective
    exact (ComposableArrows.arrowEquiv.symm_apply_apply _).symm.trans (Equiv.apply_symm_apply _ _).symm
  have hs := source_over r (arrowAt x a) hc
  rw [source_arrowAt, hx] at hs
  have he : FinitePointed.obj 1 = c.left := congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) hs
  have move {A A' B : FinitePointed.{u}} (h : A' = A) (g : A ⟶ B) :
      nerveEdge (eqToHom h ≫ g) = nerveEdge g := by subst h; rw [eqToHom_refl, Category.id_comp]
  exact ⟨c.right, eqToHom he ≫ c.hom, hc.trans (move he c.hom).symm⟩

private theorem apex_value {J : Type u} {Y : SSet.{u}}
    (d : simplicialLeftCone (nerve (Discrete J)) ⟶ Y) {a : Y _⦋0⦌}
    (h : simplicialLeftConePoint.app _ ≫ d = SSet.const a) :
    d.app (op ⦋0⦌) (simplicialLeftConeVertex _) = a := by
  rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]

private theorem leg_value {J : Type u} {Y : SSet.{u}}
    (d : simplicialLeftCone (nerve (Discrete J)) ⟶ Y) (j : J) :
    edgeTarget (discreteConeLeg j ≫ d) =
      d.app (op ⦋0⦌) (leftConeBaseVertex (ComposableArrows.mk₀ (Discrete.mk j))) := by
  calc
    edgeTarget (discreteConeLeg j ≫ d) = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ discreteConeLeg j ≫ d) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    _ = _ := by
      rw [← Category.assoc, δ_zero_discreteConeLeg, Category.assoc]
      change SSet.yonedaEquiv ((SSet.const (ComposableArrows.mk₀ (Discrete.mk j)) :
        Δ[0] ⟶ nerve (Discrete J)) ≫ simplicialLeftConeDiagram.app _ ≫ d) = _
      let y : (nerve (Discrete J)) _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk j)
      let m := simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ d
      change SSet.yonedaEquiv ((SSet.const y : Δ[0] ⟶ nerve (Discrete J)) ≫ m) =
        d.app (op ⦋0⦌) (leftConeBaseVertex y)
      exact (SSet.yonedaEquiv_comp _ _).trans
        (congrArg (fun v ↦ m.app (op ⦋0⦌) v) (SSet.yonedaEquiv_const y))

private theorem reflectedInertDecomposition_of_projections {x : O _⦋0⦌}
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (a : (sourceFiber r x) _⦋0⦌) {N : FinitePointed.{u}} {f : FinitePointed.obj 1 ⟶ N}
    (hf : arrowAt x a ≫ r = nerveEdge f)
    (e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ sourceFiber r x))
    (hs : ∀ j, stdSimplex.δ (1 : Fin 2) ≫ e j = SSet.const a)
    (ei : ∀ j, IsInertEdgeKO r (e j ≫ sourceFiberMap r x))
    (he : ∀ j, (e j ≫ fiberTarget r x) ≫ r = nerveEdge (FinitePointed.ρ N j))
    (hj : ∀ j, arrowAt x (edgeTarget (e j)) ≫ r = nerveEdge (f ≫ FinitePointed.ρ N j)) :
    ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ sourceFiber r x,
      (∀ j, discreteConeLeg j ≫ d = e j) ∧
      simplicialLeftConePoint.app _ ≫ d = SSet.const a ∧
      d ≫ fiberTarget r x ≫ r = inertCone N ∧
      IsFiberInertDecomposition d ∧
      IsFiberInertDecomposition (d ≫ H.retraction ≫ nullSourceFiberInclusion r x) ∧
      ∀ j, arrowAt x (d.app (op ⦋0⦌) (leftConeBaseVertex (ComposableArrows.mk₀ (Discrete.mk j)))) ≫ r =
        nerveEdge (f ≫ FinitePointed.ρ N j) := by
  obtain ⟨d, ⟨hd, hl⟩, _⟩ := existsUnique_discreteCone a e hs
  have hd' := apex_value d hd
  obtain ⟨B, b, hb, hdel⟩ := hH.image a f hf
  have hbI : FinitePointed.IsInert b :=
    isInert_of_over_nerveEdge (hH.inert a).2 (by rwa [Category.assoc])
  choose B' b' hb' hdel' using fun j ↦ hH.image (edgeTarget (e j)) _ (hj j)
  have es (j) : edgeSource (e j) = a := by
    apply const_vertex_injective
    simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp, edgeSource] using hs j
  choose g hg hw hgi using fun j ↦ exists_reflectedProjection hH (e j) (ei j)
    (FinitePointed.ρ N j) b (b' j) (by rw [← Category.assoc]; exact he j)
    (by rw [es j]; exact hb) (hb' j)
  have hgI (j) : FinitePointed.IsInert (g j) :=
    isInert_of_over_nerveEdge (hgi j).2 (hg j)
  have hA := target_over r (arrowAt x a) hf
  rw [target_arrowAt] at hA
  have hbase : d ≫ fiberTarget r x ≫ r = inertCone N := by
    refine (existsUnique_discreteCone (nerveVertex N) (fun j ↦ nerveEdge (FinitePointed.ρ N j))
      (fun j ↦ HigherAlgebra.Quasicategory.δ_one_nerveEdge (FinitePointed.ρ N j))).unique
      ⟨?_, ?_⟩ ⟨point_inertCone N, leg_inertCone N⟩
    · rw [reassoc_of% hd, SSet.const_comp]
      change SSet.const (r.app (op ⦋0⦌) ((fiberTarget r x).app (op ⦋0⦌) a)) = _
      rw [hA]
      rfl
    · intro j
      rw [reassoc_of% (hl j), ← Category.assoc]
      exact he j
  refine ⟨d, hl, hd, hbase, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    rw [← Category.assoc, hl]
    exact ei j
  · refine ⟨N, fun _ ↦ FinitePointed.obj 1, FinitePointed.ρ N, ⟨FinitePointed.isInert_ρ N, ?_⟩,
      ?_, fun j ↦ ?_⟩
    · intro i
      exact ⟨i, (FinitePointed.ρ_ne_none_iff i i).2 rfl,
        fun j hj ↦ (FinitePointed.ρ_ne_none_iff j i).1 hj |>.symm⟩
    · change (fiberTarget r x ≫ r).app (op ⦋0⦌) (d.app (op ⦋0⦌) (simplicialLeftConeVertex _)) = _
      rw [hd']
      have ht := target_over r (arrowAt x a) hf
      rw [target_arrowAt] at ht
      exact ht
    · rw [reassoc_of% (hl j), ← Category.assoc]
      exact he j
  · intro j
    simp only [Category.assoc]
    rw [reassoc_of% (hl j)]
    exact hgi j
  · refine ⟨B, B', g, isInertPartition_of_delete hbI hdel hdel' hgI hw, ?_, fun j ↦ ?_⟩
    · change (H.retraction ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x ≫ r).app
        (op ⦋0⦌) (d.app (op ⦋0⦌) (simplicialLeftConeVertex _)) = _
      rw [hd']
      have ht := target_over (fiberTarget r x ≫ r) (H.unit a) hb
      rw [edgeTarget_unit] at ht
      exact ht
    · simp only [Category.assoc]
      rw [reassoc_of% (hl j)]
      simpa only [Category.assoc] using hg j
  · intro j
    rw [← leg_value, hl]
    exact hj j

private theorem exists_reflectedInertDecomposition [KanComplex (unaryFiber r)]
    (hr : IsInfinityOperad r) {x : O _⦋0⦌}
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (a : (sourceFiber r x) _⦋0⦌) {N : FinitePointed.{u}} {f : FinitePointed.obj 1 ⟶ N}
    (hf : arrowAt x a ≫ r = nerveEdge f) :
    ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ sourceFiber r x,
      simplicialLeftConePoint.app _ ≫ d = SSet.const a ∧
      d ≫ fiberTarget r x ≫ r = inertCone N ∧
      IsFiberInertDecomposition d ∧
      IsFiberInertDecomposition (d ≫ H.retraction ≫ nullSourceFiberInclusion r x) ∧
      ∀ j, arrowAt x (d.app (op ⦋0⦌) (leftConeBaseVertex (ComposableArrows.mk₀ (Discrete.mk j)))) ≫ r =
        nerveEdge (f ≫ FinitePointed.ρ N j) := by
  choose e hs ei he hj using fun j ↦ exists_projection_in_sourceFiber hr a hf j
  obtain ⟨d, _, h⟩ := reflectedInertDecomposition_of_projections hH a hf e hs ei he hj
  exact ⟨d, h⟩

omit [O.Quasicategory] in
private theorem arrowAt_injective (x : O _⦋0⦌) : Function.Injective (arrowAt (r := r) x) := by
  intro a b h
  have h' : (sourceFiberMap r x).app (op ⦋0⦌) a = (sourceFiberMap r x).app (op ⦋0⦌) b :=
    Subtype.ext ((functionSpaceVertexEquiv Δ[1] O).symm.injective h)
  apply const_vertex_injective
  apply pullback.hom_ext
  · rw [SSet.const_comp, SSet.const_comp, h']
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_fiberEdge_from_identity {x : O _⦋0⦌}
    (a₀ a : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x,
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const a₀ ∧ edgeTarget e = a ∧
      e ≫ fiberTarget r x = arrowAt x a := by
  let f : Edge x ((fiberTarget r x).app (op ⦋0⦌) a) :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x a)) (by rw [edge_δ_one]; exact source_arrowAt x a)
      (by rw [edge_δ_zero]; exact target_arrowAt x a)
  have ef : SSet.yonedaEquiv.symm f.edge = arrowAt x a := SSet.yonedaEquiv.symm_apply_apply _
  have hx : x = (fiberTarget r x).app (op ⦋0⦌) a₀ := by
    rw [← target_arrowAt, h₀, edgeTarget, const_at_vertex]
  let t := f.ofEq hx rfl
  have et : SSet.yonedaEquiv.symm t.edge = arrowAt x a := ef
  have comp {x y z : O _⦋0⦌} (h : x = y) (f : Edge x z) :
      homMk ((Edge.id x).ofEq rfl h) ≫ homMk (f.ofEq h rfl) = homMk f := by
    subst h
    change homMk (Edge.id x) ≫ homMk f = homMk f
    rw [HomotopyCategory.homMk_id, Category.id_comp]
  let a' : Edge x ((fiberTarget r x).app (op ⦋0⦌) a₀) :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x a₀)) (by rw [edge_δ_one]; exact source_arrowAt x a₀)
      (by rw [edge_δ_zero]; exact target_arrowAt x a₀)
  have hId : a' = (Edge.id x).ofEq rfl hx := by
    apply Edge.ext
    change SSet.yonedaEquiv (arrowAt x a₀) = (Edge.id x).edge
    rw [h₀, const_eq_yonedaEquiv_symm_edgeId, Equiv.apply_symm_apply]
  have ha : SemiInertEdgeMap r (SSet.yonedaEquiv.symm f.edge) := by
    rw [ef]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((sourceFiberMap r x).app (op ⦋0⦌) a).property
  have hcomp : homMk a' ≫ homMk t = homMk f := by rw [hId]; exact comp hx f
  obtain ⟨e, hsrc, htgt, hA⟩ := exists_fiberEdge_of_triangle a₀ t f hcomp ha
  exact ⟨e, hsrc, arrowAt_injective x (hA.trans ef), htgt.trans et⟩

open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)

private theorem isRelativeLimitDiagram_at_unary_identityFiber [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (a₀ a : (sourceFiber r x) _⦋0⦌)
    (h₀ : arrowAt x a₀ = SSet.const x)
    (ha : arrowAt x a ≫ r = nerveEdge (𝟙 (FinitePointed.obj 1)))
    (hq : IsOperadFibration (q ≫ r) r q) (P : simplicialLeftCone K ⊗ sourceFiber r x ⟶ C)
    (hP : P ≫ q = snd _ _ ≫ fiberTarget r x)
    (hi : ∀ v, preservesFiberInert r q x (sliceRight P v))
    (hlim : IsRelativeLimitDiagram q (sliceLeft P a₀)) :
    IsRelativeLimitDiagram q (sliceLeft P a) := by
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration (q ≫ r) := (innerFibration_nerve_iff_quasicategory _).2 ‹C.Quasicategory›
  obtain ⟨e, hsrc, htgt, he⟩ := exists_fiberEdge_from_identity a₀ a h₀
  have hi₁ : IsInertEdge r (e ≫ fiberTarget r x) := by
    rw [he]
    exact isInertEdge_of_isEquivalenceEdge (isEquivalenceEdge_of_over_unary_id _ ha)
  have hInert : IsInertEdgeKO r (e ≫ sourceFiberMap r x) := ⟨by
    rw [Category.assoc, sourceFiber_source, SSet.comp_const]
    exact HigherAlgebra.Operad.isInertEdge_const r x, hi₁⟩
  let L := simplicialLeftCone K
  let F : L ⊗ (Δ[1] : SSet.{u}) ⟶ C := L ◁ e ≫ P
  have he₀ : edgeSource e = a₀ := const_vertex_injective (by
    simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp, edgeSource] using hsrc)
  have hF₀ : ι₀ ≫ F = sliceLeft P a₀ := by
    change lift (𝟙 L) (SSet.const v0) ≫ L ◁ e ≫ P = _
    rw [lift_whiskerLeft_assoc, SSet.const_comp, show e.app _ v0 = a₀ from he₀]
    rfl
  have hF₁ : ι₁ ≫ F = sliceLeft P a := by
    change lift (𝟙 L) (SSet.const v1) ≫ L ◁ e ≫ P = _
    rw [lift_whiskerLeft_assoc, SSet.const_comp, show e.app _ v1 = a from htgt]
    rfl
  have hRel := HigherToposTheory.areHomotopic_of_pointwise_isIso F hF₀ hF₁ (fun v ↦ by
    have hFv : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ F = e ≫ sliceRight P v := by
      change lift (SSet.const v) (𝟙 _) ≫ L ◁ e ≫ P = _
      rw [lift_whiskerLeft_assoc, Category.id_comp, sliceRight, ← Category.assoc,
        comp_lift, SSet.comp_const, Category.comp_id]
    rw [hFv]
    have hbase : sliceRight P v ≫ q = fiberTarget r x := by
      rw [sliceRight, Category.assoc, hP, lift_snd_assoc, Category.id_comp]
    have hov : (e ≫ sliceRight P v) ≫ (q ≫ r) = nerveEdge (𝟙 (FinitePointed.obj 1)) := by
      rw [Category.assoc, ← Category.assoc (sliceRight P v), hbase, ← Category.assoc, he, ha]
    have hconst : nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) =
        (SSet.const (nerveVertex (FinitePointed.obj 1)) : Δ[1] ⟶ FinitePointed.nerve) :=
      SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm
    have heq := isEquivalenceEdge_of_isCocartesianEdge_const ((hi v e hInert).2) (hov.trans hconst)
    exact heq)
  exact isRelativeLimitDiagram_of_areHomotopic q hlim hRel

omit [O.Quasicategory] in
private theorem is_nullSourceFiber_vertex {x : O _⦋0⦌}
    (a : (sourceFiber r x) _⦋0⦌) (ha : IsNullEdge r (arrowAt x a)) :
    ∃ a' : (nullSourceFiber r x) _⦋0⦌, (nullSourceFiberInclusion r x).app (op ⦋0⦌) a' = a := by
  let y : (nullArrows r : SSet.{u}) _⦋0⦌ :=
    ⟨(sourceFiberMap r x).app (op ⦋0⦌) a, (mem_fullSubcategory_obj_zero _ _).2 ha⟩
  let A : (Δ[0] : SSet.{u}) ⟶ nullSourceFiber r x :=
    pullback.lift (SSet.const y) (𝟙 _) (by
      rw [SSet.const_comp, Category.id_comp]
      have h := ConcreteCategory.congr_hom (congr_app (sourceFiber_source (r := r) x) (op ⦋0⦌)) a
      change (e₀ r).app (op ⦋0⦌) ((sourceFiberMap r x).app (op ⦋0⦌) a) = _ at h
      rw [const_at_vertex] at h
      exact congrArg SSet.const h)
  have hA : A ≫ nullSourceFiberInclusion r x = SSet.const a := by
    apply pullback.hom_ext
    · rw [Category.assoc, nullSourceFiberInclusion_fst, ← Category.assoc A, pullback.lift_fst,
        SSet.const_comp, SSet.const_comp]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨SSet.yonedaEquiv A, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hA, SSet.yonedaEquiv_const]

private theorem isArrowLimitDiagram_unit_unary [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} {H : ReflectionHomotopy (nullSourceFiberInclusion r x)}
    (hH : IsFiberDeletion H) (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (P : simplicialLeftCone K ⊗ sourceFiber r x ⟶ C)
    (hP : P ≫ q = snd _ _ ≫ fiberTarget r x) (hi : ∀ v, preservesFiberInert r q x (sliceRight P v))
    (a₀ a : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x)
    (hlim : IsRelativeLimitDiagram q (sliceLeft P a₀))
    {f : FinitePointed.obj 1 ⟶ FinitePointed.obj 1} (hf : arrowAt x a ≫ r = nerveEdge f) :
    IsArrowLimitDiagram q (simplicialLeftCone K ◁ H.unit a ≫ P) := by
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  cases h : f.toFun (some ⟨0⟩) with
  | none =>
    have hfNull : IsNullEdge r (arrowAt x a) := ⟨_, _, f, hf, fun z ↦ by
      cases z with
      | none => exact f.map_point
      | some i => rw [show i = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, h]⟩
    obtain ⟨v, hv⟩ := is_nullSourceFiber_vertex a hfNull
    rw [← hv, H.whiskerLeft_unit_app]
    exact isArrowLimitDiagram_fst q _
  | some i =>
    have hid : f = 𝟙 (FinitePointed.obj 1) := by
      apply Pointed.Hom.ext
      funext z
      cases z with
      | none => exact f.map_point
      | some j =>
        rw [show j = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, h,
          show i = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _]
        rfl
    obtain ⟨B, b, hb, hdel⟩ := hH.image a f hf
    have hbI : FinitePointed.IsInert b :=
      isInert_of_over_nerveEdge (hH.inert a).2 ((Category.assoc _ _ _).trans hb)
    have hb₀ : b.toFun (some ⟨0⟩) = none := (hdel ⟨0⟩).2 ⟨⟨0⟩, by
      rw [h, show i = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _]⟩
    have hB : B = FinitePointed.obj 0 := by
      obtain ⟨n⟩ := B
      suffices h : n = 0 by cases h; rfl
      by_contra hn
      obtain ⟨v, hv, _⟩ := hbI ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      cases v with
      | none => rw [b.map_point] at hv; exact Option.some_ne_none _ hv.symm
      | some j =>
        rw [show j = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, hb₀] at hv
        exact Option.some_ne_none _ hv.symm
    have hEnd := target_over (fiberTarget r x ≫ r) (H.unit a) hb
    rw [edgeTarget_unit, hB] at hEnd
    refine isArrowLimitDiagram_of_ends hq.2 ?_ ?_
    · rw [H.ι₀_whiskerLeft_unit]
      exact isRelativeLimitDiagram_at_unary_identityFiber a₀ a h₀ (by rwa [← hid]) hq P hP hi hlim
    · rw [H.ι₁_whiskerLeft_unit]
      refine hq.isRelativeLimitDiagram_of_over_zero hc.2.1 hr.2.1 _ fun v ↦ ?_
      let z := (nullSourceFiberInclusion r x).app (op ⦋0⦌) (H.retraction.app (op ⦋0⦌) a)
      have hz : sliceLeft P z ≫ q = SSet.const ((fiberTarget r x).app _ z) := by
        rw [sliceLeft, Category.assoc, hP, lift_snd_assoc, SSet.const_comp]
      change ((sliceLeft P z ≫ q) ≫ r).app (op ⦋0⦌) v = _
      rw [hz, SSet.const_comp, const_at_vertex]
      exact hEnd

/-- Over a fixed unary source, a cone of families preserving inert edges evaluates to a relative
limit cone of arrows along every unit of the null-arrow reflection if it is a relative limit at the
identity arrow. -/
private theorem isArrowLimitDiagram_unit_sourceFiber [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (P : simplicialLeftCone K ⊗ sourceFiber r x ⟶ C)
    (hP : P ≫ q = snd _ _ ≫ fiberTarget r x) (hi : ∀ v, preservesFiberInert r q x (sliceRight P v))
    (a₀ : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x)
    (hlim : IsRelativeLimitDiagram q (sliceLeft P a₀)) (a : (sourceFiber r x) _⦋0⦌) :
    IsArrowLimitDiagram q (simplicialLeftCone K ◁ H.unit a ≫ P) := by
  obtain ⟨N, f, hf⟩ := exists_unaryArrowAt hx a
  obtain ⟨d, hd, _, hsrc, htgt, hleg⟩ := exists_reflectedInertDecomposition hr hH a hf
  have hv := apex_value d hd
  let L := simplicialLeftCone K
  let G := (L ◁ d) ▷ Δ[1] ≫ H.arrows P
  have col (y) : lift (𝟙 L) (SSet.const y) ▷ Δ[1] ≫ G =
      L ◁ H.unit (d.app (op ⦋0⦌) y) ≫ P := by
    rw [← H.lift_arrows, ← comp_whiskerRight_assoc, lift_whiskerLeft, SSet.const_comp]
  have row (v) : lift (SSet.const v) (𝟙 _) ▷ Δ[1] ≫ G =
      d ▷ Δ[1] ≫ H.homotopy ≫ sliceRight P v := lift_arrows_const H P d v
  rw [← hv, ← col]
  refine isArrowLimitDiagram_productLeftCones hq.2 G (fun v ↦ ?_) fun y ↦ ?_
  · rw [row]
    refine isArrowLimitDiagram_of_inertDecompositions hsrc htgt hr hc hq (sliceRight P v) ?_ (hi v)
    rw [sliceRight, Category.assoc, hP, lift_snd_assoc, Category.id_comp]
  · rw [col]
    let j := (y.obj 0).as
    have hy : y = ComposableArrows.mk₀ (Discrete.mk j) := ComposableArrows.ext₀ rfl
    rw [hy]
    exact isArrowLimitDiagram_unit_unary hH hr hc hq P hP hi a₀ _ h₀ hlim (hleg j)

/-- Carry a relative limit cone across a pointwise equivalence over a fixed edge of the base. -/
private theorem exists_limitCone_transport (hq : IsCategoricalFibration q)
    (f : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (w : (Δ[1] : SSet.{u}) ⟶ O)
    (hf : f ≫ q = snd _ _ ≫ w) (hw : IsEquivalenceEdge w)
    (he : ∀ v : K _⦋0⦌, IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫ f))
    (c : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = ι₀ ≫ f)
    (hcq : c ≫ q = SSet.const (edgeSource w)) (hl : IsRelativeLimitDiagram q c) :
    ∃ c' : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c' = ι₁ ≫ f ∧
      c' ≫ q = SSet.const (edgeTarget w) ∧ IsRelativeLimitDiagram q c' := by
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq
  let L := simplicialLeftCone K
  let i := simplicialLeftConeDiagram.app K
  have : Mono i := mono_simplicialLeftConeDiagram K
  let A := Subcomplex.range i
  let g := asIso (Subcomplex.toRange i)
  have hg : g.hom ≫ A.ι = i := Subcomplex.toRange_ι _
  have hA : A.ι = g.inv ≫ i := ((Iso.inv_comp_eq g).2 hg.symm).symm
  let k := g.inv ▷ Δ[1] ≫ f
  let b := snd L Δ[1] ≫ w
  have h₀ : A.ι ≫ c = ι₀ ≫ k := by
    rw [hA, Category.assoc, hc]
    exact (ι₀_comp_assoc g.inv f).symm
  have h₁ : c ≫ q = ι₀ ≫ b := by
    rw [hcq]
    change _ = lift (𝟙 L) (SSet.const v0) ≫ snd L Δ[1] ≫ w
    rw [lift_snd_assoc, SSet.const_comp]
  have hk : k ≫ q = A.ι ▷ Δ[1] ≫ b := by
    change g.inv ▷ Δ[1] ≫ f ≫ q = A.ι ▷ Δ[1] ≫ snd L Δ[1] ≫ w
    rw [hf]
    exact (whiskerRight_snd_assoc g.inv Δ[1] w).trans (whiskerRight_snd_assoc A.ι Δ[1] w).symm
  have hE (v : A.toSSet _⦋0⦌) :
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ k) := by
    apply HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge
    change IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫ g.inv ▷ Δ[1] ≫ f)
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact he _
  obtain ⟨F, hF₀, hFK, hFq, hFv⟩ :=
    HigherAlgebra.Fibrations.exists_cocartesian_homotopy A c k b h₀ h₁ hk hE (fun v _ ↦ by
      have hn := (isCategoricalFibration_iff_exists_edge q).1 hq
      let d : Edge (q.app (op ⦋0⦌) (c.app (op ⦋0⦌) v)) (edgeTarget w) :=
        Edge.mk (SSet.yonedaEquiv w) (by
          rw [edge_δ_one]
          change edgeSource w = (c ≫ q).app (op ⦋0⦌) v
          rw [hcq, const_at_vertex]) (edge_δ_zero w)
      have hd : SSet.yonedaEquiv.symm d.edge = w := SSet.yonedaEquiv.symm_apply_apply _
      obtain ⟨z, e, he, hEq⟩ := hn.2 _ _ d (hd.symm ▸ hw)
      refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_,
        HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge he⟩
      · have h := e.δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h
        exact const_vertex_injective h
      · change _ = lift (SSet.const v) (𝟙 _) ≫ snd L Δ[1] ≫ w
        rw [lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_symm_comp, hEq, hd])
  have hFI (v : L _⦋0⦌) :
      IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫ F) := by
    let e := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ F
    let E := Edge.mk' (SSet.yonedaEquiv e)
    have ee : SSet.yonedaEquiv.symm E.edge = e := SSet.yonedaEquiv.symm_apply_apply _
    have eb : SSet.yonedaEquiv.symm (E.map q).edge = w := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ee]
      change (lift (SSet.const v) (𝟙 _) ≫ F) ≫ q = _
      rw [Category.assoc, hFq]
      exact lift_snd_assoc _ _ _
    have i := nonempty_invStruct_of_isCocartesianEdge E (ee.symm ▸ hFv v)
      ((isIso_homMk_iff_nonempty_invStruct _).1
        ((EdgeClass.isEquivalenceEdge_edge_iff _).1 (eb.symm ▸ hw)))
    exact (isIso_homMk_iff_nonempty_invStruct _).2 i
  refine ⟨ι₁ ≫ F, ?_, ?_, isRelativeLimitDiagram_of_areHomotopic q hl
    (HigherToposTheory.areHomotopic_of_pointwise_isIso F hF₀ rfl hFI)⟩
  · change i ≫ ι₁ ≫ F = _
    rw [← ι₁_comp_assoc, ← hg, comp_whiskerRight_assoc, hFK,
      ← comp_whiskerRight_assoc, g.hom_inv_id, id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, hFq]
    change lift (𝟙 L) (SSet.const v1) ≫ snd L Δ[1] ≫ w = _
    rw [lift_snd_assoc, SSet.const_comp]

private instance mono_nullSourceFiberInclusion (x : O _⦋0⦌) :
    Mono (nullSourceFiberInclusion r x) := by
  constructor
  intro Z f g h
  apply pullback.hom_ext
  · apply (cancel_mono (nullArrows r).ι).1
    simpa only [Category.assoc, nullSourceFiberInclusion_fst] using
      congrArg (· ≫ sourceFiberMap r x) h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem reflectedIdentityArity (x : O _⦋0⦌)
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (a : (sourceFiber r x) _⦋0⦌)
    (ha : arrowAt x a ≫ r = nerveEdge (𝟙 (FinitePointed.obj 1))) :
    (H.retraction ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x ≫ r).app (op ⦋0⦌) a =
      ComposableArrows.mk₀ (FinitePointed.obj 0) := by
  obtain ⟨B, b, hb, hdel⟩ := hH.image a _ ha
  have hbI : FinitePointed.IsInert b :=
    isInert_of_over_nerveEdge (hH.inert a).2 ((Category.assoc _ _ _).trans hb)
  have hzero : b.toFun (some ⟨0⟩) = none := (hdel ⟨0⟩).2 ⟨⟨0⟩, rfl⟩
  have hB : B = FinitePointed.obj 0 := by
    obtain ⟨n⟩ := B
    suffices h : n = 0 by cases h; rfl
    by_contra hn
    obtain ⟨v, hv, _⟩ := hbI ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    cases v with
    | none => rw [b.map_point] at hv; exact Option.some_ne_none _ hv.symm
    | some j =>
      rw [show j = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, hzero] at hv
      exact Option.some_ne_none _ hv.symm
  have ht := target_over (fiberTarget r x ≫ r) (H.unit a) hb
  rw [edgeTarget_unit, hB] at ht
  exact ht

private theorem exists_limit_at_unaryIdentity [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (a₀ a : (sourceFiber r x) _⦋0⦌)
    (h₀ : arrowAt x a₀ = SSet.const x) (ha : arrowAt x a ≫ r = nerveEdge (𝟙 (FinitePointed.obj 1)))
    (hq : IsCategoricalFibration q) (f : K ⊗ sourceFiber r x ⟶ C)
    (hf : f ≫ q = snd _ _ ≫ fiberTarget r x) (hi : ∀ v, preservesFiberInert r q x (sliceRight f v))
    (c : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = sliceLeft f a₀)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c) :
    ∃ c' : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c' = sliceLeft f a ∧
      c' ≫ q = SSet.const ((fiberTarget r x).app _ a) ∧ IsRelativeLimitDiagram q c' := by
  have : InnerFibration (q ≫ r) := (innerFibration_nerve_iff_quasicategory _).2 ‹C.Quasicategory›
  obtain ⟨e, hs, ht, he⟩ := exists_fiberEdge_from_identity a₀ a h₀
  let w := e ≫ fiberTarget r x
  have hw : IsEquivalenceEdge w := by
    change IsEquivalenceEdge (e ≫ fiberTarget r x)
    rw [he]
    exact isEquivalenceEdge_of_over_unary_id _ ha
  have hInert : IsInertEdgeKO r (e ≫ sourceFiberMap r x) := ⟨by
    rw [Category.assoc, sourceFiber_source, SSet.comp_const]
    exact HigherAlgebra.Operad.isInertEdge_const r x, isInertEdge_of_isEquivalenceEdge hw⟩
  let F := K ◁ e ≫ f
  have hF : F ≫ q = snd _ _ ≫ w := by
    change K ◁ e ≫ f ≫ q = _
    rw [hf, whiskerLeft_snd_assoc]
  have hequiv (v : K _⦋0⦌) :
      IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫ F) := by
    have hEq : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ F = e ≫ sliceRight f v := by
      change lift (SSet.const v) (𝟙 _) ≫ K ◁ e ≫ f = _
      rw [lift_whiskerLeft_assoc, Category.id_comp, sliceRight, ← Category.assoc,
        comp_lift, SSet.comp_const, Category.comp_id]
    rw [hEq]
    apply isEquivalenceEdge_of_isCocartesianEdge_const ((hi v e hInert).2)
    have hb : sliceRight f v ≫ q = fiberTarget r x := by
      rw [sliceRight, Category.assoc, hf, lift_snd_assoc, Category.id_comp]
    have hconst : nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) =
        (SSet.const (nerveVertex (FinitePointed.obj 1)) : Δ[1] ⟶ FinitePointed.nerve) :=
      SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm
    rw [Category.assoc, ← Category.assoc (sliceRight f v), hb, ← Category.assoc, he, ha, hconst]
  have he₀ : edgeSource e = a₀ := const_vertex_injective (by
    simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp, edgeSource] using hs)
  have hFc : simplicialLeftConeDiagram.app K ≫ c = ι₀ ≫ F := by
    rw [hc]
    change sliceLeft f a₀ = lift (𝟙 K) (SSet.const v0) ≫ K ◁ e ≫ f
    rw [lift_whiskerLeft_assoc, SSet.const_comp, show e.app _ v0 = a₀ from he₀]
    rfl
  obtain ⟨c', hc', hq', hl⟩ := exists_limitCone_transport hq F w hF hw hequiv c hFc
    (by rw [hcq, show edgeSource w = x from (congrArg edgeSource he).trans (source_arrowAt x a)]) hcl
  refine ⟨c', hc'.trans ?_, ?_, hl⟩
  · change lift (𝟙 K) (SSet.const v1) ≫ K ◁ e ≫ f = _
    rw [lift_whiskerLeft_assoc, SSet.const_comp, show e.app _ v1 = a from ht]
    rfl
  · exact hq'.trans (congrArg SSet.const (congrArg ((fiberTarget r x).app (op ⦋0⦌)) ht))

private theorem exists_unitArrowCone_unary [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (f : K ⊗ sourceFiber r x ⟶ C) (b : simplicialLeftCone K ⊗ nullSourceFiber r x ⟶ C)
    (hf : f ≫ q = snd _ _ ≫ fiberTarget r x)
    (hb : b ≫ q = snd _ _ ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x)
    (hfb : K ◁ nullSourceFiberInclusion r x ≫ f =
      simplicialLeftConeDiagram.app K ▷ nullSourceFiber r x ≫ b)
    (hi : ∀ v, preservesFiberInert r q x (sliceRight f v))
    (a₀ a : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x)
    (c : simplicialLeftCone K ⟶ C)
    (hci : simplicialLeftConeDiagram.app K ≫ c = sliceLeft f a₀)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c)
    {g : FinitePointed.obj 1 ⟶ FinitePointed.obj 1} (hg : arrowAt x a ≫ r = nerveEdge g) :
    ∃ C' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ C' = K ◁ H.unit a ≫ f ∧
      ι₁ ≫ C' = sliceLeft b (H.retraction.app (op ⦋0⦌) a) ∧
      C' ≫ q = snd (simplicialLeftCone K) Δ[1] ≫ H.unit a ≫ fiberTarget r x ∧ IsArrowLimitDiagram q C' := by
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let i := nullSourceFiberInclusion r x
  let L := simplicialLeftCone K
  let σ := snd L (sourceFiber r x) ≫ fiberTarget r x
  have hfσ : f ≫ q = simplicialLeftConeDiagram.app K ▷ sourceFiber r x ≫ σ := by
    rw [hf]
    exact (whiskerRight_snd_assoc _ _ _).symm
  have hbσ : b ≫ q = L ◁ i ≫ σ := by
    rw [hb]
    exact (whiskerLeft_snd_assoc _ _ _).symm
  have hσ : L ◁ H.unit a ≫ σ = snd L Δ[1] ≫ H.unit a ≫ fiberTarget r x :=
    whiskerLeft_snd_assoc _ _ _
  rw [← hσ]
  cases h : g.toFun (some ⟨0⟩) with
  | none =>
    have hNull : IsNullEdge r (arrowAt x a) := ⟨_, _, g, hg, fun v ↦ by
      cases v with
      | none => exact g.map_point
      | some j => rw [show j = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, h]⟩
    obtain ⟨v, hv⟩ := is_nullSourceFiber_vertex a hNull
    rw [← hv]
    refine ⟨fst _ _ ≫ sliceLeft b v, ?_, ?_, ?_, isArrowLimitDiagram_fst q _⟩
    · rw [H.whiskerLeft_unit_app, whiskerRight_fst_assoc, slice_restrict hfb]
      rfl
    · rw [ι₁_fst_assoc, H.retraction_app_app]
    · rw [H.whiskerLeft_unit_app, Category.assoc, slice_restrict' hbσ]
  | some j =>
    have hid : g = 𝟙 (FinitePointed.obj 1) := by
      apply Pointed.Hom.ext
      funext z
      cases z with
      | none => exact g.map_point
      | some k =>
        rw [show k = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _, h,
          show j = (⟨0⟩ : ULift (Fin 1)) from Subsingleton.elim _ _]
        rfl
    rw [hid] at hg
    obtain ⟨c₀, h₁, h₂, h₃⟩ := exists_limit_at_unaryIdentity a₀ a h₀ hg hq.2 f hf hi c hci hcq hcl
    have hEnd := reflectedIdentityArity x hH a hg
    have hbLim : IsRelativeLimitDiagram q (sliceLeft b (H.retraction.app (op ⦋0⦌) a)) := by
      refine hq.isRelativeLimitDiagram_of_over_zero hc.2.1 hr.2.1 _ fun v ↦ ?_
      have hv : sliceLeft b (H.retraction.app (op ⦋0⦌) a) ≫ q =
          SSet.const ((H.retraction ≫ i ≫ fiberTarget r x).app (op ⦋0⦌) a) := by
        rw [sliceLeft, Category.assoc, hb, lift_snd_assoc, SSet.const_comp]
        rfl
      change ((sliceLeft b (H.retraction.app (op ⦋0⦌) a) ≫ q) ≫ r).app (op ⦋0⦌) v = _
      rw [hv, SSet.const_comp, const_at_vertex]
      exact hEnd
    obtain ⟨D', h₄, h₅, -, h₆, h₇⟩ := exists_isArrowLimitDiagram hq.2 h₃ hbLim
      (K ◁ H.unit a ≫ f) (L ◁ H.unit a ≫ σ)
      (by rw [Category.assoc, hfσ, whisker_exchange_assoc])
      (by rw [H.ι₀_whiskerLeft_unit, h₁])
      (by rw [H.ι₁_whiskerLeft_unit, slice_restrict hfb])
      (by
        rw [H.ι₀_whiskerLeft_unit, h₂]
        change _ = lift (𝟙 L) (SSet.const a) ≫ snd L (sourceFiber r x) ≫ fiberTarget r x
        rw [lift_snd_assoc, SSet.const_comp])
      (by rw [slice_restrict' hbσ, H.ι₁_whiskerLeft_unit])
    exact ⟨D', h₄, h₆, h₅, h₇⟩

private theorem IsFiberInertDecomposition.isRelativeLimitDiagram_of_factor
    {J : Type u} {x : O _⦋0⦌} {d : simplicialLeftCone (nerve (Discrete J)) ⟶ sourceFiber r x}
    (h : IsFiberInertDecomposition d)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    {A : SSet.{u}} (m : A ⟶ sourceFiber r x)
    (d₀ : simplicialLeftCone (nerve (Discrete J)) ⟶ A) (hd₀ : d₀ ≫ m = d)
    (F : A ⟶ C) (hF : F ≫ q = m ≫ fiberTarget r x)
    (hi : ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdgeKO r (e ≫ m ≫ sourceFiberMap r x) →
      IsInertEdge (q ≫ r) (e ≫ F)) : IsRelativeLimitDiagram q (d₀ ≫ F) := by
  obtain ⟨N, N', g, hg, hx, hlegs⟩ := h.partition
  obtain ⟨α, hα⟩ := hg.exists_equiv
  have hbase : (d₀ ≫ F) ≫ q ≫ r = d ≫ fiberTarget r x ≫ r := by
    rw [Category.assoc, ← Category.assoc F, hF, ← Category.assoc d₀, reassoc_of% hd₀,
      Category.assoc]
  refine hq.isRelativeLimitDiagram_of_isInertEdge
    (x := (d₀ ≫ F).app (op ⦋0⦌) (simplicialLeftConeVertex _)) hc.1 hc.2.1 hr.1 hr.2.1 α hα ?_ ?_ ?_ ?_
  · change ((d₀ ≫ F) ≫ q ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex _) = _
    rw [hbase]
    exact hx
  · exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_const, simplicialLeftConeVertex, SSet.yonedaEquiv_comp])
  · intro j
    have hj : IsInertEdgeKO r ((discreteConeLeg j ≫ d₀) ≫ m ≫ sourceFiberMap r x) := by
      rw [Category.assoc, reassoc_of% hd₀]
      exact h.inertLeg j
    simpa only [Category.assoc] using hi (discreteConeLeg j ≫ d₀) hj
  · intro j
    rw [Category.assoc, hbase, hlegs]

/-- The terminal side of a square in the fixed-source fiber is the composite of its initial side
and its target edge. -/
private theorem arrowAt_target_of_fiberEdge {x : O _⦋0⦌}
    (e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x)
    {M N B : FinitePointed.{u}} (f : M ⟶ N) (k : N ⟶ B)
    (hf : arrowAt x (edgeSource e) ≫ r = nerveEdge f)
    (hk : e ≫ fiberTarget r x ≫ r = nerveEdge k) :
    arrowAt x (edgeTarget e) ≫ r = nerveEdge (f ≫ k) := by
  let E := e ≫ sourceFiberMap r x ≫ (KO r).ι
  let σ := uncurry E
  let y := (fiberTarget r x).app (op ⦋0⦌) (edgeSource e)
  let z := (fiberTarget r x).app (op ⦋0⦌) (edgeTarget e)
  let l : Edge x y :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x (edgeSource e)))
      (by rw [edge_δ_one]; exact source_arrowAt x _) (by rw [edge_δ_zero]; exact target_arrowAt x _)
  let t : Edge y z := Edge.mk (SSet.yonedaEquiv (e ≫ fiberTarget r x))
    (edge_δ_one _) (edge_δ_zero _)
  let d : Edge x z :=
    Edge.mk (SSet.yonedaEquiv (arrowAt x (edgeTarget e)))
      (by rw [edge_δ_one]; exact source_arrowAt x _) (by rw [edge_δ_zero]; exact target_arrowAt x _)
  have el : SSet.yonedaEquiv.symm l.edge = arrowAt x (edgeSource e) := SSet.yonedaEquiv.symm_apply_apply _
  have et : SSet.yonedaEquiv.symm t.edge = e ≫ fiberTarget r x := SSet.yonedaEquiv.symm_apply_apply _
  have ed : SSet.yonedaEquiv.symm d.edge = arrowAt x (edgeTarget e) := SSet.yonedaEquiv.symm_apply_apply _
  have square : IsSquareWithSides σ l (Edge.id x) t d := by
    constructor
    · rw [el]
      exact LocalEquivalences.functionSpaceVertexEquiv_symm_app E v0
    · rw [← comp_evalAtVertex, ← const_eq_yonedaEquiv_symm_edgeId]
      change _ = e ≫ sourceFiberMap r x ≫ e₀ r
      rw [sourceFiber_source, SSet.comp_const]
    · rw [← comp_evalAtVertex, et]
      rfl
    · rw [ed]
      exact LocalEquivalences.functionSpaceVertexEquiv_symm_app E v1
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2
    (square.homMk_comp_eq.trans (by rw [HomotopyCategory.homMk_id, Category.id_comp]))
  have hl : EdgeOver r l f := (symm_edge_comp_eq_nerveEdge_iff _ _).1 (el.symm ▸ hf)
  have ht : EdgeOver r t k := (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rwa [et, Category.assoc])
  rw [← ed]
  exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hl.comp τ ht)

private theorem exists_unitArrowCone [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (f : K ⊗ sourceFiber r x ⟶ C) (b : simplicialLeftCone K ⊗ nullSourceFiber r x ⟶ C)
    (hf : f ≫ q = snd _ _ ≫ fiberTarget r x)
    (hb : b ≫ q = snd _ _ ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x)
    (hfb : K ◁ nullSourceFiberInclusion r x ≫ f =
      simplicialLeftConeDiagram.app K ▷ nullSourceFiber r x ≫ b)
    (hi : ∀ v, preservesFiberInert r q x (sliceRight f v))
    (hib : ∀ v (e : (Δ[1] : SSet.{u}) ⟶ nullSourceFiber r x),
      IsInertEdgeKO r (e ≫ nullSourceFiberInclusion r x ≫ sourceFiberMap r x) →
      IsInertEdge (q ≫ r) (e ≫ sliceRight b v))
    (a₀ : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x)
    (c : simplicialLeftCone K ⟶ C)
    (hci : simplicialLeftConeDiagram.app K ≫ c = sliceLeft f a₀)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c)
    (a : (sourceFiber r x) _⦋0⦌) :
    ∃ C' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ C' = K ◁ H.unit a ≫ f ∧
      ι₁ ≫ C' = sliceLeft b (H.retraction.app (op ⦋0⦌) a) ∧
      C' ≫ q = snd (simplicialLeftCone K) Δ[1] ≫ H.unit a ≫ fiberTarget r x ∧
      IsArrowLimitDiagram q C' := by
  let D := sourceFiber r x
  let i := nullSourceFiberInclusion r x
  let L := simplicialLeftCone K
  let σ := snd L D ≫ fiberTarget r x
  have hfσ : f ≫ q = simplicialLeftConeDiagram.app K ▷ D ≫ σ := by
    rw [hf]
    exact (whiskerRight_snd_assoc _ _ _).symm
  have hbσ : b ≫ q = L ◁ i ≫ σ := by
    rw [hb]
    exact (whiskerLeft_snd_assoc _ _ _).symm
  obtain ⟨N, g, hg⟩ := exists_unaryArrowAt hx a
  obtain ⟨d, hd, hbase, hd₀, hd₁, hleg⟩ := exists_reflectedInertDecomposition hr hH a hg
  have point := apex_value d hd
  let T := simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity))))
  have key := exists_isArrowLimitDiagram_conePoint hq.2
    (((β_ T K).hom ≫ K ◁ d) ▷ Δ[1] ≫ H.arrows f)
    ((β_ T L).hom ≫ L ◁ (d ≫ H.retraction) ≫ b)
    (((β_ T L).hom ≫ L ◁ d) ▷ Δ[1] ≫ H.arrows σ)
  refine Exists.elim (key ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · rw [Category.assoc, H.arrows_comp, hfσ, ← H.whiskerRight_arrows]
    simp only [← comp_whiskerRight_assoc, Category.assoc, whisker_exchange]
    simp only [← Category.assoc]
    rfl
  · rw [ι₁_comp_assoc, H.ι₁_arrows, hfb, Category.assoc, whiskerLeft_comp_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]
    simp only [← Category.assoc]
    rfl
  · rw [ι₁_comp_assoc, H.ι₁_arrows, Category.assoc, Category.assoc, hbσ, whiskerLeft_comp_assoc,
      Category.assoc]
  · intro k
    have h : lift (𝟙 T) (SSet.const k) ▷ Δ[1] ≫ ((β_ T K).hom ≫ K ◁ d) ▷ Δ[1] ≫ H.arrows f =
        d ▷ Δ[1] ≫ H.homotopy ≫ sliceRight f k := by
      rw [← lift_arrows_const, ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _),
        lift_braiding_hom, comp_whiskerRight_assoc]
    rw [h]
    refine isArrowLimitDiagram_of_inertDecompositions hd₀ hd₁ hr hc hq (sliceRight f k) ?_ (hi k)
    rw [sliceRight, Category.assoc, hf, lift_snd_assoc, Category.id_comp]
  · intro v
    rw [slice_row, Category.assoc]
    refine hd₁.isRelativeLimitDiagram_of_factor hr hc hq i
      (d ≫ H.retraction) (Category.assoc _ _ _) (sliceRight b v) ?_ (hib v)
    rw [sliceRight, Category.assoc, hb, lift_snd_assoc, Category.id_comp]
  · intro v
    have e : sliceLeft (ι₀ ≫ ((β_ T L).hom ≫ L ◁ d) ▷ Δ[1] ≫ H.arrows σ) v =
        d ≫ fiberTarget r x := by
      rw [ι₀_comp_assoc, H.ι₀_arrows, Category.assoc, slice_row]
      change d ≫ lift (SSet.const v) (𝟙 D) ≫ snd L D ≫ fiberTarget r x = _
      rw [lift_snd_assoc, Category.id_comp]
    rw [e]
    intro z hz
    obtain ⟨c', h₁, h₂, hl, -⟩ := hq.exists_inertLimitLift hc hr N z (d ≫ fiberTarget r x)
      ((Category.assoc _ _ _).trans hbase)
      (fun j ↦ by rw [← Category.assoc]; exact (hd₀.inertLeg j).2) hz
    exact ⟨c', h₁, h₂, hl⟩
  · intro y
    let j := (y.obj 0).as
    have hy : y = ComposableArrows.mk₀ (Discrete.mk j) := ComposableArrows.ext₀ rfl
    have hj : arrowAt x (d.app (op ⦋0⦌) (leftConeBaseVertex y)) ≫ r =
        nerveEdge (g ≫ FinitePointed.ρ N j) := by rw [hy]; exact hleg j
    obtain ⟨c', h₁, h₂, h₃, h₄⟩ := exists_unitArrowCone_unary hH hr hc hq f b hf hb hfb hi
      a₀ _ h₀ c hci hcq hcl hj
    refine ⟨c', h₁.trans (lift_const_arrows H f d _).symm, h₂.trans ?_,
      h₃.trans ?_, h₄⟩
    · rw [slice_column]
      rfl
    · rw [lift_const_arrows]
      exact (whiskerLeft_snd_assoc _ _ _).symm
  · rintro c' ⟨h₁, h₂, h₃, h₄⟩
    rw [lift_const_arrows, point] at h₁ h₃
    refine ⟨c', h₁, h₂.trans ?_, h₃.trans ?_, h₄⟩
    · rw [slice_column, ← point]
      rfl
    · exact whiskerLeft_snd_assoc _ _ _

private theorem exists_reflectedInertDecomposition_with_leg [KanComplex (unaryFiber r)]
    (hr : IsInfinityOperad r) {x : O _⦋0⦌}
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    {N : FinitePointed.{u}} (j : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x)
    (he : IsInertEdgeKO r (e ≫ sourceFiberMap r x))
    (hbase : e ≫ fiberTarget r x ≫ r = nerveEdge (FinitePointed.ρ N j)) :
    ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ sourceFiber r x,
      discreteConeLeg j ≫ d = e ∧ d ≫ fiberTarget r x ≫ r = inertCone N ∧
      IsFiberInertDecomposition d ∧ IsFiberInertDecomposition (d ≫ H.retraction ≫ nullSourceFiberInclusion r x) := by
  let a := edgeSource e
  obtain ⟨M, f, hf⟩ := exists_unaryArrowAt hx a
  have hM := target_over r (arrowAt x a) hf
  rw [target_arrowAt] at hM
  have hN := source_over (fiberTarget r x ≫ r) e hbase
  change (fiberTarget r x ≫ r).app (op ⦋0⦌) a = _ at hN
  have eMN : M = N := congrArg (fun d : ComposableArrows _ 0 ↦ d.obj 0) (hM.symm.trans hN)
  subst M
  have all (k : ULift.{u} (Fin N.arity)) :
      ∃ E : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x,
        stdSimplex.δ (1 : Fin 2) ≫ E = SSet.const a ∧
        IsInertEdgeKO r (E ≫ sourceFiberMap r x) ∧
        (E ≫ fiberTarget r x) ≫ r = nerveEdge (FinitePointed.ρ N k) ∧
        arrowAt x (edgeTarget E) ≫ r = nerveEdge (f ≫ FinitePointed.ρ N k) ∧ (k = j → E = e) := by
    by_cases h : k = j
    · subst k
      refine ⟨e, ?_, he, (Category.assoc _ _ _).trans hbase, ?_, fun _ ↦ rfl⟩
      · rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
      · exact arrowAt_target_of_fiberEdge e f (FinitePointed.ρ N j) hf hbase
    · obtain ⟨E, h₁, h₂, h₃, h₄⟩ := exists_projection_in_sourceFiber hr a hf k
      exact ⟨E, h₁, h₂, h₃, h₄, fun h' ↦ (h h').elim⟩
  choose E hs hE hEv hE' hj using all
  obtain ⟨d, hd, _, hbase, hd₀, hd₁, _⟩ :=
    reflectedInertDecomposition_of_projections hH a hf E hs hE hEv hE'
  exact ⟨d, (hd j).trans (hj j rfl), hbase, hd₀, hd₁⟩

private theorem baseCone_isRelativeLimitDiagram {N : FinitePointed.{u}}
    (hr : IsInfinityOperad r) (d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O)
    (hd : d ≫ r = inertCone N) (hlegs : ∀ j, IsInertEdge r (discreteConeLeg j ≫ d)) :
    IsRelativeLimitDiagram r d := by
  let a := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ d)
  refine HigherAlgebra.Operad.isRelativeLimitDiagram_of_isInertEdge (g := FinitePointed.ρ N) (x := a)
    hr.1 hr.2.1 (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1)))
    (fun s ↦ (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl) ?_ ?_ hlegs ?_
  · change r.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ d)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hd, point_inertCone]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  · exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  · intro j
    rw [Category.assoc, hd, leg_inertCone]

private theorem preservesFiberInert_of_projections [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (F : sourceFiber r x ⟶ C) (hF : F ≫ q = fiberTarget r x)
    (h : ∀ (N : FinitePointed.{u}) (j : ULift.{u} (Fin N.arity))
      (e : (Δ[1] : SSet.{u}) ⟶ sourceFiber r x),
      IsInertEdgeKO r (e ≫ sourceFiberMap r x) →
      e ≫ fiberTarget r x ≫ r = nerveEdge (FinitePointed.ρ N j) →
      IsInertEdge (q ≫ r) (e ≫ F)) : preservesFiberInert r q x F := by
  have h₀ : InnerFibration (evalAtVertex v0 O) := by
    have h := (isBifibration_arrowEndpoint O).isCartesianFibration_snd.innerFibration
    rw [lift_snd] at h
    exact h
  have : InnerFibration (e₀ r) := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
      (mem_innerFibrations _))
  let D := sourceFiber r x
  let t := fiberTarget r x
  let p := t ≫ r
  let s := q ≫ r
  have : InnerFibration (pullback.snd (e₀ r) (SSet.const x : Δ[0] ⟶ O)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (e₀ r) (SSet.const x : Δ[0] ⟶ O)) (mem_innerFibrations _))
  have : D.Quasicategory := quasicategory_of_innerFibration
    (pullback.snd (e₀ r) (SSet.const x : Δ[0] ⟶ O))
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have hs : F ≫ s = p := by dsimp only [s, p, t]; rw [← Category.assoc, hF]
  have mapOver {a b : D _⦋0⦌} (E : Edge a b) {M N : FinitePointed.{u}}
      {k : M ⟶ N} (hE : EdgeOver p E k) : EdgeOver s (E.map F) k := by
    rw [← symm_edge_comp_eq_nerveEdge_iff] at hE ⊢
    rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hs]
  have mapProjection {a b : D _⦋0⦌} (E : Edge a b) {N : FinitePointed.{u}}
      (j : ULift.{u} (Fin N.arity)) (hE : EdgeOver p E (FinitePointed.ρ N j))
      (hi : IsInertEdge r (SSet.yonedaEquiv.symm E.edge ≫ t)) :
      IsCocartesianLift s (E.map F) (FinitePointed.ρ N j) := by
    refine ⟨mapOver E hE, ?_⟩
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    refine (h N j _ ⟨?_, hi⟩ ((symm_edge_comp_eq_nerveEdge_iff E _).2 hE)).2
    rw [Category.assoc, sourceFiber_source, SSet.comp_const]
    exact HigherAlgebra.Operad.isInertEdge_const r x
  intro e he
  let E : Edge (edgeSource e) (edgeTarget e) := Edge.mk (SSet.yonedaEquiv e)
    (edge_δ_one e) (edge_δ_zero e)
  have he' : SSet.yonedaEquiv.symm E.edge = e := SSet.yonedaEquiv.symm_apply_apply _
  obtain ⟨⟨M, N, k, hk, hkI⟩, hke⟩ := he.2
  have hkp : e ≫ p = nerveEdge k := (Category.assoc _ _ _).symm.trans hk
  have hE : EdgeOver p E k := (symm_edge_comp_eq_nerveEdge_iff E _).1 (he'.symm ▸ hkp)
  obtain ⟨N', f, hf⟩ := exists_unaryArrowAt hx (edgeTarget e)
  have hN' := target_over r _ hf
  rw [target_arrowAt] at hN'
  have eq : N' = N := congrArg (fun d : ComposableArrows _ 0 ↦ d.obj 0) (hN'.symm.trans hE.target)
  subst N'
  choose en ens hei hen _ using fun j ↦ exists_projection_in_sourceFiber hr (edgeTarget e) hf j
  let E' (j : ULift.{u} (Fin N.arity)) : Edge (edgeTarget e) (edgeTarget (en j)) :=
    Edge.mk (SSet.yonedaEquiv (en j)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ens j, SSet.yonedaEquiv_const]) (edge_δ_zero _)
  have hen' (j) : SSet.yonedaEquiv.symm (E' j).edge = en j := SSet.yonedaEquiv.symm_apply_apply _
  have hE' (j) : EdgeOver p (E' j) (FinitePointed.ρ N j) :=
    (symm_edge_comp_eq_nerveEdge_iff (E' j) _).1 ((hen' j).symm ▸ (Category.assoc _ _ _).symm.trans (hen j))
  choose d τ using fun j ↦ exists_compStruct E (E' j)
  rw [← he', SSet.yonedaEquiv_symm_comp, ← Edge.map_edge]
  refine isInertEdge_iff.2 ⟨M, N, k, hkI, mapOver E hE,
    (isCocartesianEdge_iff_forall_ρ hc.1 hc.2.1 hkI (mapOver E hE)
      (fun j ↦ mapProjection (E' j) j (hE' j) ((hen' j).symm ▸ (hei j).2))
      (fun j ↦ (τ j).some.map F)).2 ?_⟩
  intro j
  obtain ⟨i, hi⟩ := HigherAlgebra.Operad.exists_comp_ρ_eq hkI j
  have hd : EdgeOver p (d j) (FinitePointed.ρ M i) := hi ▸ hE.comp (τ j).some (hE' j)
  have hdi : IsInertEdge r (SSet.yonedaEquiv.symm (d j).edge ≫ t) := by
    rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge]
    refine isInertEdge_iff.2 ⟨M, _, _, FinitePointed.isInert_ρ M i, hd, ?_⟩
    refine (isCocartesianEdge_iff_of_compStruct ((τ j).some.map t) ?_).1 ?_
    · rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he']
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hen']
      exact (hei j).2.2
  exact (mapProjection (d j) i hd hdi).2

/-- A limit at the identity of a unary source extends to an inert-preserving cone of families
with the prescribed restriction to null arrows. -/
private theorem exists_inertCone_sourceFiber [KanComplex (unaryFiber r)]
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {H : ReflectionHomotopy (nullSourceFiberInclusion r x)} (hH : IsFiberDeletion H)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (f : K ⊗ sourceFiber r x ⟶ C) (b : simplicialLeftCone K ⊗ nullSourceFiber r x ⟶ C)
    (hf : f ≫ q = snd _ _ ≫ fiberTarget r x)
    (hb : b ≫ q = snd _ _ ≫ nullSourceFiberInclusion r x ≫ fiberTarget r x)
    (hfb : K ◁ nullSourceFiberInclusion r x ≫ f =
      simplicialLeftConeDiagram.app K ▷ nullSourceFiber r x ≫ b)
    (hi : ∀ v, preservesFiberInert r q x (sliceRight f v))
    (hib : ∀ v (e : (Δ[1] : SSet.{u}) ⟶ nullSourceFiber r x),
      IsInertEdgeKO r (e ≫ nullSourceFiberInclusion r x ≫ sourceFiberMap r x) →
      IsInertEdge (q ≫ r) (e ≫ sliceRight b v))
    (a₀ : (sourceFiber r x) _⦋0⦌) (h₀ : arrowAt x a₀ = SSet.const x)
    (c : simplicialLeftCone K ⟶ C)
    (hci : simplicialLeftConeDiagram.app K ≫ c = sliceLeft f a₀)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c) :
    ∃ P : simplicialLeftCone K ⊗ sourceFiber r x ⟶ C,
      simplicialLeftConeDiagram.app K ▷ sourceFiber r x ≫ P = f ∧
      simplicialLeftCone K ◁ nullSourceFiberInclusion r x ≫ P = b ∧
      P ≫ q = snd _ _ ≫ fiberTarget r x ∧
      (∀ v, preservesFiberInert r q x (sliceRight P v)) ∧
      IsRelativeLimitDiagram q (sliceLeft P a₀) := by
  let D := sourceFiber r x
  let i := nullSourceFiberInclusion r x
  let L := simplicialLeftCone K
  let t := fiberTarget r x
  let σ := snd L D ≫ t
  have hfσ : f ≫ q = simplicialLeftConeDiagram.app K ▷ D ≫ σ := by
    rw [hf]
    exact (whiskerRight_snd_assoc _ _ _).symm
  have hbσ : b ≫ q = L ◁ i ≫ σ := by
    rw [hb]
    exact (whiskerLeft_snd_assoc _ _ _).symm
  let : Mono i := mono_nullSourceFiberInclusion x
  obtain ⟨G, hGK, hGN, hGR, hGq, hGv⟩ := exists_family_of_arrows H hq.2 f b σ hfσ hbσ hfb
    (fun a ↦ by
      obtain ⟨g, hgK, hg₁, hgq, hl⟩ := exists_unitArrowCone hx hH hr hc hq f b hf hb hfb hi hib
        a₀ h₀ c hci hcq hcl a
      exact ⟨g, hgK, hg₁, hgq.trans (whiskerLeft_snd_assoc _ _ _).symm, hl⟩)
  have eK : simplicialLeftConeDiagram.app K ▷ D ≫ ι₀ ≫ G = f := by
    rw [← ι₀_comp_assoc, hGK, H.ι₀_arrows]
  have eN : L ◁ i ≫ ι₀ ≫ G = b := by
    rw [← ι₀_comp_assoc, hGN, ι₀_fst_assoc]
  have eQ : (ι₀ ≫ G) ≫ q = σ := by rw [Category.assoc, hGq, H.ι₀_arrows]
  have base (v : L _⦋0⦌) : sliceRight (ι₀ ≫ G) v ≫ q = t := by
    rw [sliceRight, Category.assoc, eQ]
    change lift (SSet.const v) (𝟙 D) ≫ snd L D ≫ t = _
    rw [lift_snd_assoc, Category.id_comp]
  refine ⟨ι₀ ≫ G, eK, eN, eQ, fun v ↦ ?_, ?_⟩
  · obtain rfl | ⟨k, rfl⟩ : v = simplicialLeftConeVertex K ∨ ∃ k, leftConeBaseVertex k = v := by
      rcases HigherToposTheory.MarkedSSet.leftCone_vertex_cases K (SSet.yonedaEquiv.symm v) with
        hv | ⟨k, hk⟩
      · exact .inl ((Equiv.apply_symm_apply _ v).symm.trans (congrArg SSet.yonedaEquiv hv))
      · refine .inr ⟨SSet.yonedaEquiv k, ?_⟩
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v, ← hk, SSet.yonedaEquiv_comp]
        rfl
    swap
    · have eq : sliceRight (ι₀ ≫ G) (leftConeBaseVertex k) = sliceRight f k := by
        rw [← eK, sliceRight, sliceRight, lift_whiskerRight_assoc, SSet.const_comp]
        rfl
      rw [eq]
      exact hi k
    let v := simplicialLeftConeVertex K
    apply preservesFiberInert_of_projections hx hr hc _ (base v)
    intro N j e he hei
    obtain ⟨d, hd, hbase, hd₀, hd₁⟩ := exists_reflectedInertDecomposition_with_leg hr hx hH j e he hei
    let J := nerve (Discrete (ULift.{u} (Fin N.arity)))
    let T := simplicialLeftCone J
    let F : (T ⊗ L) ⊗ (Δ[1] : SSet.{u}) ⟶ C := ((β_ T L).hom ≫ L ◁ d) ▷ Δ[1] ≫ G
    have col (w : L _⦋0⦌) : lift (𝟙 T) (SSet.const w) ▷ Δ[1] ≫ F =
        d ▷ Δ[1] ≫ lift (SSet.const w) (𝟙 D) ▷ Δ[1] ≫ G := by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _),
        lift_braiding_hom, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp,
        Category.comp_id]
    have row (y : T _⦋0⦌) : lift (SSet.const y) (𝟙 L) ▷ Δ[1] ≫ F =
        lift (𝟙 L) (SSet.const (d.app (op ⦋0⦌) y)) ▷ Δ[1] ≫ G := by
      rw [← comp_whiskerRight_assoc, ← Category.assoc (lift _ _), lift_braiding_hom,
        lift_whiskerLeft, SSet.const_comp]
    have lim := isArrowLimitDiagram_productLeftCones hq.2 F (fun y ↦ by
      rw [row]
      exact hGv _) fun k ↦ by
        rw [col]
        have : lift (SSet.const (leftConeBaseVertex k)) (𝟙 D) ▷ Δ[1] ≫ G =
            H.homotopy ≫ sliceRight f k := by
          have eq := lift_arrows_const H f (𝟙 D) k
          rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, id_whiskerRight,
            Category.id_comp, ← hGK, ← comp_whiskerRight_assoc, lift_whiskerRight,
            SSet.const_comp] at eq
          exact eq
        rw [this]
        apply isArrowLimitDiagram_of_inertDecompositions hd₀ hd₁ hr hc hq _ _ (hi k)
        rw [sliceRight, Category.assoc, hf, lift_snd_assoc, Category.id_comp]
    have limv : IsArrowLimitDiagram q (d ▷ Δ[1] ≫ lift (SSet.const v) (𝟙 D) ▷ Δ[1] ≫ G) := by
      rw [← col]
      exact lim
    let A := d ▷ Δ[1] ≫ lift (SSet.const v) (𝟙 D) ▷ Δ[1] ≫ G
    have src : ι₀ ≫ A = d ≫ sliceRight (ι₀ ≫ G) v := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc]
      rfl
    have tgt : ι₁ ≫ A = d ≫ H.retraction ≫ sliceRight b v := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, hGR, lift_whiskerLeft_assoc, sliceRight,
        comp_lift_assoc, comp_lift_assoc, comp_lift_assoc]
      simp only [SSet.comp_const, Category.comp_id]
      rw [show (𝟙 D) ≫ H.retraction = H.retraction from Category.id_comp _]
    have below : (ι₀ ≫ A) ≫ q = d ≫ t := by rw [src, Category.assoc, base]
    have leg (k : ULift.{u} (Fin N.arity)) : IsInertEdge r (discreteConeLeg k ≫ d ≫ t) := (hd₀.inertLeg k).2
    have limitTgt : IsRelativeLimitDiagram q (ι₁ ≫ A) := by
      rw [tgt, ← Category.assoc d]
      refine hd₁.isRelativeLimitDiagram_of_factor hr hc hq i (d ≫ H.retraction)
        (Category.assoc _ _ _) (sliceRight b v) ?_ (hib v)
      rw [sliceRight, Category.assoc, hb, lift_snd_assoc, Category.id_comp]
    have limitSrc := limv.isRelativeLimitDiagram_ι₀_of_exists hq.2 limitTgt (by
      obtain ⟨c', hc₁, hc₂, hl, -⟩ := hq.exists_inertLimitLift hc hr N
        (simplicialLeftConeDiagram.app J ≫ ι₀ ≫ A) (d ≫ t)
        ((Category.assoc _ _ _).trans hbase) (fun k ↦ by rw [← Category.assoc]; exact leg k)
        (calc
          (simplicialLeftConeDiagram.app J ≫ ι₀ ≫ A) ≫ q =
              simplicialLeftConeDiagram.app J ≫ ((ι₀ ≫ A) ≫ q) := Category.assoc _ _ _
          _ = _ := congrArg (simplicialLeftConeDiagram.app J ≫ ·) below)
      exact ⟨c', hc₁, hc₂.trans below.symm, hl⟩)
    rw [src] at limitSrc
    have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
    have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
    have limitBase : IsRelativeLimitDiagram r ((d ≫ sliceRight (ι₀ ≫ G) v) ≫ q) := by
      rw [Category.assoc, base]
      exact baseCone_isRelativeLimitDiagram hr _ ((Category.assoc _ _ _).trans hbase)
        (fun k ↦ by rw [← Category.assoc]; exact leg k)
    have limitWhole := (isRelativeLimitDiagram_iff_comp q r limitBase).1 limitSrc
    rw [← hd, Category.assoc]
    exact isInertEdge_of_isRelativeLimitDiagram hc (by
      rw [Category.assoc, ← Category.assoc (sliceRight (ι₀ ≫ G) v), base]
      exact hbase) limitWhole j
  · have e : sliceLeft (ι₀ ≫ G) a₀ = ι₀ ≫ lift (𝟙 L) (SSet.const a₀) ▷ Δ[1] ≫ G := by
      rw [ι₀_comp_assoc]
      rfl
    have hx₀ : arrowAt x a₀ ≫ r = nerveEdge (𝟙 (FinitePointed.obj 1)) := by
      have hconst : nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) =
          (SSet.const (nerveVertex (FinitePointed.obj 1)) : Δ[1] ⟶ FinitePointed.nerve) :=
        SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm
      rw [h₀, SSet.const_comp, hx]
      exact hconst.symm
    have hx' : (H.retraction ≫ i ≫ t ≫ r).app (op ⦋0⦌) a₀ =
        ComposableArrows.mk₀ (FinitePointed.obj 0) := reflectedIdentityArity x hH a₀ hx₀
    have ha : t.app (op ⦋0⦌) a₀ = x := by
      rw [← target_arrowAt, h₀]
      exact const_at_vertex _ _
    rw [e]
    refine (hGv a₀).isRelativeLimitDiagram_ι₀_of_exists hq.2 ?_ ?_
    · rw [ι₁_comp_assoc, hGR, lift_whiskerLeft_assoc, SSet.const_comp]
      refine hq.isRelativeLimitDiagram_of_over_zero hc.2.1 hr.2.1 _ fun v ↦ ?_
      rw [← hx']
      change ((sliceLeft b (H.retraction.app _ a₀) ≫ q) ≫ r).app _ v = _
      have hb' : sliceLeft b (H.retraction.app (op ⦋0⦌) a₀) ≫ q =
          SSet.const (t.app (op ⦋0⦌) (i.app (op ⦋0⦌) (H.retraction.app (op ⦋0⦌) a₀))) := by
        rw [sliceLeft, Category.assoc, hb, lift_snd_assoc, SSet.const_comp]
        rfl
      rw [hb', SSet.const_comp, const_at_vertex]
      rfl
    · refine ⟨c, hci.trans ?_, hcq.trans ?_, hcl⟩
      · rw [← e, ← eK, sliceLeft, sliceLeft, lift_whiskerRight_assoc, comp_lift_assoc, SSet.comp_const]
        rfl
      · change SSet.const x = (ι₀ ≫ lift (𝟙 L) (SSet.const a₀) ▷ Δ[1] ≫ G) ≫ q
        rw [← e, sliceLeft, Category.assoc, eQ]
        change SSet.const x = lift (𝟙 L) (SSet.const a₀) ≫ snd L D ≫ t
        rw [lift_snd_assoc, SSet.const_comp, ha]

section ConstantFiber

variable {Y P T T' : SSet.{u}} {p : Y ⟶ O} {π : P ⟶ O} {x : O _⦋0⦌}

private abbrev constantFiber (p : Y ⟶ O) (x : O _⦋0⦌) :=
  pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O)

private def constantPullbackIso (T : SSet.{u}) (p : Y ⟶ O) (x : O _⦋0⦌) :
    T ⊗ constantFiber p x ≅ pullback (SSet.const x : T ⟶ O) p where
  hom := pullback.lift (fst T (constantFiber p x)) (snd T (constantFiber p x) ≫ pullback.fst p _)
    (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  inv := lift (pullback.fst _ p)
    (pullback.lift (pullback.snd _ p) (stdSimplex.isTerminalObj₀.from _) (by
      rw [← pullback.condition, SSet.comp_const, SSet.comp_const]))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private def fiberDiagramMap (g : T ⟶ P) (hg : g ≫ π = SSet.const x) :
    T ⊗ constantFiber p x ⟶ pullback π p :=
  pullback.lift (fst T (constantFiber p x) ≫ g) (snd T (constantFiber p x) ≫ pullback.fst p _)
    (by rw [Category.assoc, hg, SSet.comp_const, Category.assoc, pullback.condition,
      SSet.comp_const, SSet.comp_const])

private abbrev fiberDiagram (ev : pullback π p ⟶ C) (g : T ⟶ P) (hg : g ≫ π = SSet.const x) :
    T ⊗ constantFiber p x ⟶ C := fiberDiagramMap (p := p) g hg ≫ ev

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberDiagram_eq_eval (ev : pullback π p ⟶ C) (g : T ⟶ P)
    (hg : g ≫ π = SSet.const x) :
    fiberDiagram ev g hg = (constantPullbackIso T p x).hom ≫ relativePushforwardEval ev g hg := by
  rw [relativePushforwardEval_eq_pullbackMap, ← Category.assoc]
  apply congrArg (· ≫ ev)
  apply pullback.hom_ext <;> simp [fiberDiagramMap, constantPullbackIso]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberDiagram_comp (ev : pullback π p ⟶ C) (g : T ⟶ P)
    (hg : g ≫ π = SSet.const x) (a : T' ⟶ T) :
    a ▷ constantFiber p x ≫ fiberDiagram ev g hg =
      fiberDiagram ev (a ≫ g) (by rw [Category.assoc, hg, SSet.comp_const]) := by
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [fiberDiagramMap, Category.assoc]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberDiagram_over {b : Y ⟶ O} {ev : pullback π p ⟶ C}
    (hev : ev ≫ q = pullback.snd _ _ ≫ b) (g : T ⟶ P) (hg : g ≫ π = SSet.const x) :
    fiberDiagram ev g hg ≫ q = snd T (constantFiber p x) ≫ pullback.fst p _ ≫ b := by
  rw [Category.assoc, hev, fiberDiagramMap, pullback.lift_snd_assoc, Category.assoc]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem exists_fiberDiagram {b : Y ⟶ O} {ev : pullback π p ⟶ C}
    {hev : ev ≫ q = pullback.snd _ _ ≫ b} (h : IsPushforward Y p b q P π ev hev)
    (F : T ⊗ constantFiber p x ⟶ C)
    (hF : F ≫ q = snd T (constantFiber p x) ≫ pullback.fst p _ ≫ b) :
    ∃ (g : T ⟶ P) (hg : g ≫ π = SSet.const x), fiberDiagram ev g hg = F := by
  let I := constantPullbackIso T p x
  have hF' : (I.inv ≫ F) ≫ q = pullback.snd (SSet.const x : T ⟶ O) p ≫ b := by
    rw [Category.assoc, hF]
    simp [I, constantPullbackIso]
  obtain ⟨⟨g, hg⟩, hG⟩ := (h T (SSet.const x)).2 ⟨I.inv ≫ F, hF'⟩
  refine ⟨g, hg, ?_⟩
  have eq : relativePushforwardEval ev g hg = I.inv ≫ F := by
    rw [relativePushforwardEval_eq_pullbackMap]
    exact congrArg Subtype.val hG
  rw [fiberDiagram_eq_eval, eq]
  exact I.hom_inv_id_assoc F

omit [O.Quasicategory] [C.Quasicategory] in
private theorem eq_of_fiberDiagram_eq {b : Y ⟶ O} {ev : pullback π p ⟶ C}
    {hev : ev ≫ q = pullback.snd _ _ ≫ b} (h : IsPushforward Y p b q P π ev hev)
    {g g' : T ⟶ P} (hg : g ≫ π = SSet.const x) (hg' : g' ≫ π = SSet.const x)
    (e : fiberDiagram ev g hg = fiberDiagram ev g' hg') : g = g' := by
  rw [fiberDiagram_eq_eval, fiberDiagram_eq_eval, cancel_epi,
    relativePushforwardEval_eq_pullbackMap, relativePushforwardEval_eq_pullbackMap] at e
  exact congrArg Subtype.val ((h T (SSet.const x)).1 (a₁ := ⟨g, hg⟩) (a₂ := ⟨g', hg'⟩) (Subtype.ext e))

omit [O.Quasicategory] [C.Quasicategory] in
private theorem isRelativePushforward_of_isPushforward {b : Y ⟶ O} {ev : pullback π p ⟶ C}
    {hev : ev ≫ q = pullback.snd _ _ ≫ b} (h : IsPushforward Y p b q P π ev hev) :
    IsRelativePushforward hev := by
  intro T d
  simpa only [relativePushforwardEval_eq_pullbackMap] using h T d

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberPreservesInert_iff_slice {b : Y ⟶ O} {ev : pullback π p ⟶ C}
    (g : T ⟶ P) (hg : g ≫ π = SSet.const x) (v : T _⦋0⦌) :
    FiberPreservesInert r q Y p b P π ev (g.app (op ⦋0⦌) v) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ constantFiber p x,
        IsInertEdge r (e ≫ pullback.fst p _ ≫ p) → IsInertEdge r (e ≫ pullback.fst p _ ≫ b) →
        IsInertEdge (q ≫ r) (e ≫ sliceRight (fiberDiagram ev g hg) v) := by
  let D := constantFiber p x
  let vx := SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) v)
  have hvx : vx = (SSet.const v : (Δ[0] : SSet.{u}) ⟶ T) ≫ g := by
    apply SSet.yonedaEquiv.injective
    dsimp only [vx]
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hbase : vx ≫ π = SSet.const x := by rw [hvx, Category.assoc, hg, SSet.comp_const]
  let B := pullback (vx ≫ π) p
  let n : D ⟶ B := pullback.lift (pullback.snd p _) (pullback.fst p _)
    (by rw [hbase, pullback.condition])
  let m : B ⟶ D := pullback.lift (pullback.snd (vx ≫ π) p) (pullback.fst (vx ≫ π) p)
    (pullback.condition.symm.trans (congrArg (pullback.fst (vx ≫ π) p ≫ ·) hbase))
  let k : B ⟶ pullback π p := pullback.map (vx ≫ π) p π p vx (𝟙 Y) (𝟙 O) (by simp) (by simp)
  have hEval : n ≫ k ≫ ev = sliceRight (fiberDiagram ev g hg) v := by
    rw [sliceRight, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, k, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
        n, fiberDiagramMap, lift_fst_assoc]
      rw [hvx, ← Category.assoc, SSet.comp_const]
    · simp only [Category.assoc, k, pullback.map, pullback.lift_snd, Category.comp_id,
        n, fiberDiagramMap, lift_snd_assoc]
      exact (Category.id_comp (pullback.fst p (SSet.const x : Δ[0] ⟶ O))).symm
  have hn : m ≫ n = 𝟙 B := by
    apply pullback.hom_ext <;> simp [n, m]
  change (∀ e : (Δ[1] : SSet.{u}) ⟶ B,
    IsInertEdge r (e ≫ pullback.snd _ _ ≫ p) → IsInertEdge r (e ≫ pullback.snd _ _ ≫ b) →
    IsInertEdge (q ≫ r) (e ≫ k ≫ ev)) ↔ _
  constructor
  · intro h e h₀ h₁
    rw [← hEval, ← Category.assoc]
    apply h
    · simpa only [Category.assoc, n, pullback.lift_snd_assoc] using h₀
    · simpa only [Category.assoc, n, pullback.lift_snd_assoc] using h₁
  · intro h e h₀ h₁
    have he : IsInertEdge (q ≫ r) ((e ≫ m) ≫ sliceRight (fiberDiagram ev g hg) v) := h _ (by
      simpa only [Category.assoc, m, pullback.lift_fst_assoc] using h₀) (by
      simpa only [Category.assoc, m, pullback.lift_fst_assoc] using h₁)
    rwa [Category.assoc, ← hEval, reassoc_of% hn] at he

end ConstantFiber

section ShapeReplacement

variable {A B : SSet.{u}} [B.Quasicategory] {θ : A ⟶ B} [InnerFibration θ]
  {ν : B ⟶ O} [InnerFibration ν] [InnerFibration q] {δ : A ⟶ C} {x : O _⦋0⦌}

private theorem relativeLimits_of_quasicategoryShapes (hδ : δ ≫ q = θ ≫ ν)
    (hKnown : ∀ (J : SSet.{u}) [J.Quasicategory] (p : J ⟶ A) (b : simplicialLeftCone J ⟶ B),
      simplicialLeftConeDiagram.app J ≫ b = p ≫ θ → b ≫ ν = SSet.const x →
      ∀ c : simplicialLeftCone J ⟶ C,
        simplicialLeftConeDiagram.app J ≫ c = p ≫ δ → c ≫ q = SSet.const x →
        IsRelativeLimitDiagram q c →
      (∃ g : simplicialLeftCone J ⟶ A, simplicialLeftConeDiagram.app J ≫ g = p ∧ g ≫ θ = b ∧
        IsRelativeLimitDiagram q (g ≫ δ)) ∧
      ∀ g : simplicialLeftCone J ⟶ A, simplicialLeftConeDiagram.app J ≫ g = p → g ≫ θ = b →
        (IsRelativeLimitDiagram θ g ↔ IsRelativeLimitDiagram q (g ≫ δ)))
    (p : K ⟶ A) (b : simplicialLeftCone K ⟶ B)
    (hp : simplicialLeftConeDiagram.app K ≫ b = p ≫ θ) (hb : b ≫ ν = SSet.const x)
    (c : simplicialLeftCone K ⟶ C) (hci : simplicialLeftConeDiagram.app K ≫ c = p ≫ δ)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c) :
    (∃ g : simplicialLeftCone K ⟶ A, simplicialLeftConeDiagram.app K ≫ g = p ∧ g ≫ θ = b ∧
      IsRelativeLimitDiagram q (g ≫ δ)) ∧
    ∀ g : simplicialLeftCone K ⟶ A, simplicialLeftConeDiagram.app K ≫ g = p → g ≫ θ = b →
      (IsRelativeLimitDiagram θ g ↔ IsRelativeLimitDiagram q (g ≫ δ)) := by
  let J := SSet.quasicategoryReplacement.obj K
  let j : K ⟶ J := SSet.quasicategoryReplacementUnit.app K
  let jL := simplicialLeftConeFunctor.map j
  let ℓ := simplicialLeftConeDiagram.app K
  let ℓ' := simplicialLeftConeDiagram.app J
  have jI : innerAnodyneExtensions j := SSet.innerAnodyneExtensions_quasicategoryReplacementUnit K
  have jA : LeanFormalizations.Quasicategories.leftAnodyneExtensions j :=
    (MorphismProperty.antitone_llp LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations) _ jI
  have jN : ℓ ≫ jL = j ≫ ℓ' := (simplicialLeftConeDiagram.naturality j).symm
  have : HasLiftingProperty j ν := jI _ (mem_innerFibrations ν)
  let sqB : CommSq (ℓ ≫ b) j ν (SSet.const x : J ⟶ O) :=
    ⟨by rw [Category.assoc, hb, SSet.comp_const, SSet.comp_const]⟩
  let b₀ := sqB.lift
  have hb₀ : j ≫ b₀ = ℓ ≫ b := sqB.fac_left
  have hν : b₀ ≫ ν = SSet.const x := sqB.fac_right
  obtain ⟨b', hjB, hBK, hBq⟩ := exists_leftCone_extension ν jA b b₀ (SSet.const x)
    hb₀.symm (hb.trans (SSet.comp_const _ _).symm) (hν.trans (SSet.comp_const _ _).symm)
  have : HasLiftingProperty j θ := jI _ (mem_innerFibrations θ)
  let sqA : CommSq p j θ b₀ := ⟨hp.symm.trans hb₀.symm⟩
  let p' := sqA.lift
  have hjp : j ≫ p' = p := sqA.fac_left
  have hpθ : p' ≫ θ = b₀ := sqA.fac_right
  have hbase : (p' ≫ δ) ≫ q = SSet.const x := by
    rw [Category.assoc, hδ, ← Category.assoc p', hpθ, hν]
  obtain ⟨c', hjC, hCK, hCq⟩ := exists_leftCone_extension q jA c (p' ≫ δ) (SSet.const x)
    (by rw [← Category.assoc, hjp]; exact hci)
    (hcq.trans (SSet.comp_const _ _).symm) (hbase.trans (SSet.comp_const _ _).symm)
  have hcl' : IsRelativeLimitDiagram q c' :=
    (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q jA c').2 (hjC.symm ▸ hcl)
  obtain ⟨⟨g', hgK, hgB, hgq⟩, test⟩ := hKnown J p' b' (hBK.trans hpθ.symm) hBq c' hCK hCq hcl'
  refine ⟨⟨jL ≫ g', ?_, ?_, ?_⟩, fun g hgK' hgB' ↦ ?_⟩
  · rw [← Category.assoc, jN, Category.assoc, hgK, hjp]
  · rwa [Category.assoc, hgB]
  · rw [Category.assoc]
    exact (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q jA (g' ≫ δ)).1 hgq
  · have : A.Quasicategory := quasicategory_of_innerFibration θ
    obtain ⟨g'', hjg, hgK'', hgB''⟩ := exists_leftCone_extension θ jA g p' b'
      (hgK'.trans hjp.symm) (hgB'.trans hjB.symm) (hpθ.trans hBK.symm)
    rw [← hjg, Category.assoc]
    exact (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions θ jA g'').symm.trans
      ((test g'' hgK'' hgB'').trans
        (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q jA (g'' ≫ δ)))

end ShapeReplacement

section ModulePushforward

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherToposTheory.SimplicialMap (isCategoricalFibration_iff_categoricalFibrations)

variable {MMod AAlg : SSet.{u}} {πM : MMod ⟶ O} {πA : AAlg ⟶ O}
  {evM : pullback πM (e₀ r) ⟶ C} {evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C}
  {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
  {hevA : evA ≫ q = pullback.snd πA ((nullArrows r).ι ≫ e₀ r) ≫ (nullArrows r).ι ≫ e₁ r}

private abbrev nullAlgebraProperty (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (πA : AAlg ⟶ O) (evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C) :
    ObjectProperty AAlg.HomotopyCategory :=
  fun v ↦ FiberPreservesInert r q (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
    ((nullArrows r).ι ≫ e₁ r) AAlg πA evA (HomotopyCategory.objEquiv v)

private abbrev nullAlgebras (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (πA : AAlg ⟶ O) (evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C) : AAlg.Subcomplex :=
  fullSubcategory AAlg (nullAlgebraProperty r q πA evA)

omit [O.Quasicategory] [C.Quasicategory] in
private theorem exists_pushforwardNullRestriction
    (hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA)
    (Q : AAlg.Subcomplex) (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (Q : SSet.{u}))
    (hθ : θ ≫ Q.ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πA
        ((nullArrows r).ι ≫ e₀ r) (θ ≫ Q.ι) (𝟙 _) (𝟙 O) (by simp [hθ]) (by simp) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM) :
    ∃ (ρ : MMod ⟶ AAlg) (hρ : ρ ≫ πA = πM),
      relativePushforwardEval evA ρ hρ =
        pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
          (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM ∧
      θ ≫ Q.ι = (ModTilde r q πM evM).ι ≫ ρ := by
  let m := (ModTilde r q πM evM).ι
  let i := (nullArrows r).ι
  let F := pullback.map πM (i ≫ e₀ r) πM (e₀ r) (𝟙 MMod) i (𝟙 O) (by simp) (by simp)
  obtain ⟨⟨ρ, hρ⟩, hρev⟩ := (isRelativePushforward_of_isPushforward hA MMod πM).2 ⟨F ≫ evM, by
    rw [Category.assoc, hevM, ← Category.assoc]
    simp [F, i]⟩
  have hE : relativePushforwardEval evA ρ hρ = F ≫ evM := congrArg Subtype.val hρev
  refine ⟨ρ, hρ, hE, ?_⟩
  have ht : (θ ≫ Q.ι) ≫ πA = m ≫ πM := (Category.assoc _ _ _).trans hθ
  have hm : (m ≫ ρ) ≫ πA = m ≫ πM := (Category.assoc _ _ _).trans (congrArg (m ≫ ·) hρ)
  refine congrArg Subtype.val ((isRelativePushforward_of_isPushforward hA _ (m ≫ πM)).1
    (a₁ := ⟨θ ≫ Q.ι, ht⟩) (a₂ := ⟨m ≫ ρ, hm⟩) (Subtype.ext ?_))
  change relativePushforwardEval evA (θ ≫ Q.ι) ht = relativePushforwardEval evA (m ≫ ρ) hm
  rw [relativePushforwardEval_eq_pullbackMap, relativePushforwardEval_eq_pullbackMap]
  let G := pullback.map (m ≫ πM) (i ≫ e₀ r) πM (i ≫ e₀ r) m (𝟙 _) (𝟙 O) (by simp) (by simp)
  have e₁ : pullback.map (m ≫ πM) (i ≫ e₀ r) πM (e₀ r) m i (𝟙 O) (by simp) (by simp) = G ≫ F := by
    apply pullback.hom_ext <;> simp [F, G]
  have e₂ : pullback.map (m ≫ πM) (i ≫ e₀ r) πA (i ≫ e₀ r) (m ≫ ρ) (𝟙 _) (𝟙 O)
      (by simp [hm]) (by simp) = G ≫ pullback.map πM (i ≫ e₀ r) πA (i ≫ e₀ r) ρ (𝟙 _)
        (𝟙 O) (by simp [hρ]) (by simp) := by
    apply pullback.hom_ext <;> simp [G]
  rw [e₂, Category.assoc, ← relativePushforwardEval_eq_pullbackMap evA ρ hρ, hE,
    ← Category.assoc, ← e₁]
  exact hθev

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberDiagram_nullRestriction {T : SSet.{u}} {x : O _⦋0⦌}
    {ρ : MMod ⟶ AAlg} (hρ : ρ ≫ πA = πM)
    (hE : relativePushforwardEval evA ρ hρ =
      pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM)
    (g : T ⟶ MMod) (hg : g ≫ πM = SSet.const x) :
    fiberDiagram evA (g ≫ ρ) (by rw [Category.assoc, hρ, hg]) =
      T ◁ nullSourceFiberInclusion r x ≫ fiberDiagram evM g hg := by
  let G : T ⊗ nullSourceFiber r x ⟶ pullback πM ((nullArrows r).ι ≫ e₀ r) :=
    fiberDiagramMap (p := (nullArrows r).ι ≫ e₀ r) g hg
  have eqA : fiberDiagram evA (g ≫ ρ) (by rw [Category.assoc, hρ, hg]) =
      G ≫ relativePushforwardEval evA ρ hρ := by
    rw [relativePushforwardEval_eq_pullbackMap evA ρ hρ, ← Category.assoc G]
    apply congrArg (· ≫ evA)
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, G,
        fiberDiagramMap]
    · simp only [Category.assoc, pullback.map, pullback.lift_snd, G,
        fiberDiagramMap, Category.comp_id]
  rw [eqA, hE, ← Category.assoc]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst, G,
      fiberDiagramMap, Category.comp_id, whiskerLeft_fst_assoc]
  · simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, G,
      fiberDiagramMap, whiskerLeft_snd_assoc, nullSourceFiberInclusion_fst x]

omit [O.Quasicategory] in
private theorem diagonalEndpoint (d : O ⟶ (KO r : SSet.{u}))
    (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O)) :
    d ≫ e₀ r = 𝟙 O ∧ d ≫ e₁ r = 𝟙 O := by
  constructor
  · change d ≫ (KO r).ι ≫ evalAtVertex v0 O = _
    rw [← Category.assoc, hd, comp_evalAtVertex, uncurry_curry]
    simp
  · change d ≫ (KO r).ι ≫ evalAtVertex v1 O = _
    rw [← Category.assoc, hd, comp_evalAtVertex, uncurry_curry]
    simp

private def identityInSourceFiber (d : O ⟶ (KO r : SSet.{u})) (hd₀ : d ≫ e₀ r = 𝟙 O)
    (x : O _⦋0⦌) : sourceFiber r x _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const x ≫ d) (𝟙 Δ[0]) (by
    rw [Category.assoc, hd₀, Category.comp_id, Category.id_comp]))

omit [O.Quasicategory] in
private theorem identityInSourceFiber_proj (d : O ⟶ (KO r : SSet.{u})) (hd₀ : d ≫ e₀ r = 𝟙 O)
    (x : O _⦋0⦌) :
    (sourceFiberMap r x).app (op ⦋0⦌) (identityInSourceFiber d hd₀ x) = d.app (op ⦋0⦌) x := by
  rw [identityInSourceFiber, ← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]

omit [O.Quasicategory] in
private theorem arrowAt_identityInSourceFiber (d : O ⟶ (KO r : SSet.{u}))
    (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O)) (x : O _⦋0⦌) :
    arrowAt x (identityInSourceFiber d (diagonalEndpoint d hd).1 x) = SSet.const x := by
  change (functionSpaceVertexEquiv Δ[1] O).symm
    ((KO r).ι.app (op ⦋0⦌) ((sourceFiberMap r x).app _ (identityInSourceFiber _ _ x))) = _
  rw [identityInSourceFiber_proj]
  change (functionSpaceVertexEquiv Δ[1] O).symm ((d ≫ (KO r).ι).app (op ⦋0⦌) x) = _
  rw [hd, LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry, lift_snd]

private def moduleDiagonalEvaluation (evM : pullback πM (e₀ r) ⟶ C)
    (d : O ⟶ (KO r : SSet.{u})) (hd₀ : d ≫ e₀ r = 𝟙 O) : MMod ⟶ C :=
  pullback.lift (𝟙 MMod) (πM ≫ d) (by simp [Category.assoc, hd₀]) ≫ evM

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sliceLeft_fiberDiagram_identity {T : SSet.{u}} {x : O _⦋0⦌}
    (d : O ⟶ (KO r : SSet.{u})) (hd₀ : d ≫ e₀ r = 𝟙 O)
    (g : T ⟶ MMod) (hg : g ≫ πM = SSet.const x) :
    sliceLeft (fiberDiagram evM g hg) (identityInSourceFiber d hd₀ x) =
      g ≫ moduleDiagonalEvaluation evM d hd₀ := by
  rw [sliceLeft, moduleDiagonalEvaluation, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [fiberDiagramMap, Category.assoc]
  · rw [fiberDiagramMap, Category.assoc, Category.assoc g, pullback.lift_snd, pullback.lift_snd,
      lift_snd_assoc,
      ← Category.assoc, hg, SSet.const_comp, identityInSourceFiber_proj, SSet.const_comp]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem moduleDiagonalEvaluation_over
    (hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r)
    (d : O ⟶ (KO r : SSet.{u})) (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O)) :
    moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1 ≫ q = πM := by
  rw [moduleDiagonalEvaluation, Category.assoc, hevM, pullback.lift_snd_assoc,
    Category.assoc, (diagonalEndpoint d hd).2, Category.comp_id]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem fiberDiagram_congr {Y P T : SSet.{u}} {p : Y ⟶ O} {π : P ⟶ O}
    {x : O _⦋0⦌} (ev : pullback π p ⟶ C) {g g' : T ⟶ P}
    (hg : g ≫ π = SSet.const x) (hg' : g' ≫ π = SSet.const x) (e : g = g') :
    fiberDiagram ev g hg = fiberDiagram ev g' hg' := by
  subst e
  rfl

omit [O.Quasicategory] [C.Quasicategory] in
private theorem slicePreservesInert {T : SSet.{u}} {x : O _⦋0⦌} (g : T ⟶ MMod)
    (hg : g ≫ πM = SSet.const x) (v : T _⦋0⦌)
    (hv : FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
      (g.app (op ⦋0⦌) v)) : preservesFiberInert r q x (sliceRight (fiberDiagram evM g hg) v) := by
  intro e he
  refine (fiberPreservesInert_iff_slice (ev := evM) (b := e₁ r) g hg v).1 hv e ?_ ?_
  · rw [← Category.assoc]
    exact he.1
  · rw [← Category.assoc]
    exact he.2

private theorem isRelativeLimitDiagram_pushforwardNullRestriction [K.Quasicategory]
    [InnerFibration (e₀ r)] [KanComplex (unaryFiber r)]
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA)
    {ρ : MMod ⟶ AAlg} (hρ : ρ ≫ πA = πM)
    (hE : relativePushforwardEval evA ρ hρ =
      pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM)
    (H : ReflectionHomotopy (nullArrows r).ι) (hH : H.homotopy ≫ e₀ r = fst _ _ ≫ e₀ r)
    {x : O _⦋0⦌} (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (Hx : ReflectionHomotopy (nullSourceFiberInclusion r x)) (hHx : IsFiberDeletion Hx)
    (hhx : Hx.homotopy ≫ sourceFiberMap r x = sourceFiberMap r x ▷ Δ[1] ≫ H.homotopy)
    (g : simplicialLeftCone K ⟶ MMod) (hg : g ≫ πM = SSet.const x)
    (hi : ∀ v, preservesFiberInert r q x (sliceRight (fiberDiagram evM g hg) v))
    (a₀ : sourceFiber r x _⦋0⦌) (ha₀ : arrowAt x a₀ = SSet.const x)
    (hl : IsRelativeLimitDiagram q (sliceLeft (fiberDiagram evM g hg) a₀)) :
    IsRelativeLimitDiagram ρ g := by
  refine isRelativeLimitDiagram_of_pushforwardReflection hq.2 H hH
    (isRelativePushforward_of_isPushforward hM) (isRelativePushforward_of_isPushforward hA)
    ρ hρ hE x g hg fun y hy ↦ ?_
  let L := simplicialLeftCone K
  let d : Δ[0] ⟶ sourceFiber r x := pullback.lift (SSet.const y) (𝟙 Δ[0])
    (by rw [SSet.const_comp, hy, Category.id_comp])
  let a := SSet.yonedaEquiv d
  have ha : (sourceFiberMap r x).app (op ⦋0⦌) a = y := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (d ≫ sourceFiberMap r x) = _
    rw [show d ≫ sourceFiberMap r x = SSet.const y from pullback.lift_fst _ _ _,
      SSet.yonedaEquiv_const]
  have hu : Hx.unit a ≫ sourceFiberMap r x = H.unit y := by
    rw [ReflectionHomotopy.unit, Category.assoc, hhx, lift_whiskerRight_assoc, SSet.const_comp, ha]
    rfl
  have eq :
      L ◁ Hx.unit a ≫ (constantPullbackIso L (e₀ r) x).hom =
        pullback.lift (fst L Δ[1]) (snd L Δ[1] ≫ H.unit y) (by
          rw [Category.assoc, ReflectionHomotopy.unit, Category.assoc, hH, lift_fst_assoc,
            SSet.const_comp, hy, SSet.comp_const, SSet.comp_const]) := by
    apply pullback.hom_ext
    · simp [constantPullbackIso]
    · rw [Category.assoc, pullback.lift_snd]
      change L ◁ Hx.unit a ≫ (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
      rw [pullback.lift_snd, whiskerLeft_snd_assoc, hu]
  have h := isArrowLimitDiagram_unit_sourceFiber hx hHx hr hc hq (fiberDiagram evM g hg)
    (fiberDiagram_over hevM g hg) hi a₀ ha₀ hl a
  rw [fiberDiagram_eq_eval, ← Category.assoc, eq] at h
  exact h

omit [O.Quasicategory] [C.Quasicategory] in
private theorem range_modTilde_iff {T : SSet.{u}} (g : T ⟶ MMod) :
    Subcomplex.range g ≤ ModTilde r q πM evM ↔
      ∀ v : T _⦋0⦌, FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
        (g.app (op ⦋0⦌) v) := by
  constructor
  · intro h v
    exact (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨v, rfl⟩)
  · intro h
    exact range_le_fullSubcategory_of_vertices (fun v ↦
      FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
        (HomotopyCategory.objEquiv v)) g h

/-- Over a fixed unary object, the restriction from semi-inert families to null-arrow families
has relative limits detected by diagonal evaluation, whenever the latter limit exists. -/
private theorem operadicModuleLimits_nullRestriction [K.Quasicategory]
    [InnerFibration (e₀ r)] [KanComplex (unaryFiber r)]
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA)
    [((nullAlgebras r q πA evA : SSet.{u})).Quasicategory]
    (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (nullAlgebras r q πA evA : SSet.{u}))
    (hθcat : IsCategoricalFibration θ)
    (hθ : θ ≫ (nullAlgebras r q πA evA).ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πA
        ((nullArrows r).ι ≫ e₀ r) (θ ≫ (nullAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
        (by simp [hθ]) (by simp) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM)
    (d : O ⟶ (KO r : SSet.{u})) (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (p : K ⟶ (ModTilde r q πM evM : SSet.{u}))
    (b : simplicialLeftCone K ⟶ (nullAlgebras r q πA evA : SSet.{u}))
    (hp : simplicialLeftConeDiagram.app K ≫ b = p ≫ θ)
    (x : O _⦋0⦌) (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hb : b ≫ (nullAlgebras r q πA evA).ι ≫ πA = SSet.const x)
    (c : simplicialLeftCone K ⟶ C)
    (hci : simplicialLeftConeDiagram.app K ≫ c =
      p ≫ (ModTilde r q πM evM).ι ≫ moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1)
    (hcq : c ≫ q = SSet.const x) (hcl : IsRelativeLimitDiagram q c) :
    (∃ g : simplicialLeftCone K ⟶ (ModTilde r q πM evM : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ g = p ∧ g ≫ θ = b ∧
      IsRelativeLimitDiagram q
        (g ≫ (ModTilde r q πM evM).ι ≫ moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1)) ∧
    ∀ g : simplicialLeftCone K ⟶ (ModTilde r q πM evM : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ g = p → g ≫ θ = b →
      (IsRelativeLimitDiagram θ g ↔ IsRelativeLimitDiagram q
        (g ≫ (ModTilde r q πM evM).ι ≫ moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1)) := by
  let M := ModTilde r q πM evM
  let Q := nullAlgebras r q πA evA
  let ℓ := simplicialLeftConeDiagram.app K
  let L := simplicialLeftCone K
  let N := nullSourceFiber r x
  let D := sourceFiber r x
  let i := nullSourceFiberInclusion r x
  let a₀ := identityInSourceFiber d (diagonalEndpoint d hd).1 x
  let δ := moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1
  have ha₀ : arrowAt x a₀ = SSet.const x := arrowAt_identityInSourceFiber d hd x
  obtain ⟨ρ, hρ, hE, hfac⟩ := exists_pushforwardNullRestriction hevM hA Q θ hθ hθev
  obtain ⟨H, Hx, hH, hxH, hHx⟩ := exists_deletion_sourceFiber hr x
  have over {T : SSet.{u}} (w : T ⟶ (M : SSet.{u})) (h : (w ≫ θ) ≫ Q.ι ≫ πA = SSet.const x) :
      (w ≫ M.ι) ≫ πM = SSet.const x := by
    rw [Category.assoc, ← hθ, ← Category.assoc w]
    exact h
  have hBp : (b ≫ Q.ι) ≫ πA = SSet.const x := (Category.assoc _ _ _).trans hb
  have hp' : (p ≫ M.ι) ≫ πM = SSet.const x := over p (by
    rw [← hp, Category.assoc, hb, SSet.comp_const])
  let f := fiberDiagram evM (p ≫ M.ι) hp'
  let B := fiberDiagram evA (b ≫ Q.ι) hBp
  have restriction : K ◁ i ≫ f = ℓ ▷ N ≫ B := by
    rw [← fiberDiagram_nullRestriction hρ hE, fiberDiagram_comp]
    apply fiberDiagram_congr
    rw [Category.assoc p, ← hfac, ← Category.assoc p, ← hp, Category.assoc]
  have slices {T : SSet.{u}} (w : T ⟶ (M : SSet.{u}))
      (hw : (w ≫ M.ι) ≫ πM = SSet.const x) (v : T _⦋0⦌) :
      preservesFiberInert r q x (sliceRight (fiberDiagram evM (w ≫ M.ι) hw) v) := by
    apply slicePreservesInert
    exact (mem_fullSubcategory_obj_zero _ _).1 (w.app (op ⦋0⦌) v).2
  have hB (v : L _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ N)
      (he : IsInertEdgeKO r (e ≫ i ≫ sourceFiberMap r x)) :
      IsInertEdge (q ≫ r) (e ≫ sliceRight B v) := by
    apply (fiberPreservesInert_iff_slice (b ≫ Q.ι) hBp v).1
      ((mem_fullSubcategory_obj_zero _ _).1 (b.app (op ⦋0⦌) v).2) e
    · simpa only [i, nullSourceFiberInclusion_fst x, Category.assoc] using he.1
    · simpa only [i, nullSourceFiberInclusion_fst x, Category.assoc] using he.2
  have fid : sliceLeft f a₀ = p ≫ M.ι ≫ δ :=
    (sliceLeft_fiberDiagram_identity d _ _ _).trans (Category.assoc _ _ _)
  have bOver : B ≫ q = snd L N ≫ i ≫ fiberTarget r x := by
    change fiberDiagram evA (b ≫ Q.ι) hBp ≫ q =
      snd L N ≫ nullSourceFiberInclusion r x ≫ sourceFiberMap r x ≫ e₁ r
    rw [reassoc_of% (nullSourceFiberInclusion_fst x)]
    exact fiberDiagram_over hevA (b ≫ Q.ι) hBp
  obtain ⟨F, hFK, hFN, hFo, hFi, hFl⟩ := exists_inertCone_sourceFiber hx hHx hr hc hq f B
    (fiberDiagram_over hevM _ _) bOver restriction (slices p hp') hB a₀ ha₀ c
    (hci.trans fid.symm) hcq hcl
  obtain ⟨g, hg, hG⟩ := exists_fiberDiagram hM F hFo
  have gK : ℓ ≫ g = p ≫ M.ι := eq_of_fiberDiagram_eq hM
    (by rw [Category.assoc, hg, SSet.comp_const]) hp' (by
      rw [← fiberDiagram_comp evM g hg ℓ, hG]
      exact hFK)
  have gN : g ≫ ρ = b ≫ Q.ι := eq_of_fiberDiagram_eq hA (by rw [Category.assoc, hρ, hg])
    hBp (by rw [fiberDiagram_nullRestriction hρ hE g hg, hG]; exact hFN)
  have hGrange : Subcomplex.range g ≤ M := (range_modTilde_iff g).2 (fun v ↦ by
    apply (fiberPreservesInert_iff_slice g hg v).2
    intro e h₀ h₁
    rw [hG]
    refine hFi v e ⟨?_, ?_⟩ <;> rwa [Category.assoc])
  let g' := Subcomplex.lift g hGrange
  have g'I : g' ≫ M.ι = g := Subcomplex.lift_ι _ _
  have g'K : ℓ ≫ g' = p := by
    rw [← cancel_mono M.ι, Category.assoc, g'I]
    exact gK
  have g'N : g' ≫ θ = b := by
    rw [← cancel_mono Q.ι, Category.assoc, hfac, ← Category.assoc, g'I]
    exact gN
  have g'lim : IsRelativeLimitDiagram q (g' ≫ M.ι ≫ δ) := by
    rw [← Category.assoc, g'I, ← sliceLeft_fiberDiagram_identity d _ g hg, hG]
    exact hFl
  have forward (w : L ⟶ (M : SSet.{u})) (hw : w ≫ θ = b)
      (hl : IsRelativeLimitDiagram q (w ≫ M.ι ≫ δ)) : IsRelativeLimitDiagram θ w := by
    have hw' : (w ≫ M.ι) ≫ πM = SSet.const x := over w (by rw [hw]; exact hb)
    refine isRelativeLimitDiagram_of_fullSubcategory hfac
      (isRelativeLimitDiagram_pushforwardNullRestriction hr hc hq hM hA hρ hE H hH hx Hx hHx hxH
        (w ≫ M.ι) hw' (slices w hw') a₀ ha₀ ?_)
    rwa [sliceLeft_fiberDiagram_identity d _ _ _, Category.assoc]
  refine ⟨⟨g', g'K, g'N, g'lim⟩, fun w hwK hwN ↦ ⟨fun hwL ↦ ?_, forward w hwN⟩⟩
  have : InnerFibration θ := hθcat.innerFibration
  have : (M : SSet.{u}).Quasicategory := quasicategory_of_innerFibration θ
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  exact isRelativeLimitDiagram_of_areHomotopic q g'lim
    ((areHomotopic_of_isRelativeLimitDiagram θ (forward g' g'N g'lim) hwL
      (g'K.trans hwK.symm) (g'N.trans hwN.symm)).comp_right (M.ι ≫ δ))

/-- For operadic modules over a constant unary object, a relative limit at diagonal evaluation
extends to a module cone over the prescribed cone of algebras. Relative limits of such module
cones are detected by diagonal evaluation. The algebra cone may vary and the diagram shape
is an arbitrary simplicial set. -/
public theorem operadicModuleRelativeLimits
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    (hUnary : KanComplex (pullback r (SSet.const (nerveVertex (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)))
    (hSource : IsCategoricalFibration (e₀ r)) (hFlat : IsFlat (e₀ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA) :
    let Q := fullSubcategory AAlg (fun v ↦
      FiberPreservesInert r q (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
        ((nullArrows r).ι ≫ e₁ r) AAlg πA evA (HomotopyCategory.objEquiv v))
    let M := ModTilde r q πM evM
    ∀ (θ : (M : SSet.{u}) ⟶ (Q : SSet.{u}))
      (hθ : θ ≫ Q.ι ≫ πA = M.ι ≫ πM)
      (_ : pullback.map (M.ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πA
          ((nullArrows r).ι ≫ e₀ r) (θ ≫ Q.ι) (𝟙 _) (𝟙 O) (by simp [hθ]) (by simp) ≫ evA =
        pullback.map (M.ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
          M.ι (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM)
      (B : SSet.{u}) [B.Quasicategory] (φ : B ⟶ (Q : SSet.{u})) (β : B ⟶ O),
      φ ≫ Q.ι ≫ πA = β →
      ∀ (d : O ⟶ (KO r : SSet.{u})) (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O)),
      let hd₀ : d ≫ e₀ r = 𝟙 O := by
        change d ≫ (KO r).ι ≫ evalAtVertex v0 O = 𝟙 O
        rw [← Category.assoc, hd, comp_evalAtVertex, uncurry_curry]
        simp
      let δM := pullback.lift (𝟙 MMod) (πM ≫ d) (by simp [Category.assoc, hd₀]) ≫ evM
      let ψ := pullback.snd θ φ
      let δ := pullback.fst θ φ ≫ M.ι ≫ δM
      ∀ (p : K ⟶ pullback θ φ) (p₀ : simplicialLeftCone K ⟶ B),
        simplicialLeftConeDiagram.app K ≫ p₀ = p ≫ ψ →
        ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        p₀ ≫ β = SSet.const x →
        (∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = p ≫ δ ∧
          c ≫ q = p₀ ≫ β ∧ IsRelativeLimitDiagram q c) →
        (∃ g : simplicialLeftCone K ⟶ pullback θ φ, simplicialLeftConeDiagram.app K ≫ g = p ∧
          g ≫ ψ = p₀ ∧ IsRelativeLimitDiagram q (g ≫ δ)) ∧
        ∀ g : simplicialLeftCone K ⟶ pullback θ φ, simplicialLeftConeDiagram.app K ≫ g = p →
          g ≫ ψ = p₀ → (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ)) := by
  intro Q M θ hθ hθev B _ φ β hφ d hd hd₀ δM ψ δ p p₀ hp x hx hp₀ hExists
  let : KanComplex (unaryFiber r) := hUnary
  let : InnerFibration (e₀ r) := hSource.innerFibration
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hSource' := (isCategoricalFibration_iff_categoricalFibrations _).1 hSource
  have hq' := (isCategoricalFibration_iff_categoricalFibrations _).1 hq.2
  have hN := isCartesianFibration_nullArrows_source hr
  have hAcat := categoricalFibrations_of_isPushforward hN.categoricalFibrations
    (isFlat_of_isCartesianFibration hN) hq' hA
  have : InnerFibration πA := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hAcat)
  have : AAlg.Quasicategory := quasicategory_of_innerFibration πA
  have : ObjectProperty.IsClosedUnderIsomorphisms (nullAlgebraProperty r q πA evA) :=
    isClosedUnderIsomorphisms_fiberPreservesInert hN.categoricalFibrations
  have hQcat : categoricalFibrations (Q.ι ≫ πA) :=
    categoricalFibrations.comp_mem _ _ (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _) hAcat
  have : InnerFibration (Q.ι ≫ πA) := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hQcat)
  have : (Q : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (Q.ι ≫ πA)
  have hθcat : IsCategoricalFibration θ := (isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations_nullArrowRestriction hr hSource' hFlat hq' hM hA Q θ hθ hθev)
  have : InnerFibration θ := hθcat.innerFibration
  let ν := Q.ι ≫ πA
  let δ' := M.ι ≫ δM
  let ℓ := simplicialLeftConeDiagram.app K
  let t := pullback.fst θ φ
  have sq : IsPullback t ψ θ φ := IsPullback.of_hasPullback θ φ
  have hδ : δ' ≫ q = θ ≫ ν := by
    change (M.ι ≫ moduleDiagonalEvaluation evM d (diagonalEndpoint d hd).1) ≫ q = _
    rw [Category.assoc, moduleDiagonalEvaluation_over hevM d hd, ← hθ]
  have hpc : ℓ ≫ (p₀ ≫ φ) = (p ≫ t) ≫ θ := by
    rw [← Category.assoc, hp, Category.assoc, Category.assoc, pullback.condition]
  have hpbc : (p₀ ≫ φ) ≫ ν = SSet.const x := by rw [Category.assoc, hφ, hp₀]
  obtain ⟨c, hci, hcq, hcl⟩ := hExists
  have result := relativeLimits_of_quasicategoryShapes hδ (x := x)
    (fun J _ p' b hp' hb c' hc' hq' hl ↦
      operadicModuleLimits_nullRestriction hr hc hq hM hA θ hθcat hθ hθev d hd p' b hp' x hx hb c' hc' hq' hl)
    (p ≫ t) (p₀ ≫ φ) hpc hpbc c (by simpa only [δ, δ', Category.assoc] using hci)
    (hcq.trans hp₀) hcl
  obtain ⟨⟨g, hgK, hgB, hgδ⟩, test⟩ := result
  let G : simplicialLeftCone K ⟶ pullback θ φ := pullback.lift g p₀ hgB
  have hGt : G ≫ t = g := pullback.lift_fst _ _ _
  have hGψ : G ≫ ψ = p₀ := pullback.lift_snd _ _ _
  have hGK : ℓ ≫ G = p := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) hGt).trans hgK)
    · exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) hGψ).trans hp)
  have hGδ : IsRelativeLimitDiagram q (G ≫ δ) := by
    change IsRelativeLimitDiagram q (G ≫ t ≫ δ')
    rwa [← Category.assoc, hGt]
  have hGlim : IsRelativeLimitDiagram ψ G :=
    isRelativeLimitDiagram_of_isPullback sq ((test g hgK hgB).2 hgδ |> (hGt.symm ▸ ·))
  refine ⟨⟨G, hGK, hGψ, hGδ⟩, fun w hwK hwψ ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · have : InnerFibration ψ := (innerFibration_iff _).2
      (innerFibrations.of_isPullback sq (mem_innerFibrations θ))
    have : (pullback θ φ).Quasicategory := quasicategory_of_innerFibration ψ
    exact isRelativeLimitDiagram_of_areHomotopic q hGδ
      ((areHomotopic_of_isRelativeLimitDiagram ψ hGlim hw (hGK.trans hwK.symm)
        (hGψ.trans hwψ.symm)).comp_right δ)
  · apply isRelativeLimitDiagram_of_isPullback sq
    refine (test (w ≫ t) (by rw [← Category.assoc, hwK])
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hwψ])).2 ?_
    simpa only [δ, δ', Category.assoc] using hw

end ModulePushforward

end
end HigherAlgebra.Module
