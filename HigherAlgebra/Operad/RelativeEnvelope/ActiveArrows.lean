module

public import HigherAlgebra.Operad.RelativeEnvelope.Basic
public import HigherAlgebra.Operad.InertLimit
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveInnerFibrations
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Relative limits of active arrows

For HA 2.2.4.4, first take the projection to active arrows in finite
pointed sets, then evaluate at the target. Restricting the first
projection is a base change, so the pointwise criterion still applies.
For the second map the active restriction is essential in HA 2.2.4.16.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ comp_ρ_toFun_eq_some_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope

private theorem exists_baseChange {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) :
    ∃ a : (activeArrows r : SSet.{u}) ⟶ (activeArrowsSubcomplex.{u} : SSet.{u}),
      IsPullback (activeArrows r).ι a ((ihom (Δ[1] : SSet.{u})).map r) activeArrowsSubcomplex.ι := by
  let k := (ihom (Δ[1] : SSet.{u})).map r
  have eq : activeArrows r = activeArrowsSubcomplex.preimage k := by
    ext d x
    change _ ↔ k.app d x ∈ activeArrowsSubcomplex.obj d
    rw [activeArrows, activeArrowsSubcomplex, mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    apply forall_congr'
    intro v
    rw [← k.naturality_apply v.op x]
    generalize ((ihom (Δ[1] : SSet.{u})).obj O).map v.op x = y
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective y
    have vert {X : SSet.{u}} (y : X _⦋0⦌) :
        HomotopyCategory.objEquiv (HomotopyCategory.mk y) = y := rfl
    simp only [vert, k]
    rw [functionSpaceVertexEquiv_post]
    simp only [Equiv.symm_apply_apply, Category.comp_id]
  rw [eq]
  exact ⟨_, (activeArrowsSubcomplex.isPullback_fromPreimage k).flip⟩


-- The active-arrow category of finite pointed sets has the relative
-- limit of HA 2.2.4.16 for legs with inert source projections.
open HigherAlgebra.Operad.MonoidalEnvelope in
private theorem activeBaseLimit
    {N : FinitePointed.{u}} {x : (activeArrowsSubcomplex.{u} : SSet.{u}) _⦋0⦌}
    {c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      (activeArrowsSubcomplex.{u} : SSet.{u})}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hN : (activeArrowsSubcomplex.ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    (legs : ∀ i, let e := discreteConeLeg i ≫ c ≫ activeArrowsSubcomplex.ι
      (∃ (M K : FinitePointed.{u}) (f : M ⟶ K), e ≫ evalAtVertex
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) FinitePointed.nerve = nerveEdge f ∧ IsInert f) ∧
      e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) FinitePointed.nerve =
        nerveEdge (ρ N i)) :
    IsRelativeLimitDiagram (activeArrowsSubcomplex.ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) FinitePointed.nerve) c := by
  obtain ⟨e, es, et⟩ := exists_iso_activeArrowsSubcomplex.{u}
  let s := activeArrowsSubcomplex.ι ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) FinitePointed.nerve.{u}
  let t := activeArrowsSubcomplex.ι ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) FinitePointed.nerve.{u}
  let q := nerveMap.{u, u} activeTarget.{u}
  have hs : e.inv ≫ nerveMap activeSource = s := (Iso.inv_comp_eq e).2 es.symm
  have ht : e.inv ≫ q = t := (Iso.inv_comp_eq e).2 et.symm
  have sq : IsPullback e.inv t q (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨ht.trans (Category.comp_id _).symm⟩
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 inferInstance
  apply isRelativeLimitDiagram_of_isPullback sq
  let a := e.inv.app (op ⦋0⦌) x
  have ha : q.app (op ⦋0⦌) a = ComposableArrows.mk₀ N :=
    (ConcreteCategory.congr_hom (congr_app ht _) x).trans hN
  -- Transport the legs into the nerve, retaining the source and target evaluations.
  let d (i) := discreteConeLeg i ≫ c ≫ e.inv
  have hd (i) : stdSimplex.δ 1 ≫ d i = SSet.const a := by
    unfold d
    rw [← Category.assoc, δ_one_discreteConeLeg, ← Category.assoc, hc, SSet.const_comp]
  let v (i) := (nerve ActiveArrow).δ 0 (SSet.yonedaEquiv (d i))
  let l (i) : Edge a (v i) := Edge.mk (SSet.yonedaEquiv (d i))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd, SSet.yonedaEquiv_const]) rfl
  have hl (i) : d i = SSet.yonedaEquiv.symm (l i).edge := (Equiv.symm_apply_apply _ _).symm
  have lift (i) : IsCocartesianLift q (l i) (ρ N i) := by
    constructor
    · apply (symm_edge_comp_eq_nerveEdge_iff _ _).mp
      rw [← hl]
      unfold d
      rw [Category.assoc, Category.assoc, ht]
      simpa only [t, Category.assoc] using (legs i).2
    · rw [← hl]
      obtain ⟨M, K, f, hf, hi⟩ := (legs i).1
      have w : d i ≫ nerveMap activeSource = nerveEdge f := by
        unfold d
        rw [Category.assoc, Category.assoc, hs]
        simpa only [s, Category.assoc] using hf
      -- The ordinary square is coCartesian since its left edge is inert.
      obtain ⟨U, V, g, hg⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (d i))
      have dg : d i = nerveEdge g :=
        (Equiv.symm_apply_apply SSet.yonedaEquiv (d i)).symm.trans (congrArg SSet.yonedaEquiv.symm hg)
      rw [dg, nerveEdge_comp_nerveMap] at w
      have he : Arrow.mk (activeSource.map g) = Arrow.mk f :=
        ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective w)
      have hh : ∀ m : Arrow FinitePointed.{u}, m = Arrow.mk f → IsInert m.hom := by
        rintro _ rfl
        exact hi
      have hg' : IsInert g.hom.left := hh _ he
      have : activeTarget.IsStronglyCocartesian (activeTarget.map g) g :=
        isStronglyCocartesian_activeTarget g hg'
      rw [dg]
      exact (isCocartesianLift_nerveMap (F := activeTarget) g (activeTarget.map g)).2
  exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct
    (by rw [← Category.assoc, hc, SSet.const_comp]) hl (fun i ↦ (lift i).1) ha).2
      fun z M f hz ↦ hasSegalMappingSpaces_activeTarget M N f z a hz ha v l lift

/-- A cone of active arrows is a limit relative to the target arity map
when the sources give an inert partition and the targets are coCartesian
lifts of the elementary inert projections. -/
public theorem isRelativeLimitDiagram_activeArrows
    {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r) {M N : FinitePointed.{u}}
    {K : ULift.{u} (Fin N.arity) → FinitePointed.{u}} {γ : ∀ i, M ⟶ K i}
    (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin M.arity))
    (hα : ∀ t, (γ t.1).toFun (some (α t)) = some t.2)
    {x : (activeArrows r : SSet.{u}) _⦋0⦌}
    {c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      (activeArrows r : SSet.{u})}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hM : ((activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O ≫ r).app
      (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hN : ((activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O ≫ r).app
      (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    (legs : ∀ i, let e := discreteConeLeg i ≫ c ≫ (activeArrows r).ι
      let a := e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O
      let b := e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O
      IsInertEdge r a ∧ a ≫ r = nerveEdge (γ i) ∧
      IsCocartesianEdge r b ∧ b ≫ r = nerveEdge (ρ N i)) :
    IsRelativeLimitDiagram ((activeArrows r).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O ≫ r) c := by
  let v (i : Fin 2) := stdSimplex.obj₀Equiv.symm i
  let B := FinitePointed.nerve.{u}
  let ev (i : Fin 2) := evalAtVertex (v i) O
  let d := (activeArrows r).ι
  let z (i : Fin 2) := (d ≫ ev i).app (op ⦋0⦌) x
  have hpoint (i : Fin 2) :
      simplicialLeftConePoint.app _ ≫ (c ≫ d) ≫ ev i = SSet.const (z i) := by
    rw [Category.assoc c, ← Category.assoc, hc, SSet.const_comp]
  have left : IsRelativeLimitDiagram r ((c ≫ d) ≫ ev 0) := by
    refine isRelativeLimitDiagram_of_isInertEdge hr.1 hr.2.1 α hα
      (x := z 0) hM (hpoint 0) ?_ ?_
    · intro i
      rw [Category.assoc c, ← Category.assoc, ← Category.assoc]
      exact (legs i).1
    · intro i
      rw [Category.assoc c, ← Category.assoc, ← Category.assoc]
      exact (legs i).2.1
  have right : IsRelativeLimitDiagram r ((c ≫ d) ≫ ev 1) := by
    refine isRelativeLimitDiagram_of_isInertEdge (g := ρ N) hr.1 hr.2.1
      (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1))) ?_
      (x := z 1) hN (hpoint 1) ?_ ?_
    · exact fun s ↦ (comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl
    · intro i
      rw [Category.assoc c, ← Category.assoc, ← Category.assoc]
      exact ⟨⟨_, _, _, (legs i).2.2.2, isInert_ρ N i⟩, (legs i).2.2.1⟩
    · intro i
      rw [Category.assoc c, ← Category.assoc, ← Category.assoc]
      exact (legs i).2.2.2
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  let k := (ihom (Δ[1] : SSet.{u})).map r
  have lim : IsRelativeLimitDiagram k (c ≫ d) := by
    apply isRelativeLimitDiagram_ihom_of_pointwise
    intro t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact left
    · exact right
  obtain ⟨a, sq⟩ := exists_baseChange r
  let t := activeArrowsSubcomplex.{u}.ι ≫ evalAtVertex (v 1) B
  have w (i : Fin 2) :
      a ≫ activeArrowsSubcomplex.ι ≫ evalAtVertex (v i) B = d ≫ ev i ≫ r := by
    rw [← Category.assoc, ← sq.w, Category.assoc, ihom_map_comp_evalAtVertex]
  have base : IsRelativeLimitDiagram t (c ≫ a) := by
    refine activeBaseLimit (x := a.app _ x) (N := N) ?_ ?_ ?_
    · rw [← Category.assoc, hc, SSet.const_comp]
    · exact (ConcreteCategory.congr_hom (congr_app (w 1) _) x).trans hN
    intro i
    dsimp only
    simp only [Category.assoc]
    erw [w 0, w 1]
    constructor
    · obtain ⟨M', K', f, hf, hi⟩ := (legs i).1.1
      exact ⟨M', K', f, by simpa only [Category.assoc] using hf, hi⟩
    · simpa only [Category.assoc] using (legs i).2.2.2
  have : InnerFibration a := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations k))
  have : (activeArrowsSubcomplex.{u} : SSet.{u}).Quasicategory := by
    unfold activeArrowsSubcomplex
    exact fullSubcategory_quasicategory _
  have : InnerFibration t := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  rw [← show a ≫ t = _ from w 1]
  exact (isRelativeLimitDiagram_iff_comp a t base).mp (isRelativeLimitDiagram_of_isPullback sq lim)

end HigherAlgebra.Operad.RelativeEnvelope
