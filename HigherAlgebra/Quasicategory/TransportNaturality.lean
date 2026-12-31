module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherAlgebra.Quasicategory.CocartesianLifts
-- Reuse the private lemmas that describe a homotopy as an edge of the function space.
import all HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# Transports are natural

Let `q : Y ⟶ S` be a coCartesian fibration over a quasicategory. Consider two homotopies from the
same map `A ⟶ Y` over the same edge `s ⟶ t` of `S` that are coCartesian edges at each object of `A`.
We show that their ends are homotopic as maps from `A` to the fiber over `t`
(`areHomotopic_of_isCocartesianEdge`). Indeed, both homotopies are coCartesian edges of the function
space `Fun(A, Y)` over `Fun(A, S)`, and coCartesian lifts of an edge with a given source are unique.

Now let `φ : X ⟶ Y` be a map of coCartesian fibrations over `S` that preserves coCartesian edges.
Then transport along an edge commutes up to homotopy with the maps of fibers given by `φ`
(`IsEdgeTransport.areHomotopic_comp_baseChangeMap`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration baseChangeMap
  baseChangeMap_fst)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {s t : S _⦋0⦌}

/-! ### Uniqueness -/

/-- Homotopic maps to a fiber: let `k` be an edge of the function space `Fun(A, Y)` between maps to
the fiber over `t`. If `k` is coCartesian over `Fun(A, S)` and lies over a degenerate edge, then the
two maps to the fiber are homotopic. -/
private theorem areHomotopic_of_edge [S.Quasicategory] (hq : IsCocartesianFibration q)
    {A : SSet.{u}} {F F' : A ⟶ strictFiber q t}
    (k : Edge (vertex (F ≫ pullback.fst _ _)) (vertex (F' ≫ pullback.fst _ _)))
    (hkc : IsCocartesianEdge ((ihom A).map q) (SSet.yonedaEquiv.symm k.edge))
    (hk : ((ihom A).map q).app (op ⦋1⦌) k.edge = ((ihom A).obj S).σ 0
      (((ihom A).map q).app (op ⦋0⦌) (vertex (F ≫ pullback.fst _ _)))) : AreHomotopic F F' := by
  have iq : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  have : ((ihom A).obj S).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A S
  have : ((ihom A).obj Y).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A Y
  let r : (ihom A).obj Y ⟶ (ihom A).obj S := (ihom A).map q
  have sq := (IsPullback.of_hasPullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)).map (ihom A)
  have T₀ : IsTerminal ((ihom A).obj (Δ[0] : SSet.{u})) :=
    IsTerminal.isTerminalObj (ihom A) _ stdSimplex.isTerminalObj₀
  let c : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj S := T₀.from _ ≫ (ihom A).map (SSet.const t)
  have hF (G : A ⟶ strictFiber q t) :
      r.app (op ⦋0⦌) (vertex (G ≫ pullback.fst _ _)) = SSet.yonedaEquiv c := by
    rw [vertex_comp, Category.assoc, pullback.condition, ← Category.assoc, ← vertex_comp]
    rw [SSet.yonedaEquiv_comp]
    refine congrArg _ (SSet.yonedaEquiv.symm.injective (T₀.hom_ext _ _))
  let m : strictFiber r (SSet.yonedaEquiv c) ⟶ (ihom A).obj (strictFiber q t) :=
    sq.lift (pullback.fst _ _) (T₀.from _) (by
      have hs : SSet.const (SSet.yonedaEquiv c) = c :=
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
      refine pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) hs).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T₀.hom_ext _ _)))
  have hm (G : A ⟶ strictFiber q t) : ∃ a : (strictFiber r (SSet.yonedaEquiv c)) _⦋0⦌,
      (pullback.fst r _).app (op ⦋0⦌) a = vertex (G ≫ pullback.fst _ _) ∧
        m.app (op ⦋0⦌) a = vertex G := by
    obtain ⟨a, ha⟩ : ∃ a, (pullback.fst r (SSet.const (SSet.yonedaEquiv c))).app (op ⦋0⦌) a =
      vertex (G ≫ pullback.fst _ _) := ⟨_, HigherToposTheory.strictFiberVertex_fst r _ (hF G)⟩
    refine ⟨a, ha, SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ (T₀.hom_ext _ _))⟩
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, vertex_comp, ← ha,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.lift_fst]
  obtain ⟨a, ha, ham⟩ := hm F
  obtain ⟨b, hb, hbm⟩ := hm F'
  obtain ⟨l, hl⟩ : ∃ l : Edge a b, Nonempty l.InvStruct := by
    revert k
    rw [← ha, ← hb]
    exact fun k hkc hk ↦ exists_strictFiber_edge k (hk.trans (congrArg _ (strictFiber_over a))) hkc
  rw [HigherToposTheory.areHomotopic_iff_nonempty_iso, ← vertex_eq, ← vertex_eq, ← ham, ← hbm]
  have : (strictFiber r (SSet.yonedaEquiv c)).Quasicategory := quasicategory_strictFiber _
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact ⟨(mapHomotopyCategory m).mapIso (asIso (HomotopyCategory.homMk l))⟩

/-- Let `H` and `H'` be homotopies with the same start and with the same image in the base of the
coCartesian fibration `q`. Suppose that they are coCartesian edges at each object of `A` and that
they end at maps `F` and `F'` to the fiber over `t`. Then `F` and `F'` are homotopic. -/
theorem areHomotopic_of_isCocartesianEdge [S.Quasicategory] (hq : IsCocartesianFibration q)
    {A : SSet.{u}} {F F' : A ⟶ strictFiber q t} {H H' : A ⊗ Δ[1] ⟶ Y} (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (h₁ : ι₁ ≫ H = F ≫ pullback.fst _ _) (h₁' : ι₁ ≫ H' = F' ≫ pullback.fst _ _)
    (h : H ≫ q = H' ≫ q)
    (hH : ∀ c : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H))
    (hH' : ∀ c : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H')) :
    AreHomotopic F F' := by
  let r : (ihom A).obj Y ⟶ (ihom A).obj S := (ihom A).map q
  have iq : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  have : ((ihom A).obj S).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A S
  have : ((ihom A).obj Y).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A Y
  have hc {K : A ⊗ Δ[1] ⟶ Y} (hK : ∀ c, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ K)) :
      IsCocartesianEdge r (curry K) :=
    HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq _ fun x ↦ by
      rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry]
      exact hK x
  obtain ⟨e, he⟩ := exists_edge_vertex H h₀ h₁
  obtain ⟨e', he'⟩ := exists_edge_vertex H' rfl h₁'
  have hec : IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) := by
    rw [he, Equiv.symm_apply_apply]
    exact hc hH
  have hec' : IsCocartesianEdge r (SSet.yonedaEquiv.symm e'.edge) := by
    rw [he', Equiv.symm_apply_apply]
    exact hc hH'
  obtain ⟨k, -, ⟨τ⟩, hk⟩ := exists_invStruct_of_isCocartesianEdge (p := r) e e' hec hec' (by
    rw [he, he', ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
      ← curry_natural_right, h])
  exact areHomotopic_of_edge hq k ((isCocartesianEdge_iff_of_compStruct τ hec).2 hec') hk

/-! ### Naturality -/

/-- Let `φ` be a map over `S` to a coCartesian fibration `q` that preserves coCartesian edges. If
`F` and `G` are transports along the edge `g` for `p` and for `q`, then `F` and `G` commute up to
homotopy with the maps of fibers induced by `φ`. -/
theorem IsEdgeTransport.areHomotopic_comp_baseChangeMap [S.Quasicategory]
    (hq : IsCocartesianFibration q) {φ : X ⟶ Y} (w : φ ≫ q = p)
    (hφ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ))
    {g : Edge s t} {F : strictFiber p s ⟶ strictFiber p t} {H : strictFiber p s ⊗ Δ[1] ⟶ X}
    (hF : IsEdgeTransport p g F H) {G : strictFiber q s ⟶ strictFiber q t}
    {K : strictFiber q s ⊗ Δ[1] ⟶ Y} (hG : IsEdgeTransport q g G K) :
    AreHomotopic (F ≫ baseChangeMap w (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S))
      (baseChangeMap w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ G) := by
  let φs : strictFiber p s ⟶ strictFiber q s := baseChangeMap w (SSet.const s)
  refine areHomotopic_of_isCocartesianEdge hq (H := H ≫ φ) (H' := φs ▷ Δ[1] ≫ K) ?_ ?_ ?_ ?_
    (fun c ↦ ?_) fun c ↦ ?_
  · rw [← Category.assoc, hF.ι₀_comp, ι₀_comp_assoc, hG.ι₀_comp, baseChangeMap_fst]
  · rw [← Category.assoc, hF.ι₁_comp, Category.assoc, Category.assoc, baseChangeMap_fst]
  · rw [ι₁_comp_assoc, hG.ι₁_comp, Category.assoc]
  · rw [Category.assoc, w, hF.comp_eq, Category.assoc, hG.comp_eq,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · rw [← Category.assoc]
    exact hφ _ (hF.isCocartesianEdge c)
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hG.isCocartesianEdge _

end HigherAlgebra.Quasicategory
