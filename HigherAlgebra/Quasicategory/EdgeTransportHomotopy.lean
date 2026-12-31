module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# Uniqueness and composition of transports

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory. Two transports along the same edge
of `S` are homotopic (`IsEdgeTransport.areHomotopic`). If the edges `g : s ⟶ t`, `h : t ⟶ u` and
`k : s ⟶ u` form a triangle, then the composite of transports along `g` and `h` is a transport
along `k` (`IsEdgeTransport.exists_comp`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} [S.Quasicategory] {s t : S _⦋0⦌}

/-- Transports along the edges of a triangle compose. -/
theorem IsEdgeTransport.exists_comp [InnerFibration p] {u : S _⦋0⦌} {g : Edge s t} {h : Edge t u}
    {k : Edge s u} (τ : Edge.CompStruct g h k) {F : strictFiber p s ⟶ strictFiber p t}
    {G : strictFiber p t ⟶ strictFiber p u} {H : strictFiber p s ⊗ Δ[1] ⟶ X}
    {K : strictFiber p t ⊗ Δ[1] ⟶ X} (hF : IsEdgeTransport p g F H) (hG : IsEdgeTransport p h G K) :
    ∃ L, IsEdgeTransport p k (F ≫ G) L := by
  obtain ⟨L, h, h₀, h₁, hc⟩ :=
    HigherToposTheory.IntervalCorrespondence.exists_cocartesianCylinder_of_composable p
      (SSet.yonedaEquiv.symm τ.simplex) _ _ _ F G H K
      (by rw [hF.comp_eq, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂])
      (by rw [hG.comp_eq, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀])
      hF.ι₀_comp hF.ι₁_comp hG.ι₀_comp hG.ι₁_comp hF.isCocartesianEdge hG.isCocartesianEdge
  exact ⟨L, h₀, h₁, by rw [h, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁], hc⟩

/-- The object of the function space given by a map. -/
private noncomputable def vertex {A Y : SSet.{u}} (f : A ⟶ Y) : ((ihom A).obj Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f))

private theorem vertex_comp {A Y Z : SSet.{u}} (f : A ⟶ Y) (g : Y ⟶ Z) :
    ((ihom A).map g).app (op ⦋0⦌) (vertex f) = vertex (f ≫ g) := by
  rw [vertex, vertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

private theorem vertex_eq {A Y : SSet.{u}} (f : A ⟶ Y) :
    vertex f = functionSpaceVertexEquiv A Y f := by
  apply SSet.yonedaEquiv.symm.injective
  rw [vertex, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry]
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]).symm

/-- A homotopy is an edge of the function space. -/
private theorem exists_edge_vertex {A Y : SSet.{u}} (H : A ⊗ Δ[1] ⟶ Y) {f g : A ⟶ Y}
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) :
    ∃ e : Edge (vertex f) (vertex g), e.edge = SSet.yonedaEquiv (curry H) := by
  have key (i : Fin 2) : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ curry H =
      curry (fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        H) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine ⟨Edge.mk (SSet.yonedaEquiv (curry H)) ?_ ?_, rfl⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, key, ← h₀]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, key, ← h₁]
    rfl

/-- Two transports along the same edge are homotopic. -/
theorem IsEdgeTransport.areHomotopic (hp : IsCocartesianFibration p) {g : Edge s t}
    {F F' : strictFiber p s ⟶ strictFiber p t} {H H' : strictFiber p s ⊗ Δ[1] ⟶ X}
    (h : IsEdgeTransport p g F H) (h' : IsEdgeTransport p g F' H') : AreHomotopic F F' := by
  let A := strictFiber p s
  let q : (ihom A).obj X ⟶ (ihom A).obj S := (ihom A).map p
  have ip : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : ((ihom A).obj S).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A S
  have : ((ihom A).obj X).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A X
  have hc {K : A ⊗ Δ[1] ⟶ X} (hK : ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ K)) :
      IsCocartesianEdge q (curry K) :=
    HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hp _ fun x ↦ by
      rw [HigherToposTheory.comp_evalAtVertex, uncurry_curry]
      exact hK x
  -- the comparison of the two transports in the function space of `X`
  obtain ⟨e, he⟩ := exists_edge_vertex H h.ι₀_comp h.ι₁_comp
  obtain ⟨e', he'⟩ := exists_edge_vertex H' h'.ι₀_comp h'.ι₁_comp
  have hec : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
    rw [he, Equiv.symm_apply_apply]
    exact hc h.isCocartesianEdge
  have hec' : IsCocartesianEdge q (SSet.yonedaEquiv.symm e'.edge) := by
    rw [he', Equiv.symm_apply_apply]
    exact hc h'.isCocartesianEdge
  obtain ⟨k, -, ⟨τ⟩, hk⟩ := exists_invStruct_of_isCocartesianEdge (p := q) e e' hec hec' (by
    rw [he, he', ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
      ← curry_natural_right, h.comp_eq, h'.comp_eq])
  -- the comparison lies in the fiber
  have sq := (IsPullback.of_hasPullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)).map (ihom A)
  have T₀ : IsTerminal ((ihom A).obj (Δ[0] : SSet.{u})) :=
    IsTerminal.isTerminalObj (ihom A) _ stdSimplex.isTerminalObj₀
  let c : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj S := T₀.from _ ≫ (ihom A).map (SSet.const t)
  have hF (G : A ⟶ strictFiber p t) :
      q.app (op ⦋0⦌) (vertex (G ≫ pullback.fst _ _)) = SSet.yonedaEquiv c := by
    rw [vertex_comp, Category.assoc, pullback.condition, ← Category.assoc, ← vertex_comp]
    rw [SSet.yonedaEquiv_comp]
    refine congrArg _ (SSet.yonedaEquiv.symm.injective (T₀.hom_ext _ _))
  let m : strictFiber q (SSet.yonedaEquiv c) ⟶ (ihom A).obj (strictFiber p t) :=
    sq.lift (pullback.fst _ _) (T₀.from _) (by
      have hs : SSet.const (SSet.yonedaEquiv c) = c :=
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
      refine pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) hs).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T₀.hom_ext _ _)))
  have hm (G : A ⟶ strictFiber p t) : ∃ a : (strictFiber q (SSet.yonedaEquiv c)) _⦋0⦌,
      (pullback.fst q _).app (op ⦋0⦌) a = vertex (G ≫ pullback.fst _ _) ∧
        m.app (op ⦋0⦌) a = vertex G := by
    obtain ⟨a, ha⟩ : ∃ a, (pullback.fst q (SSet.const (SSet.yonedaEquiv c))).app (op ⦋0⦌) a =
      vertex (G ≫ pullback.fst _ _) := ⟨_, HigherToposTheory.strictFiberVertex_fst q _ (hF G)⟩
    refine ⟨a, ha, SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ (T₀.hom_ext _ _))⟩
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, vertex_comp, ← ha,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.lift_fst]
  obtain ⟨a, ha, ham⟩ := hm F
  obtain ⟨b, hb, hbm⟩ := hm F'
  have hkc := (isCocartesianEdge_iff_of_compStruct τ hec).2 hec'
  obtain ⟨l, hl⟩ : ∃ l : Edge a b, Nonempty l.InvStruct := by
    clear τ
    revert k
    rw [← ha, ← hb]
    exact fun k hk hkc ↦ exists_strictFiber_edge k (hk.trans (congrArg _ (strictFiber_over a))) hkc
  rw [HigherToposTheory.areHomotopic_iff_nonempty_iso, ← vertex_eq, ← vertex_eq, ← ham, ← hbm]
  have : (strictFiber q (SSet.yonedaEquiv c)).Quasicategory := quasicategory_strictFiber _
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact ⟨(mapHomotopyCategory m).mapIso (asIso (HomotopyCategory.homMk l))⟩

end HigherAlgebra.Quasicategory
