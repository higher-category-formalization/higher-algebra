module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianTransport
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Fibers over vertices and transport along an edge

Let `p : X ⟶ S` be a map of simplicial sets. The fiber `strictFiber p s` over a vertex `s` is a
strict pullback. An edge `g : s ⟶ t` of `S` can induce a map `F` from the fiber over `s` to the
fiber over `t`. This is expressed by a homotopy over `g` that ends at `F` and is a coCartesian edge
at each object (`IsEdgeTransport`). If `p` is a coCartesian fibration over a quasicategory, then
every edge has a transport (`exists_isEdgeTransport`).

An edge of `X` over a degenerate edge of `S` is an edge of a fiber, and it is invertible there if it
is coCartesian in `X`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S}

/-! ### Fibers -/

/-- The objects of the fiber over `s` lie over `s`. -/
theorem strictFiber_over {s : S _⦋0⦌} (x : (strictFiber p s) _⦋0⦌) :
    p.app (op ⦋0⦌) ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) x) = s :=
  (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
    (g := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) (op ⦋0⦌)) x).trans
      ((congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ S.map f.op s) (Subsingleton.elim _ (𝟙 _))).trans (by simp))

/-- The edges of the fiber over `s` lie over the degenerate edge at `s`. -/
theorem strictFiber_edge_over {s : S _⦋0⦌} {a b : (strictFiber p s) _⦋0⦌} (k : Edge a b) :
    p.app (op ⦋1⦌) (k.map (pullback.fst p (SSet.const s))).edge = S.σ 0 s :=
  (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
    (g := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) (op ⦋1⦌)) k.edge).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ S.map f.op s) (Subsingleton.elim _ (SimplexCategory.σ 0)))

/-- The fibers of an inner fibration are quasicategories. -/
theorem quasicategory_strictFiber [InnerFibration p] (s : S _⦋0⦌) :
    (strictFiber p s).Quasicategory :=
  have : InnerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations p))
  quasicategory_of_innerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))

/-- An edge of `X` over the degenerate edge at `s` between objects of the fiber over `s` is an edge
of the fiber. It is invertible in the fiber if it is coCartesian in `X`. -/
theorem exists_strictFiber_edge [InnerFibration p] {s : S _⦋0⦌} {a b : (strictFiber p s) _⦋0⦌}
    (k : Edge ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) a)
      ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) b)) (hk : p.app (op ⦋1⦌) k.edge = S.σ 0 s)
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm k.edge)) :
    ∃ l : Edge a b, Nonempty l.InvStruct := by
  have ext {n : ℕ} {a b : (strictFiber p s) _⦋n⦌} (h : (pullback.fst p (SSet.const s)).app _ a =
      (pullback.fst p (SSet.const s)).app _ b) : a = b := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have w : SSet.yonedaEquiv.symm k.edge ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const s := by
    rw [SSet.yonedaEquiv_symm_comp, hk, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
  obtain ⟨g, hg⟩ : ∃ g : (Δ[1] : SSet.{u}) ⟶ strictFiber p s,
      g ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm k.edge := ⟨_, pullback.lift_fst _ _ w⟩
  have hg' : (pullback.fst p (SSet.const s)).app (op ⦋1⦌) (SSet.yonedaEquiv g) = k.edge := by
    rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  let l : Edge a b := Edge.mk (SSet.yonedaEquiv g)
    (ext ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hg').trans k.src_eq)))
    (ext ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hg').trans k.tgt_eq)))
  let q := pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have sq := IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  refine ⟨l, nonempty_invStruct_of_isCocartesianEdge (p := q) l ?_ ?_⟩
  · refine (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq _
        ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_))
    rwa [show SSet.yonedaEquiv.symm l.edge = g from Equiv.symm_apply_apply _ _, hg]
  · refine ⟨(Edge.InvStruct.invStructId (q.app (op ⦋0⦌) a)).ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Transports -/

/-- The homotopy `H` exhibits the map `F` of fibers as a transport along the edge `g`: it lies over
`g`, it goes from the inclusion of the first fiber to the composite of `F` with the inclusion of the
second fiber, and it is a coCartesian edge at each object. -/
structure IsEdgeTransport (p : X ⟶ S) {s t : S _⦋0⦌} (g : Edge s t)
    (F : strictFiber p s ⟶ strictFiber p t) (H : strictFiber p s ⊗ Δ[1] ⟶ X) : Prop where
  ι₀_comp : ι₀ ≫ H = pullback.fst _ _
  ι₁_comp : ι₁ ≫ H = F ≫ pullback.fst _ _
  comp_eq : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge
  isCocartesianEdge (c : (strictFiber p s) _⦋0⦌) :
    IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)

/-- A transport along `g` sends an object `y` to the target of a coCartesian lift of `g`. -/
theorem IsEdgeTransport.exists_edge {s t : S _⦋0⦌} {g : Edge s t}
    {F : strictFiber p s ⟶ strictFiber p t} {H : strictFiber p s ⊗ Δ[1] ⟶ X}
    (h : IsEdgeTransport p g F H) (y : (strictFiber p s) _⦋0⦌) :
    ∃ e : Edge ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) y)
        ((pullback.fst p (SSet.const t)).app (op ⦋0⦌) (F.app (op ⦋0⦌) y)),
      SSet.yonedaEquiv.symm e.edge = lift (SSet.const y) (𝟙 _) ≫ H ∧
      p.app (op ⦋1⦌) e.edge = g.edge ∧ IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨e, he⟩ := exists_edge_of_cylinder H h.ι₀_comp h.ι₁_comp y
  refine ⟨e, he, SSet.yonedaEquiv.symm.injective ?_, he ▸ h.isCocartesianEdge y⟩
  rw [← SSet.yonedaEquiv_symm_comp, he, Category.assoc, h.comp_eq, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- In a coCartesian fibration over a quasicategory every edge has a transport. -/
theorem exists_isEdgeTransport [S.Quasicategory] (hp : IsCocartesianFibration p) {s t : S _⦋0⦌}
    (g : Edge s t) : ∃ F H, IsEdgeTransport p g F H := by
  obtain ⟨ip, hp'⟩ :=
    (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp
  obtain ⟨F, H, h₀, h₁, hH, hc⟩ := exists_fiber_transport (p := p) g fun x hx ↦ hp' _ x hx
  exact ⟨F, H, h₀, h₁, hH, hc⟩

end HigherAlgebra.Quasicategory
