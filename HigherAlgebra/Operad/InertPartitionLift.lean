module

public import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Lifting partitions into inert edges along a fibration of ∞-operads

Let `q : Z ⟶ Q` be a fibration of ∞-operads. We consider inert edges in `Q` with a common source
whose images in the category of finite pointed sets identify the ordinary elements of the source
with the disjoint union of those of the targets. Such a family lifts to inert edges in `Z` with a
common source and with prescribed targets (`IsOperadFibration.exists_edges_of_isInert`).

Each target is a direct sum of objects over `⟨1⟩`. The direct sum of all these objects lies over the
given source, up to an equivalence that lifts to `Z`. A map to a target is determined by its
composites with the edges of the direct sum.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge isIso_homMk_iff_nonempty_invStruct)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {Q Z : SSet.{u}} [Q.Quasicategory] [Z.Quasicategory] {r : Q ⟶ FinitePointed.nerve.{u}}
  {q : Z ⟶ Q}

/-- Let `z` be a direct sum of objects `y j`, and let `e` be an inert edge from the image of `w` to
the image of `z`. If the composites of `e` with the edges to the `y j` lift to inert edges from `w`,
then `e` lifts to an inert edge from `w` to `z`. -/
private theorem exists_edge_of_isDirectSum (hQ : IsInfinityOperad r)
    (hq : IsOperadFibration (q ≫ r) r q) (hZ : IsInfinityOperad (q ≫ r)) {M K : FinitePointed.{u}}
    {g : M ⟶ K} (hg : IsInert g) {w z : Z _⦋0⦌} {e : Edge (q.app (op ⦋0⦌) w) (q.app (op ⦋0⦌) z)}
    (he : IsCocartesianLift r e g) {y : ULift.{u} (Fin K.arity) → Z _⦋0⦌} {d : ∀ j, Edge z (y j)}
    (hd : IsDirectSum (q ≫ r) y z d) {b : ∀ j, Edge w (y j)}
    (hb : ∀ j, IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm (b j).edge))
    (τ : ∀ j, Nonempty (Edge.CompStruct e ((d j).map q) ((b j).map q))) :
    ∃ f : Edge w z, q.app (op ⦋1⦌) f.edge = e.edge ∧
      IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm f.edge) := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨z', f', ⟨-, hf'⟩, hfe⟩ := hq.exists_inertLift hZ.1 w e
    (isInertEdge_iff.2 ⟨_, _, _, hg, he⟩)
  have hz' : q.app (op ⦋0⦌) z' = q.app (op ⦋0⦌) z :=
    (f'.map q).tgt_eq.symm.trans ((congrArg (Q.δ 0) hfe).trans e.tgt_eq)
  have hf'q : IsCocartesianEdge q (SSet.yonedaEquiv.symm f'.edge) := by
    refine (isCocartesianEdge_comp_iff_of_image q r _ ?_).1 hf'
    rw [SSet.yonedaEquiv_symm_comp, hfe]
    exact he.2
  choose d' hd' σ using fun j ↦ exists_edge_of_compStruct hf'q (b j) (τ j).some hfe rfl
  have hD' : IsDirectSum (q ≫ r) y z' d' :=
    ⟨(congrArg (r.app _) hz').trans hd.1, fun j ↦ ⟨(congrArg (r.app _) (hd' j)).trans (hd.2 j).1,
      (isCocartesianEdge_iff_of_compStruct (σ j).some hf').2 (hb j)⟩⟩
  obtain ⟨t, ht, -, ht', -⟩ := hD'.exists_invStruct hZ.2.1 hd
  -- The image of `t` is homotopic to the identity, because it is compatible with a direct sum.
  let t₁ : Edge (q.app (op ⦋0⦌) z) (q.app (op ⦋0⦌) z) :=
    Edge.mk (t.map q).edge ((t.map q).src_eq.trans hz') (t.map q).tgt_eq
  have hD := hq.1.isDirectSum_map hd
  obtain ⟨k, -, -, -, hk⟩ := hD.exists_invStruct hQ.2.1 hD
  have hk₁ := hk t₁ fun j ↦ ⟨Edge.CompStruct.mk ((ht' j).some.map q).simplex
    ((ht' j).some.map q).d₂ ((ht' j).some.map q).d₀ (((ht' j).some.map q).d₁.trans (hd' j))⟩
  have hk₂ := hk (Edge.id _) fun j ↦ nonempty_compStruct_iff.2 (by rw [homMk_id, Category.id_comp])
  have ht₁ : homMk t₁ = 𝟙 _ := by
    rw [← nonempty_compStruct_iff.1 hk₁, nonempty_compStruct_iff.1 hk₂, homMk_id]
  obtain ⟨ν⟩ : Nonempty (Edge.CompStruct e t₁ e) :=
    nonempty_compStruct_iff.2 (by rw [ht₁, Category.comp_id])
  obtain ⟨f, ⟨κ⟩, hf⟩ := Quasicategory.exists_compStruct_map_eq q f' t (c := e)
    (Edge.CompStruct.mk ν.simplex (ν.d₂.trans hfe.symm) ν.d₀ ν.d₁)
  have : IsIso (homMk t) := (isIso_homMk_iff_nonempty_invStruct t).2 ht
  exact ⟨f, hf, (isCocartesianEdge_iff_of_compStruct κ hf').1
    (isCocartesianEdge_of_isIso_homMk (q ≫ r) t)⟩

/-- Let `q : Z ⟶ Q` be a fibration of ∞-operads. Let `e i : x ⟶ q (z i)` be inert edges over
morphisms `g i : M ⟶ K i` that identify the set of ordinary elements of `M` with the disjoint union
of those of the `K i`. Then the `e i` lift to inert edges `w ⟶ z i` with a common source over
`x`. -/
theorem IsOperadFibration.exists_edges_of_isInert (hq : IsOperadFibration (q ≫ r) r q)
    (hQ : IsInfinityOperad r) (hZ : IsInfinityOperad (q ≫ r)) {I : Type u} {M : FinitePointed.{u}}
    {K : I → FinitePointed.{u}} {g : ∀ i, M ⟶ K i} (hg : ∀ i, IsInert (g i))
    (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin M.arity))
    (hα : ∀ s, (g s.1).toFun (some (α s)) = some s.2) {x : Q _⦋0⦌}
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) (z : I → Z _⦋0⦌)
    (e : ∀ i, Edge x (q.app (op ⦋0⦌) (z i))) (he : ∀ i, IsCocartesianLift r (e i) (g i)) :
    ∃ w : Z _⦋0⦌, q.app (op ⦋0⦌) w = x ∧ ∀ i, ∃ f : Edge w (z i),
      q.app (op ⦋1⦌) f.edge = (e i).edge ∧
        IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm f.edge) := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  choose y d hy hd using fun i ↦ hZ.1.exists_isDirectSum (N := K i) (he i).1.target
  choose t τ using fun s : Σ i, ULift.{u} (Fin (K i).arity) ↦
    exists_compStruct (e s.1) ((d s.1 s.2).map q)
  have ht (s) : IsCocartesianLift r (t s) (ρ M (α s)) := by
    have h := (hq.1.isDirectSum_map (hd s.1)).2 s.2
    exact ⟨comp_ρ_eq (hg s.1) (hα s) ▸ (he s.1).1.comp (τ s).some h.1,
      (isCocartesianEdge_iff_of_compStruct (τ s).some (he s.1).2).1 h.2⟩
  obtain ⟨w₀, a, hw₀⟩ : ∃ w₀ a, IsDirectSum (q ≫ r)
      (fun m ↦ y (α.symm m).1 (α.symm m).2) w₀ a := hZ.2.2 M _ fun m ↦ hy _ _
  have hx' : IsDirectSum r (fun m ↦ q.app (op ⦋0⦌) (y (α.symm m).1 (α.symm m).2)) x
      fun m ↦ t (α.symm m) := ⟨hx, fun m ↦ by simpa using ht (α.symm m)⟩
  obtain ⟨u, hu, -, σ, -⟩ := (hq.1.isDirectSum_map hw₀).exists_invStruct hQ.2.1 hx'
  -- Lift the equivalence of direct sums, so that the direct sum in `Z` lies over `x`.
  obtain ⟨w, v, hv, hvu⟩ := ((isOperadFibration_iff_exists_edge hq.1).1 hq).2 w₀ x u
    ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff u).2
      ((isIso_homMk_iff_nonempty_invStruct u).2 hu))
  have : IsIso (homMk v) := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff v).1 hv
  obtain rfl : q.app (op ⦋0⦌) w = x :=
    (v.map q).tgt_eq.symm.trans ((congrArg (Q.δ 0) hvu).trans u.tgt_eq)
  let P (s : Σ i, ULift.{u} (Fin (K i).arity)) : Prop := ∃ b : Edge w (y s.1 s.2),
    IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm b.edge) ∧
      q.app (op ⦋1⦌) b.edge = (t s).edge
  have hb : ∀ s, P s := α.symm.surjective.forall.2 fun m ↦ by
    obtain ⟨b, hb, ⟨κ⟩⟩ := exists_edge_of_compStruct (isCocartesianEdge_of_isIso_homMk q v) (a m)
      (σ m).some hvu rfl
    exact ⟨b, (isCocartesianEdge_iff_of_compStruct κ
      (isCocartesianEdge_of_isIso_homMk (q ≫ r) v)).2 (hw₀.2 m).2, hb⟩
  choose b hb hbt using hb
  refine ⟨w, rfl, fun i ↦ exists_edge_of_isDirectSum hQ hq hZ (hg i) (he i) (hd i)
    (b := fun j ↦ b ⟨i, j⟩) (fun j ↦ hb _) fun j ↦ ?_⟩
  exact ⟨Edge.CompStruct.mk (τ ⟨i, j⟩).some.simplex (τ ⟨i, j⟩).some.d₂ (τ ⟨i, j⟩).some.d₀
    ((τ ⟨i, j⟩).some.d₁.trans (hbt ⟨i, j⟩).symm)⟩

end HigherAlgebra.Operad
