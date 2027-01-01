module

public import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Relative coCartesian edges of fibrations of ∞-operads

Let `F : X ⟶ Y` be a fibration of ∞-operads and `e : x ⟶ y` an edge of `X`, where `y` lies over
`N`. Suppose that the image of `e` in `Y` has some `F`-coCartesian lift with source `x`. Then `e`
is `F`-coCartesian if and only if its composites with coCartesian lifts of the morphisms `ρ N i`
are `F`-coCartesian (`IsOperadFibration.isCocartesianEdge_iff_forall_ρ`). Such a lift exists if the
image of `e` is inert (`IsOperadFibration.exists_isCocartesianEdge_of_isInertEdge`).

The edge `e` may lie over any morphism of finite pointed sets. For the proof we factor `e` through
the given `F`-coCartesian lift. The second factor lies over an identity, and the criterion for
inert edges shows that it is an equivalence.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ isInert_ρ)

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
  {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- Let `F` be a fibration of ∞-operads and `e : x ⟶ y` an edge whose image has an `F`-coCartesian
lift with source `x`. Then `e` is `F`-coCartesian if and only if its composites with coCartesian
lifts of the morphisms `ρ N i` are `F`-coCartesian. -/
theorem IsOperadFibration.isCocartesianEdge_iff_forall_ρ (hF : IsOperadFibration p q F)
    (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p) {x y y' : X _⦋0⦌} {e : Edge x y}
    {a : Edge x y'} (ha : IsCocartesianEdge F (SSet.yonedaEquiv.symm a.edge))
    (hae : F.app (op ⦋1⦌) a.edge = F.app (op ⦋1⦌) e.edge) {N : FinitePointed.{u}}
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) {z : ULift.{u} (Fin N.arity) → X _⦋0⦌}
    {c : ∀ i, Edge y (z i)} (hc : ∀ i, IsCocartesianLift p (c i) (ρ N i))
    {d : ∀ i, Edge x (z i)} (τ : ∀ i, Edge.CompStruct e (c i) (d i)) :
    IsCocartesianEdge F (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ i, IsCocartesianEdge F (SSet.yonedaEquiv.symm (d i).edge) := by
  have : InnerFibration F :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hF.2
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hc' (i) : IsInertEdge p (SSet.yonedaEquiv.symm (c i).edge) :=
    Operad.isInertEdge_iff.2 ⟨_, _, _, isInert_ρ N i, hc i⟩
  refine ⟨fun h i ↦ (isCocartesianEdge_iff_of_compStruct (τ i) h).1
    ((hF.isInertEdge_iff _).1 (hc' i)).1, fun h ↦ ?_⟩
  -- Factor `e` through `a`. The second factor `g` lies over a degenerate edge.
  obtain ⟨g, hg, ⟨σ⟩⟩ := exists_edge_of_compStruct ha e (.compId (e.map F)) hae rfl
  have hpF {n : SimplexCategoryᵒᵖ} (t : X.obj n) : q.app n (F.app n t) = p.app n t :=
    ConcreteCategory.congr_hom (congr_app hF.1.1 n) t
  have hgi : Nonempty (g.map F).InvStruct :=
    ⟨(Edge.InvStruct.invStructId (F.app (op ⦋0⦌) y)).ofEq hg.symm⟩
  have hgp' : p.app (op ⦋1⦌) g.edge = p.app (op ⦋1⦌) (Edge.id y).edge := by
    rw [← hpF, ← hpF]
    exact congrArg _ (hg.trans (congrArg Edge.edge (Edge.map_id y F)).symm)
  have hgp : EdgeOver p g (𝟙 N) := hgp'.trans (EdgeOver.id hy)
  -- The composites of `g` with the edges `c i` are inert.
  choose k κ using fun i ↦ exists_compStruct g (c i)
  have hk (i) : IsCocartesianLift p (k i) (ρ N i) := by
    have hki : EdgeOver p (k i) (ρ N i) := by simpa using hgp.comp (κ i).some (hc i).1
    refine ⟨hki, ((hF.isInertEdge_iff _).2 ⟨?_, ⟨_, _, ρ N i, ?_, isInert_ρ N i⟩, ?_⟩).2⟩
    · obtain ⟨τ'⟩ : Nonempty (Edge.CompStruct a (k i) (d i)) := nonempty_compStruct_iff.2 (by
        rw [← homMk_comp_homMk (κ i).some, ← Category.assoc, homMk_comp_homMk σ,
          homMk_comp_homMk (τ i)])
      exact (isCocartesianEdge_iff_of_compStruct τ' ha).2 (h i)
    · rw [Category.assoc, hF.1.1]
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 hki
    · have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (g.map F)).2 hgi
      have hci := (hF.1.2 _ (hc' i)).2
      rw [SSet.yonedaEquiv_symm_comp] at hci ⊢
      exact (isCocartesianEdge_iff_of_compStruct ((κ i).some.map F)
        (isCocartesianEdge_of_isIso_homMk q (g.map F))).1 hci
  -- Hence `g` is an equivalence.
  have hgc := (Operad.isCocartesianEdge_iff_forall_ρ h₁ h₂
    (fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩) hgp hc fun i ↦ (κ i).some).2 fun i ↦ (hk i).2
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2
    (nonempty_invStruct_of_isCocartesianEdge g hgc
      ⟨((Edge.InvStruct.invStructId y).map p).ofEq hgp'.symm⟩)
  exact (isCocartesianEdge_iff_of_compStruct σ ha).1 (isCocartesianEdge_of_isIso_homMk F g)

/-- Let `F` be a fibration of ∞-operads and `d` an edge whose image under `F` is inert. Then the
image of `d` has an `F`-coCartesian lift with the same source. -/
theorem IsOperadFibration.exists_isCocartesianEdge_of_isInertEdge (hF : IsOperadFibration p q F)
    (h₁ : HasInertLifts p) (d : (Δ[1] : SSet.{u}) ⟶ X) (hd : IsInertEdge q (d ≫ F)) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d ∧ a ≫ F = d ≫ F ∧
      IsCocartesianEdge F a := by
  obtain ⟨v, w, d, rfl⟩ : ∃ (v w : X _⦋0⦌) (e : Edge v w), SSet.yonedaEquiv.symm e.edge = d :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv d), SSet.yonedaEquiv.symm_apply_apply d⟩
  rw [SSet.yonedaEquiv_symm_comp] at hd ⊢
  obtain ⟨w', a, ha, had⟩ := hF.exists_inertLift h₁ v (d.map F) hd
  refine ⟨SSet.yonedaEquiv.symm a.edge, ?_, ?_, ((hF.isInertEdge_iff _).1 ha).1⟩
  · rw [a.δ_one_yonedaEquiv_symm, d.δ_one_yonedaEquiv_symm]
  · rw [SSet.yonedaEquiv_symm_comp, had, Edge.map_edge]

end HigherAlgebra.Operad
