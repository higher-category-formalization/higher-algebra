module

public import HigherAlgebra.Fibrations.ConstantRelativeLimits
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.NerveFiber
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Relative limits in one fiber of a map to a nerve

A diagram carrying all edges to equivalences and lying over one object
factors through the equivalence core of the strict fiber. Apply the dual
of HTT 4.4.4.10 in that Kan complex. The resulting cone still lies over
the given object and its edges remain equivalences, so it is a relative
limit. This supplies the individual limits in
[HA 2.3.3.23(2), p. 268](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=268).
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K Y : SSet.{u}} {B : Type u} [SmallCategory B] [Y.Quasicategory]

/-- A locally constant diagram over one object of a nerve has a relative
limit over that same object when its shape is weakly contractible. -/
theorem exists_isRelativeLimitDiagram_of_locallyConstant
    (q : Y ⟶ nerve B) (b : B) (hK : IsWeaklyContractible K)
    (F : K ⟶ Y) (hF : F ≫ q = SSet.const (nerveVertex b))
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsEquivalenceEdge (e ≫ F)) :
    ∃ L : simplicialLeftCone K ⟶ Y, simplicialLeftConeDiagram.app K ≫ L = F ∧
      L ≫ q = SSet.const (nerveVertex b) ∧ IsRelativeLimitDiagram q L ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K, IsEquivalenceEdge (e ≫ L) := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).mpr inferInstance
  let D := nerveFiber q b
  let i := nerveFiberι q b
  let G : K ⟶ D := pullback.lift F (stdSimplex.isTerminalObj₀.from _)
    (hF.trans (SSet.comp_const _ _).symm)
  have hG : G ≫ i = F := pullback.lift_fst _ _ _
  have he (a : K _⦋1⦌) :
      IsIso (HomotopyCategory.homMk (Edge.mk' (G.app (op ⦋1⦌) a))) := by
    apply (isIso_homMk_iff_nonempty_invStruct _).mpr
    apply nonempty_invStruct_of_nerveFiber_edge
    have w := h (SSet.yonedaEquiv.symm a)
    rw [← hG, IsEquivalenceEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at w
    exact isCocartesianEdge_of_isIso_homMk q (Edge.mk' ((G ≫ i).app (op ⦋1⦌) a))
  obtain ⟨G', hG'⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge G he
  let Z : SSet.{u} := D.equivalenceCore
  have : Z.KanComplex := LeanFormalizations.Quasicategories.kanComplex_equivalenceCore D
  have := ((LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid Z).mp
    inferInstance).2
  obtain ⟨l, hl, -⟩ :=
    exists_isLimitDiagram_of_isWeaklyContractible hK G' (fun _ ↦ by infer_instance)
  let L : simplicialLeftCone K ⟶ Z := l
  let r : Z ⟶ Y := D.equivalenceCore.ι ≫ i
  have w : (L ≫ r) ≫ q = SSet.const (nerveVertex b) := by
    have wi : i ≫ q = SSet.const (nerveVertex b) :=
      (pullback.condition (f := q) (g := (SSet.const (nerveVertex b) : Δ[0] ⟶ nerve B))).trans
        (SSet.comp_const _ _)
    simp only [r, Category.assoc, wi, SSet.comp_const]
  have inv (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K) : IsEquivalenceEdge (e ≫ L ≫ r) := by
    let a := Edge.mk' (SSet.yonedaEquiv (e ≫ L))
    have h' : IsIso ((mapHomotopyCategory r).map (HomotopyCategory.homMk a)) := by infer_instance
    rw [mapHomotopyCategory_map_homMk] at h'
    rw [← Category.assoc, IsEquivalenceEdge, SSet.yonedaEquiv_comp]
    exact isIso_homMk_of_edge_eq (a.map r) _ rfl h'
  refine ⟨L ≫ r, ?_, w, ?_, inv⟩
  · exact (Category.assoc _ L r).symm.trans ((congrArg (· ≫ r) hl).trans
      ((Category.assoc G' _ i).symm.trans ((congrArg (· ≫ i) hG').trans hG)))
  apply isRelativeLimitDiagram_of_comp_eq_const q hK _ _ w
  intro e
  refine ⟨(Category.assoc _ _ _).trans (congrArg (e ≫ ·) w), ?_⟩
  refine isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  rw [pullback.lift_fst]
  have h' := inv e
  unfold IsEquivalenceEdge at h'
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (e ≫ L ≫ r)]
  exact isCocartesianEdge_of_isIso_homMk q (Edge.mk' _)

end HigherAlgebra.Quasicategory
