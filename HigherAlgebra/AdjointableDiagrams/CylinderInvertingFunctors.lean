module

public import HigherAlgebra.AdjointableDiagrams.CartesianCylinder
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
import HigherAlgebra.Quasicategory.CartesianFiberRestriction
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf
-- Distinguish the three maps from the interval to itself.
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Functors inverting the Cartesian edges of a cylinder

Let `f : E ⟶ O` be a functor of ∞-categories. The fibers over `0` and `1` of its Cartesian cylinder
are `O`, the source, and `E`, the target. We study the functors from the cylinder that send
Cartesian edges to equivalences, as in part (b) of the proof of
[HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295).

* It is enough to invert the chosen Cartesian edge `f(y) ⟶ y` for every object `y` of `E`.
* The projection of the cylinder to `O` inverts the Cartesian edges.
* Restriction to the source is a trivial Kan fibration on these functors. Hence such a functor is
  equivalent to the composite of the projection to `O` with its restriction to `O`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (isLeftCofinal_of_leftAnodyne
  leftAnodyneExtensions_initialEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

variable {E O C : SSet.{u}} [E.Quasicategory] [O.Quasicategory] [C.Quasicategory] {f : E ⟶ O}

private theorem isCartesianEdge_toPoint_iff (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) e ↔ IsEquivalenceEdge e := by
  simpa only [IsEquivalenceEdge, Edge.mk'_edge, Equiv.symm_apply_apply] using
    isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from C)
      stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv e))

/-- A functor on the cylinder that inverts the chosen Cartesian edge `f(y) ⟶ y` for every object
`y` of `E` inverts all Cartesian edges. -/
theorem isEquivalenceEdge_comp_of_isCartesianEdge {F : cylinder f ⟶ C}
    (hF : ∀ y : E _⦋0⦌, IsEquivalenceEdge ((crossEdgeOver f y).left ≫ F))
    {e : (Δ[1] : SSet.{u}) ⟶ cylinder f} (he : IsCartesianEdge (projection f) e) :
    IsEquivalenceEdge (e ≫ F) := by
  have hP : IsCartesianFibration (projection f) := isCartesianFibration_totalOver f
  have hp := MarkedSSet.isCartesianFibration_toPoint C
  have : InnerFibration (projection f) := hP.innerFibration
  have : InnerFibration (stdSimplex.isTerminalObj₀.from C) := hp.innerFibration
  apply (isCartesianEdge_toPoint_iff _).mp
  refine hP.isCartesianEdge_comp_of_forall_exists hp
    (F := F) (G := stdSimplex.isTerminalObj₀.from Δ[1])
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ he
  intro y b hy
  -- over a constant edge of the interval take a constant edge
  have constantLift (i : Fin 2) (hb : b = color Δ[1] i) :
      ∃ a : (Δ[1] : SSet.{u}) ⟶ cylinder f,
        stdSimplex.δ (0 : Fin 2) ≫ a = y ∧ a ≫ projection f = b ∧
        IsCartesianEdge (projection f) a ∧
        IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) (a ≫ F) := by
    refine ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, isPCartesianEdge_const _ _, ?_⟩
    · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy, hb, SSet.comp_const,
        SSet.yonedaEquiv_const]
    · rw [SSet.const_comp]
      exact isPCartesianEdge_const _ _
  rcases intervalEdge_cases b with h0 | h | h1
  · exact constantLift 0 h0
  · subst b
    rw [Category.comp_id, stdSimplex.δ_zero_eq_const] at hy
    let z : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber (projection f) 1 :=
      pullback.lift y (𝟙 _) (hy.trans (Category.id_comp _).symm)
    let w := SSet.yonedaEquiv (z ≫ (targetFiberIso f).inv)
    refine ⟨(crossEdgeOver f w).left, ?_, Over.w _, crossEdgeOver_isCartesian f w,
      (isCartesianEdge_toPoint_iff _).mpr (hF w)⟩
    rw [crossEdgeOver_atTarget, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  · exact constantLift 1 h1

/-- The projection of the cylinder to `O` sends Cartesian edges to equivalences. -/
theorem isEquivalenceEdge_comp_toBase {e : (Δ[1] : SSet.{u}) ⟶ cylinder f}
    (he : IsCartesianEdge (projection f) e) : IsEquivalenceEdge (e ≫ toBase f) := by
  refine isEquivalenceEdge_comp_of_isCartesianEdge (fun y ↦ ?_) he
  apply (isCartesianEdge_toPoint_iff _).mp
  rw [toBase, ← probeEquiv_base_eq_comp_sourceCoordinate, crossEdgeOver_base]
  have : InnerFibration (stdSimplex.isTerminalObj₀.from O) :=
    (MarkedSSet.isCartesianFibration_toPoint O).innerFibration
  exact isPCartesianEdge_const _ _

variable (f) in
/-- Consider the functors on the cylinder that invert the Cartesian edges and whose restriction to
the source has the property `R`. Restriction to the source is a trivial Kan fibration from these
functors to the functors on `O` with the property `R`. -/
theorem trivialKanFibrations_restrictSource (R : (O ⟶ C) → Prop) :
    trivialKanFibrations (restrictFunctors (correspondence f).sourceInclusion
      (P := fun F : cylinder f ⟶ C ↦
        (∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ F)) ∧
          R ((correspondence f).sourceInclusion ≫ F))
      (Q := R) fun _ hF ↦ hF.2) := by
  let M := correspondence f
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hv : LeanFormalizations.Quasicategories.IsLeftCofinal v := by
    unfold v
    rw [← stdSimplex.δ_one_eq_const]
    exact isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint
  have h : IsPullback M.sourceInclusion (M.source ≫ pullback.snd M.projection v) M.projection v :=
    IsPullback.of_iso_pullback ⟨by
      unfold IntervalCorrespondence.sourceInclusion
      rw [Category.assoc, Category.assoc, pullback.condition]⟩ (asIso M.source) rfl rfl
  exact trivialKanFibrations_restrictFunctors_of_cartesianFiber h
    (isCartesianFibration_correspondence f) hv R

/-- A functor on the cylinder that inverts the Cartesian edges is equivalent to the composite of the
projection to `O` with its restriction to `O`. -/
theorem functionSpaceIsoClass_eq_toBase_comp {F : cylinder f ⟶ C}
    (hF : ∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ F)) :
    functionSpaceIsoClass F =
      functionSpaceIsoClass (toBase f ≫ (correspondence f).sourceInclusion ≫ F) := by
  let i : O ⟶ cylinder f := (correspondence f).sourceInclusion
  let G := toBase f ≫ i ≫ F
  have hi : i ≫ G = i ≫ F := by
    unfold G
    rw [← Category.assoc, show i ≫ toBase f = 𝟙 O from sourceInclusion_sourceCoordinate f,
      Category.id_comp]
  have hG (e) (he : IsCartesianEdge (projection f) e) : IsEquivalenceEdge (e ≫ G) := by
    unfold G
    rw [← Category.assoc]
    exact isEquivalenceEdge_comp (isEquivalenceEdge_comp_toBase he) _
  let P : (cylinder f ⟶ C) → Prop := fun H ↦
    (∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ H)) ∧ True
  let X := functorSubcategory (cylinder f) C P
  let Y := functorSubcategory O C fun _ ↦ True
  let r : (X : SSet.{u}) ⟶ (Y : SSet.{u}) := restrictFunctors i fun _ hH ↦ hH.2
  have ht : trivialKanFibrations r := trivialKanFibrations_restrictSource f fun _ ↦ True
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let vertex (H : cylinder f ⟶ C) (hH : P H) : (X : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C H, (mem_fullSubcategory_obj_zero _ _).2 (by
      change P ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C H))
      rwa [Equiv.symm_apply_apply])⟩
  let x := vertex F ⟨hF, trivial⟩
  let y := vertex G ⟨hG, trivial⟩
  have hr : r ≫ Y.ι = X.ι ≫ (pre i).app C := restrictFunctors_ι _ _
  have he : r.app (op ⦋0⦌) x = r.app (op ⦋0⦌) y := by
    apply Subtype.ext
    change (r ≫ Y.ι).app (op ⦋0⦌) x = (r ≫ Y.ι).app (op ⦋0⦌) y
    rw [hr]
    exact (functionSpaceVertexEquiv_pre i F).trans
      ((congrArg (functionSpaceVertexEquiv O C) hi.symm).trans
        (functionSpaceVertexEquiv_pre i G).symm)
  -- the trivial Kan fibration is injective on equivalence classes of objects
  let cls {A : SSet.{u}} (a : A _⦋0⦌) : (hoFunctor ⋙ isomorphismClasses).obj A :=
    Quotient.mk _ (HomotopyCategory.mk a)
  have hc : cls x = cls y := (bijective_hoIsoClasses_of_rlp_monomorphisms ht).1
    (congrArg (cls (A := (Y : SSet.{u}))) he)
  exact congrArg (fun z ↦ (hoFunctor ⋙ isomorphismClasses).map X.ι z) hc

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
