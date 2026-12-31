module

public import HigherAlgebra.Excision.NExcisive.TransfiniteApproximation
public import HigherAlgebra.Limits.CommutingColimits
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherAlgebra.Excision.NExcisive.ApproximationTower
import HigherAlgebra.Nerve.InterleavedColimits
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits

/-!
# Excision at a limit stage

Interleave the images of a strongly coCartesian cube with Cartesian
factorizations of the successor maps. The two diagrams have the same colimit
apex. Commutation with finite limits makes this apex Cartesian.
-/

universe u

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Excision HigherAlgebra.Quasicategories
open scoped Simplicial

namespace HigherAlgebra.Excision

/-- If colimits of the specified ordinal shape commute with finite limits, then
the last functor in the approximation tower is cube-excisive. -/
public theorem IsTransfiniteApproximationTower.isCubeExcisive {S : Type (u + 1)} [Finite S] {A C : SSet.{u+1}}
    [A.Quasicategory] [C.Quasicategory] {J : nerve (Set S) ⟶ (ihom A).obj A}
    {α : Ordinal.{u}} {X : nerve (Set.Iic α) ⟶ (ihom A).obj C}
    (hJ : IsJoinCube J) (hC : IsPresentableQuasicategory.{u,u+1} C)
    (hl : Order.IsSuccLimit α)
    (hcomm : ColimitsCommuteWithFiniteLimits (nerve (Set.Iio α)) C)
    (h : IsTransfiniteApproximationTower J X) : IsCubeExcisive S ((functionSpaceVertexEquiv A C).symm
      (X.app (op ⦋0⦌) (nerveIicVertex α ⊤))) := by
  intro W hW
  let D := X ≫ (pre W).app C
  have := small_nerve_Iio α
  have : ((ihom (nerve (Set S))).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hc : IsColimitDiagram (K := nerve (Set.Iio α)) ((nerveIicRightConeIso α).hom ≫ D) := by
    refine (isColimitDiagram_functorSimplicialSet_iff _ fun _ ↦ hC.2 _).2 fun w ↦ ?_
    have h' := h.limit α le_rfl hl (W.app _ w)
    rw [nerveIicInclusion_refl, Category.id_comp] at h'
    refine (congrArg (IsColimitDiagram (K := nerve (Set.Iio α))) ?_).mp h'
    unfold D
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((nerveIicRightConeIso α).hom ≫ ·)
      ((congrArg (X ≫ ·) (SliceClassification.pre_evaluation W w).symm).trans
        (Category.assoc X _ _).symm)
  let v (i : Set.Iic α) := X.app (op ⦋0⦌) (nerveIicVertex α i)
  have step (i : Set.Iio α) := (h.step i.val i.property).exists_isTriangle hJ
    hC.admitsFiniteLimits
    (F' := (functionSpaceVertexEquiv A C).symm
      (v ⟨Order.succ i.val, Order.succ_le_of_lt (show i.val < α from i.property)⟩))
    (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨edgeSource_nerveIicEdge_comp _ _, edgeTarget_nerveIicEdge_comp _ _⟩) hW
  choose Y f g hy hf hg ht using step
  obtain ⟨q, hq, hi', he⟩ := HigherAlgebra.Nerve.InterleavedOrder.ordinalInterleavedColimit hl
    (y := fun i ↦ functionSpaceVertexEquiv _ _ (Y i)) (f := f) (g := g) hc
    (fun i ↦ (hf i).2) (fun i ↦ by
      unfold D
      rw [← Category.assoc]
      exact ht i)
  have hpt := (isColimitDiagram_functorSimplicialSet_iff q fun _ ↦ hC.2 _).1 hq
  have hq' : IsCartesianCube ((functionSpaceVertexEquiv _ C).symm (colimitConeApex q)) := by
    refine isCartesianCube_colimitConeApex hcomm (q := q) hpt fun i ↦ ?_
    obtain ⟨j, rfl⟩ := nerveVertex_surjective i
    change IsCartesianCube ((functionSpaceVertexEquiv _ C).symm
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) (nerveIioVertex α j)))
    rw [hi', Equiv.symm_apply_apply]
    exact hy j
  rw [he] at hq'
  unfold D at hq'
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    HigherAlgebra.Quasicategory.functionSpaceVertexEquiv_symm_pre] at hq'
  exact hq'

end HigherAlgebra.Excision
