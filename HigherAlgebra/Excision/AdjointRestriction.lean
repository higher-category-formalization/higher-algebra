module

public import HigherAlgebra.Excision.Exactness
public import HigherAlgebra.Quasicategories.AdjointComposition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter7.EilenbergMacLaneDelooping

/-!
# Restricting excision equivalences to adjoints

[HA 1.4.4.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=157) applies the excision
equivalence of 1.4.2.22 together with the right adjoint criterion of 1.4.4.4. This file
isolates the argument for any adjunction with these properties. For stable D, right
adjoints out of D are reduced and excisive. The criterion ensures that the equivalence
on reduced excisive functors restricts to the right adjoints. Duality then identifies
the required functor on left adjoints.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Stable HigherAlgebra.Quasicategories
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

private noncomputable abbrev exc (D C : SSet.{u}) :
    ObjectProperty ((ihom D).obj C).HomotopyCategory := fun X =>
  let F := (functionSpaceVertexEquiv D C).symm (HomotopyCategory.objEquiv X)
  IsExcisive F ∧ IsReduced F

private theorem excEq (D C : SSet.{u}) :
    reducedExcisiveFunctors D C = fullSubcategory _ (exc D C) := by
  ext n x
  exact forall_and.symm

private theorem rightExc {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory] (hd : IsStable D) :
    FunRight D C ≤ fullSubcategory ((ihom D).obj C) (exc D C) := by
  intro n x hx v
  obtain ⟨L, hL⟩ := hx v
  rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm] at hL
  apply And.symm
  apply (reduced_excisive_iff_preservesFiniteLimits hd).2
  intro K _ q hq
  exact hL.isLimitDiagram_comp q hq

/-- Suppose postcomposition by `g` induces an equivalence on reduced excisive functors
out of a stable `D` and reflects right adjoints there. Then precomposition by its left
adjoint induces an equivalence on categories of left adjoints into `D`. -/
public theorem categoricalEquivalences_composeLeftAdjoint {D B C : SSet.{u}}
    [D.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (hd : IsStable D) {f : C ⟶ B} {g : B ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g)
    (eqv : ∃ θ : (reducedExcisiveFunctors D B : SSet.{u}) ⟶
        (reducedExcisiveFunctors D C : SSet.{u}),
      θ ≫ (reducedExcisiveFunctors D C).ι = (reducedExcisiveFunctors D B).ι ≫ (ihom D).map g ∧
        SimplicialMap.IsCategoricalEquivalence θ)
    (reflect : ∀ G : D ⟶ B, IsExcisive G → IsReduced G →
      (∃ M, IsQuasicategoryLeftAdjoint M (G ≫ g)) → ∃ L, IsQuasicategoryLeftAdjoint L G) :
    categoricalEquivalences (composeLeftAdjoint adj D) := by
  apply (categoricalEquivalences_composeLeftAdjoint_iff D adj).2
  have : ((ihom D).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom D).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [excEq, excEq] at eqv
  obtain ⟨θ, he, hv⟩ := eqv
  have hB := rightExc (C := B) hd
  have hC := rightExc (C := C) hd
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  refine isCategoricalEquivalence_of_restrict_fullSubcategory (A := (ihom D).obj B)
    (B := (ihom D).obj C) hB hC hv ?_ ?_ ?_
  · apply (cancel_mono (fullSubcategory _ (exc D C)).ι).1
    erw [Category.assoc, Subcomplex.homOfLE_ι, composeRightAdjoint_ι, Category.assoc, he,
      ← Category.assoc, Subcomplex.homOfLE_ι]
    rfl
  · -- Admitting a left adjoint is invariant under equivalence of functors.
    intro x y _ hy e
    obtain ⟨L, hL⟩ := hy
    obtain ⟨i⟩ := e
    refine ⟨L, hL.of_areHomotopic_right ?_⟩
    unfold AreHomotopic
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨i.symm⟩
  · -- Read back the functor at a vertex of the given equivalence.
    intro a h
    have hp := (mem_fullSubcategory_obj_zero (exc D B) _).1 a.2
    have ha : (θ.app (op ⦋0⦌) a).1 = ((ihom D).map g).app (op ⦋0⦌) a.1 :=
      congrArg (fun k => k.app (op ⦋0⦌) a) he
    change ∃ L, IsQuasicategoryLeftAdjoint L (functorSimplicialSetVertexEquiv D B a.val)
    erw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]
    apply reflect _ hp.1 hp.2
    change ∃ M, IsQuasicategoryLeftAdjoint M
      (functorSimplicialSetVertexEquiv D C (θ.app (op ⦋0⦌) a).val) at h
    erw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm, ha] at h
    have hmap : (functionSpaceVertexEquiv D C).symm (((ihom D).map g).app _ a.val) =
        (functionSpaceVertexEquiv D B).symm a.val ≫ g := by
      apply (functionSpaceVertexEquiv D C).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rwa [hmap] at h

end HigherAlgebra.Excision
