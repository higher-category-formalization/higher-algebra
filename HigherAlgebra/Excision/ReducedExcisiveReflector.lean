module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Excision.Differentiable
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.FinalEvaluation
import HigherAlgebra.Excision.FiniteLimitPreservation
import HigherAlgebra.Excision.NExcisive.Approximation
import all HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The excisive approximation of a reduced functor

The one-variable approximation in [Higher Algebra, Proposition 6.2.1.9 and
Corollary 6.2.1.12](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1074)
uses the left adjoint of the inclusion of reduced excisive functors into reduced
functors. Theorem 6.1.1.10 gives the excisive reflector on all functors.
Each component of its unit becomes an equivalence when evaluated at a final
object, so the reflector carries reduced functors to reduced functors.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

/-- The inclusion of reduced excisive functors into reduced functors. -/
@[expose] public noncomputable def reducedExcisiveToReduced (C D : SSet.{u}) :
    (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedFunctors C D : SSet.{u}) :=
  Subcomplex.homOfLE inf_le_right

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private theorem isReduced_excisiveReflection
    {L : (ihom C).obj D ⟶ (excisiveFunctors C D : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (excisiveFunctors C D).ι)
    (x : ((ihom C).obj D) _⦋0⦌) (hx : IsReduced ((functionSpaceVertexEquiv C D).symm x)) :
    IsReduced ((functionSpaceVertexEquiv C D).symm
      ((L ≫ (excisiveFunctors C D).ι).app (op ⦋0⦌) x)) := by
  have := functorSimplicialSet_quasicategory C D
  obtain ⟨H, h₀, h₁, h⟩ := hL.exists_unitCylinder
  let η : AdjunctionUnitTransformation L (excisiveFunctors C D).ι :=
    simplicialHomotopyOfCylinder H h₀ h₁
  intro t ht
  have he : IsEquivalenceEdge (SSet.yonedaEquiv.symm (η.component x).edge ≫ evalAtVertex t D) := by
    rw [η.component_yoneda]
    exact isEquivalenceEdge_eval_of_excisiveEquivalence hL ht (h x).2
  have := (Localization.isEquivalenceEdge_yonedaEquiv_symm_comp_iff _ _).1 he
  have hxt := hx t ht
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at hxt ⊢
  exact isFinal_of_nonempty_iso hxt ⟨asIso (HomotopyCategory.homMk
    ((η.component x).map (evalAtVertex t D)))⟩

/-- For a source with finite colimits and a final object and a differentiable target,
the inclusion of reduced excisive functors into reduced functors admits a left adjoint. -/
public theorem exists_leftAdjoint_reducedExcisiveToReduced (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteColimits C)
    (ht : ∃ t, IsFinal C t) (hD : IsDifferentiable D) :
    ∃ P : (reducedFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u}),
      IsQuasicategoryLeftAdjoint P (reducedExcisiveToReduced C D) := by
  have := functorSimplicialSet_quasicategory C D
  have : (reducedFunctors C D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (excisiveFunctors C D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have := quasicategory_reducedExcisiveFunctors C D
  have h := (exists_leftAdjoint_nExcisiveFunctors_ι C D hC ht hD 1).1
  rw [nExcisiveFunctors_one] at h
  obtain ⟨L, hL⟩ := h
  let i := (reducedFunctors C D).ι
  let j : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (excisiveFunctors C D : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  have hj : SimplicialMap.IsFullyFaithful j :=
    .of_comp (g := (excisiveFunctors C D).ι) (isFullyFaithful_reducedExcisiveFunctors_ι C D)
      (isFullyFaithful_fullSubcategory_ι _)
  have hr : Subcomplex.range (i ≫ L ≫ (excisiveFunctors C D).ι) ≤ reducedExcisiveFunctors C D := by
    refine (range_le_reducedExcisiveFunctors_iff _).2 fun x ↦ ⟨?_, ?_⟩
    · exact isReduced_excisiveReflection hL x.val ((mem_fullSubcategory_obj_zero _ _).1 x.property)
    · exact (mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) x.val).property
  exact ⟨Subcomplex.lift _ hr, isQuasicategoryLeftAdjoint_of_fullyFaithful
    (i := i) (isFullyFaithful_fullSubcategory_ι _) hj hL (.refl _) (.refl _)⟩

end HigherAlgebra.Excision
