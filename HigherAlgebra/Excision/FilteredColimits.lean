module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.AccessibleReflectivePreimages
import HigherToposTheory.Chapter7.KSheafFilteredColimits
import HigherToposTheory.Chapter7.SmallColimitsLeftExact

/-!
# Filtered colimits of reduced excisive functors

If small filtered colimits in the target are left exact, the pointwise filtered
colimit of reduced excisive functors still sends final objects to final objects
and pushouts to pullbacks. Evaluation therefore preserves these colimits, and
any left adjoint to evaluation carries compact objects to compact objects.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [D.Quasicategory]

omit [D.Quasicategory] in
private theorem leftExactOfSmallFiltered (hD : HasLeftExactFilteredColimits.{u, v} D)
    {I : SSet.{u}} [FunctorToTypes.Small.{v} I] (hI : IsKappaFiltered I Cardinal.aleph0.{0}) :
    Nonempty (LeftExactColimit I D) := by
  apply hD
  have hf := (isKappaFiltered_lift_iff.{u, 0, u} I Cardinal.aleph0).mpr hI
  rwa [Cardinal.lift_aleph0] at hf

private theorem hasFilteredColimits (hD : HasLeftExactFilteredColimits.{u, v} D) :
    HasSmallKappaFilteredColimits.{u, 0, v} D Cardinal.aleph0 := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro I _ hI p
  obtain ⟨L⟩ := leftExactOfSmallFiltered hD hI
  exact L.exists_isColimitDiagram p

/-- When small filtered colimits in `D` are left exact, reduced excisive functors
admit small filtered colimits and the inclusion into the functor category preserves them. -/
theorem isSmallKappaContinuous_reducedExcisiveFunctors_ι (C : SSet.{u})
    (hD : HasLeftExactFilteredColimits.{u, v} D) :
    IsSmallKappaContinuous.{u, 0, v} (reducedExcisiveFunctors C D).ι Cardinal.aleph0 := by
  let P : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun X =>
    let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv X)
    IsExcisive F ∧ IsReduced F
  have e : reducedExcisiveFunctors C D = fullSubcategory _ P := by
    ext n x
    exact forall_and.symm
  rw [e]
  have col := hasFilteredColimits hD
  apply isSmallKappaContinuous_fullSubcategory_ι
    (hasSmallKappaFilteredColimits_functorSimplicialSet C col)
  intro I _ hI q hq h
  obtain ⟨L⟩ := leftExactOfSmallFiltered hD hI
  have pointwise (x : C _⦋0⦌) :=
    (isSmallKappaContinuous_evalAtVertex x col).preserves_colimit hI q hq
  constructor
  · intro σ hσ
    exact L.isPullbackSquare_comp_of_pointwise_colimitDiagram σ q (fun _ => pointwise _)
      fun i => (h i).1 σ hσ
  · intro x hx
    exact L.isFinal_app_of_pointwise_colimitDiagram x q (pointwise x) fun i => (h i).2 x hx

/-- Evaluation on reduced excisive functors preserves small filtered colimits. -/
theorem isSmallKappaContinuous_eval_reducedExcisiveFunctors
    (hD : HasLeftExactFilteredColimits.{u, v} D) (x : C _⦋0⦌) :
    IsSmallKappaContinuous.{u, 0, v} ((reducedExcisiveFunctors C D).ι ≫ evalAtVertex x D)
      Cardinal.aleph0 :=
  AccessibleFunctorsDefinition.isSmallKappaContinuous_comp
    (isSmallKappaContinuous_reducedExcisiveFunctors_ι C hD)
    (isSmallKappaContinuous_evalAtVertex x (hasFilteredColimits hD))

/-- A left adjoint to evaluation on reduced excisive functors preserves compact objects. -/
theorem isCompactObject_leftAdjoint_eval_reducedExcisiveFunctors
    (hD : HasLeftExactFilteredColimits.{u, v} D) {x : C _⦋0⦌}
    {F : D ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hF : IsQuasicategoryLeftAdjoint F ((reducedExcisiveFunctors C D).ι ≫ evalAtVertex x D))
    {d : D _⦋0⦌} (hd : IsCompactObject.{u, v} d) :
    IsCompactObject.{u, v} (F.app (op ⦋0⦌) d) := by
  have h := isSmallKappaContinuous_eval_reducedExcisiveFunctors hD x
  let : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory := h.domain.quasicategory
  exact hF.isKappaCompactObject_image h hd

end HigherAlgebra.Excision
