module

public import HASpec.Ch02.S02.S01.I009
import HigherAlgebra.Operad.MonoidalLocalization
import HigherAlgebra.Operad.TensorFunctorStability

public section

open CategoryTheory HigherAlgebra.Operad HigherToposTheory Limits SSet

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.2.1.9. -/
theorem monoidalLocalization : HASpec.monoidalLocalization.{u} := by
  intro O X _ _ r p hr ⟨hp, hq⟩ L hL h D
  have hD : D = fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L)) :=
    congrArg (fullSubcategory X) (directSums_values hp)
  clear_value D
  subst hD
  have h : IsCompatibleFamily r p L := fun N T' T U g f hT hf ↦
    (h N T' T U g f hT hf).imp fun _ ↦ And.imp_left isTensorFunctor_iff.2
  refine ⟨h.exists_reflection hr hp hq hL,
    ⟨fullSubcategory_quasicategory _, h.isCocartesianFibration hr hp hq hL,
      h.isInfinityOperad hr hp hq hL⟩, h.isOperadMap_ι hr hp hq hL, ?_, fun T hT c ↦
    (mem_fullSubcategory_obj_zero _ _).trans (h.directSums_iff hr hp hq hL hT c)⟩
  rintro F α ⟨hF, hαp, hα⟩
  have := fullSubcategory_quasicategory (directSums (p ≫ r) (IsLocalObject r L))
  have hF' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F _).2 ⟨α, hα⟩
  exact ⟨⟨hF, h.isOperadMap_reflector hr hp hq hL hF' hF,
    fun _ ↦ h.isCocartesianEdge_comp hr hp hq hL hF' hF⟩,
    fun T _ hT ↦ h.areHomotopic_restriction hr hp hq hL α hαp hα hT (pullback.lift_fst _ _ _)⟩

end HABook
