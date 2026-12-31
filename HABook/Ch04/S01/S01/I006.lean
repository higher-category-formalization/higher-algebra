module

public import HASpec.Ch04.S01.S01.I006
import HigherAlgebra.Operad.RelativeAlgebras

public section

open CategoryTheory HigherAlgebra.Operad SSet
open HigherAlgebra.Quasicategory (exists_mapsOverInclusion_app_eq)
open HigherToposTheory (mem_fullSubcategory_obj_zero overMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 4.1.1.6. -/
theorem associativeAlgebras : HASpec.associativeAlgebras.{u} := by
  unfold HASpec.associativeAlgebras
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj
    AssocNerve assocMap inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration
    Fun map Alg AlgOver i iOver C _ q _ hq AlgC
  have hq' : IsOperadFibration (q ≫ assocMap) assocMap q := hq
  refine ⟨IsOperadFibration.quasicategory_relativeAlgebraSubcomplex hq', ?_, ?_⟩
  · intro s
    let e := overMappingSpaceVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk q)
    constructor
    · rintro ⟨A, rfl, _⟩
      refine ⟨Over.w (e A.1), ?_⟩
      have hA : IsOperadMap (𝟙 AssocNerve ≫ assocMap) (q ≫ assocMap) (map A.1) :=
        (mem_fullSubcategory_obj_zero _ A.1).1 A.2
      rw [Category.id_comp] at hA
      exact hA
    · rintro ⟨hs, hOperad⟩
      have hOperad' : IsOperadMap (𝟙 AssocNerve ≫ assocMap) (q ≫ assocMap) s := by
        rw [Category.id_comp]
        exact hOperad
      obtain ⟨A, _, hA⟩ := exists_mapsOverInclusion_app_eq s hs hOperad'
      refine ⟨A, hA, fun B hB ↦ Subtype.ext (e.injective (Over.OverMorphism.ext ?_))⟩
      exact hB.trans hA.symm
  · have hId : IsOperadMap (𝟙 AssocNerve ≫ assocMap) assocMap (𝟙 AssocNerve) := by
      simpa only [Category.id_comp] using IsOperadMap.id assocMap
    have h := IsOperadFibration.exists_isCategoricalFibration_isPullback hq' hId
    simp only [relativeAlgebraSubcomplex] at h
    exact h

end HABook
