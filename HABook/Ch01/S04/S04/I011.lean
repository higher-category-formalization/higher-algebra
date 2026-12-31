module

public import HASpec.Ch01.S04.S04.I011
import HigherAlgebra.Stable.Generation.Presentability
import HigherAlgebra.Stable.Generation.Recognition

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.Stable.Generation
open scoped Simplicial

universe u v

private theorem extClosed_iff {C : SSet.{v}} (P : ObjectProperty C.HomotopyCategory) :
    ExtClosed P ↔
      ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
        σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∈ (fullSubcategory C P).obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) ∈ (fullSubcategory C P).obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ (fullSubcategory C P).obj (op ⦋0⦌) := by
  simp only [ExtClosed, mem_fullSubcategory_obj_zero]

/-- Higher Algebra, Proposition 1.4.4.11. Apply the localization criterion on the opposite
category for recognition. For generation use the compact model of the least closed class. -/
public theorem HABook.generatedTStructure : HASpec.generatedTStructure.{u} := by
  unfold HASpec.generatedTStructure
  intro vertex FiberSequence CofiberSequence Stable Suspension shift IsTStructure
    ClosedUnderExtensions Generated C _ hc (st : IsStable C)
  constructor
  · intro P pres col ext
    exact recognition hc st P pres col ((extClosed_iff P).mpr ext)
  · intro I X
    have he (P : ObjectProperty C.HomotopyCategory) :
        Generated X P ↔ IsLeast {U | Admissible X U} P := by
      simp only [Admissible, extClosed_iff]
      rfl
    exact ⟨(existsUnique_congr he).mpr (Generation.least X),
      fun P hP ↦ Generation.presentable hc st X P ((he P).mp hP)⟩
