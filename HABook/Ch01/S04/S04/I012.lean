module

public import HASpec.Ch01.S04.S04.I012
import HigherAlgebra.Stable.Generation.Presentability
import HigherAlgebra.Stable.Generation.Recognition
import HigherAlgebra.Stable.Generation.ShiftPresentability
import HigherAlgebra.Stable.TruncationExchange
import HigherToposTheory.Chapter6.LiteralAccessibility

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Stable HigherAlgebra.Stable.Generation
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

/-- HA Definition 1.4.4.12 and the following paragraph. Apply the generation
and recognition results of 1.4.4.11. Every competing t-structure has a
nonnegative half closed under extensions and small colimits. -/
public theorem HABook.accessibleTStructure : HASpec.accessibleTStructure.{u} := by
  unfold HASpec.accessibleTStructure
  intro vertex FiberSequence CofiberSequence Stable Suspension shift IsTStructure
    AccessibleTStructure C _ hc (st : IsStable C)
  constructor
  · intro P Q (h : HigherAlgebra.Stable.IsTStructure P Q)
    let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    exact ⟨isPresentableQuasicategory_iff_isIndAccessible,
      fun hp n ↦ (shiftPresentable st h.1 n).mp hp,
      fun hall ↦ (shiftPresentable st h.1 0).mpr (hall 0)⟩
  intro I X
  obtain ⟨P, hP, _⟩ := Generation.least X
  have pres := Generation.presentable hc st X P hP
  obtain ⟨Q, t, uniq⟩ := recognition hc st P pres hP.1.2.2 hP.1.2.1
  have lower (P' Q' : ObjectProperty C.HomotopyCategory)
      (t' : HigherAlgebra.Stable.IsTStructure P' Q') (inc : ∀ i, P' (mk (X i))) : P ≤ P' := by
    refine hP.2 ⟨inc, ?_, isStableUnderSmallColimits_nonnegative st t'⟩
    intro σ hσ ha hb
    obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
    exact (t'.isTruncationPair_left st).left_of_hasFiberSequence st hfg ha hb
  refine ⟨(P, Q), ⟨⟨t, pres⟩, hP.1.1, lower⟩, ?_⟩
  rintro ⟨P', Q'⟩ ⟨⟨t', _⟩, inc, least'⟩
  have eq : P' = P := le_antisymm (least' P Q t hP.1.1) (lower P' Q' t' inc)
  subst P'
  exact Prod.ext rfl (uniq _ t')
