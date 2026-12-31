module

public import HASpec.Ch01.S02.S01.I016
import HigherAlgebra.Stable.TStructureLocalization

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Localization HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.2.1.16. The edges that a localization functor inverts are the
edges inverted by the maps to its essential image, and they form a quasisaturated collection. In a
stable quasicategory, all five conditions are equivalent to the closure of the essential image under
extensions. -/
theorem tLocalizations : HASpec.tLocalizations.{u} := by
  unfold HASpec.tLocalizations
  intro vertex FiberSequence CofiberSequence Stable Suspension shift IsTStructure
    ClosedUnderExtensions Quasisaturated Generates source target Inverted LoopSection
  have hQ {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
      Quasisaturated S ↔ IsQuasisaturated S :=
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩
  refine ⟨fun C _ hC L hL ↦ (hQ _).2 (isQuasisaturated_invertedEdges hC hL), ?_⟩
  intro C _ (hC : IsStable C) L hL S Local above below
  have hη : ∃ η : LocalizationUnit L, η.HasInvertibleWhiskerings :=
    ((localizationUnitCriterion L).out 1 3).1 hL
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  refine ⟨hη, ⟨τ, isLoopSection_iff.1 hτ⟩, fun η t hη ht ↦ ⟨tfae_essentialImageProperty hη, ?_⟩⟩
  have hB : below = Local := by
    ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    exact (tfae_essentialImageProperty hη x).out 1 2
  have hE : ClosedUnderExtensions Local ↔ ∀ {a x b : C _⦋0⦌} {f : SSet.Edge a x}
      {g : SSet.Edge x b}, HasFiberSequence f g → Local (mk a) → Local (mk b) → Local (mk x) := by
    constructor
    · rintro h a x b f g ⟨σ, z, p, q, hσ, hs⟩ ha hb
      obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
      exact (mem_fullSubcategory_obj_zero _ _).1 (h σ hσ ((mem_fullSubcategory_obj_zero _ _).2 ha)
        ((mem_fullSubcategory_obj_zero _ _).2 hb))
    · intro h σ hσ ha hb
      obtain ⟨f, g, hfg⟩ := IsFiberSequence.exists_hasFiberSequence hσ
      exact (mem_fullSubcategory_obj_zero _ _).2 (h hfg ((mem_fullSubcategory_obj_zero _ _).1 ha)
        ((mem_fullSubcategory_obj_zero _ _).1 hb))
  have key := tfae_isTStructure_kernelProperty hC hη (isLoopSection_iff.2 ht)
  simp only [← hQ] at key
  rw [hE, hB]
  exact key

end HABook
