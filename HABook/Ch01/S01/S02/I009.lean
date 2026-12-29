module

public import HASpec.Ch01.S01.S02.I009
import HigherAlgebra.Pointed.SuspensionAdditive
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.1.2.9. The groups of morphisms from suspensions are compatible with
composition, because every object and every morphism is a suspension. -/
theorem homotopyCategoryAdditive : HASpec.homotopyCategoryAdditive.{u} := by
  intro C _ hC h SuspensionSection
  have hf (f : (Δ[1] : SSet.{u}) ⟶ C) : HasCofiber f := by
    obtain ⟨ρ, h₁, h₂, h₃⟩ := h f
    exact ⟨ρ, ⟨h₁, h₂⟩, h₃⟩
  refine ⟨?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨s, h⟩ := exists_isSuspensionSection hC hf
    exact ⟨s, isSuspensionSection_iff.1 h⟩
  · have : (SSet.mapHomotopyCategory (suspension s)).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences h₂
    exact (isSuspensionSection_iff.2 h₁).hasFiniteProducts_and_nonempty_preadditive hC hf

end HABook
