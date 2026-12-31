module

public import HASpec.Ch01.S02.S04.I009
import HABook.Ch01.S02.S04.I004
import HigherAlgebra.SemiSimplicial.FreeSimplicialObject
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartHomological

/-!
# The spectral sequence of a semisimplicial object

The left Kan extension of a semisimplicial object exists, because a stable quasicategory has finite
colimits. The filtered object, the spectral sequence and the isomorphisms `Θ` of the simplicial
object given by this extension come from the theorem on simplicial objects. The library theorem
replaces the normalized complex of the simplicial object by the unnormalized complex of the
semisimplicial object.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.Nerve HigherAlgebra.Stable HigherAlgebra.SemiSimplicial
open HigherAlgebra.Pointed AlgebraicTopology.DoldKan
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v w

public theorem HABook.semisimplicialSpectralSequence :
    HASpec.semisimplicialSpectralSequence.{v, w} := by
  intro C _ (hC : IsStable C)
  obtain ⟨hF, hD, hY, h4⟩ := HABook.simplicialObjectSpectralSequence.{v, w} C hC
  refine ⟨exists_freeSimplicialObject (IsStable.admitsFiniteColimits hC), ?_⟩
  intro P Q (h : IsTStructure P Q) s hs _ _ _ _ _ _ _ _ T _ _ _ _ _ ι A _ _ π₀ e hπ he _ π
    _ _ _ _ _ E Differential _ _ _ _ _ _ _ _ _ _
  obtain ⟨h5, h6, -⟩ := h4 P Q h s hs ι A π₀ e hπ he
  obtain ⟨τle, τge, hle, hge, hπ⟩ := hπ
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  refine ⟨fun M n ↦ differential_comp_differential M n, ?_⟩
  intro K
  refine ⟨h6, fun X L hL ↦ ⟨?_, fun F G hG ↦ ?_⟩⟩
  · obtain ⟨F, hF⟩ := hF (smallNerveMap fullInclusion.op ≫ L)
    obtain ⟨D, hD⟩ := hD _ F hF
    obtain ⟨G, hG⟩ := hY D
    exact ⟨F, G, hF, D, hD, hG⟩
  · refine ⟨(h5 _ F G hG).1, fun S u hS ↦ ⟨(h5 _ F G hG).2 S u hS, fun q Θ hΘ ↦ ?_⟩⟩
    obtain ⟨rfl, hL⟩ := hL
    have : (CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ heartFunctor π₀ e).Additive :=
      inferInstance
    have : PreservesFiniteCoproducts (π q) := inferInstanceAs (PreservesFiniteCoproducts
      (CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ heartFunctor π₀ e))
    exact existsUnique_iso_alternatingFaceMapComplex hL (π q)
      (E := fun p ↦ (S.page 1 le_rfl).X ((p : ℤ), q))
      (d := fun p ↦ (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q))
      (fun p ↦ u 1 le_rfl p q ≪≫ Θ _ F G hG p)
      fun p ↦ (hΘ.2.1 _ F G hG S u hS p).trans (Category.assoc _ _ _).symm
