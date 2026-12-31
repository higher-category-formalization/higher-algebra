module

public import HASpec.Ch02.S02.S04.I013
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

public section

open CategoryTheory Opposite SSet HigherToposTheory HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories
  (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first isCocartesianEdge_of_invStruct)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 2.2.4.13. For the “if” direction we use the outer horn criterion for
localization in place of the mapping space pullback of HTT 2.4.4.3. Fill the projected horn using
the base localization, then lift the filler using the coCartesian edge. As in the source, HTT
5.2.7.8 gives reflectivity. For the converse, compare the given localization with a coCartesian
lift of a chosen base localization at the same source. Their targets differ by an equivalence. -/
theorem HABook.innerFibrationReflectivePullback :
    HASpec.innerFibrationReflectivePullback.{u} := by
  intro C D _ _ p _ Q P hQ lift
  have localize {f : (Δ[1] : SSet.{u}) ⟶ C} (hg : IsLocalizationMorphism Q (f ≫ p))
      (hf : IsCocartesianEdge p f) : IsLocalizationMorphism P f := by
    obtain ⟨ht, fill⟩ := (isLocalizationMorphism_iff_forall_horn Q _).1 hg
    refine (isLocalizationMorphism_iff_forall_horn P f).2 ⟨ht, fun n d hd hP => ?_⟩
    obtain ⟨b, hb⟩ := fill n (d ≫ p) (by rw [← Category.assoc, hd]) hP
    obtain ⟨⟨a, ha, -⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn p f).1 hf n
      ⟨hb.symm⟩ hd
    exact ⟨a, ha⟩
  have chooseLift (x : C _⦋0⦌) :
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C, edgeSource e = x ∧
        IsLocalizationMorphism Q (e ≫ p) ∧ IsCocartesianEdge p e := by
    obtain ⟨g, hs, hg⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism Q).1
      hQ (p.app (op ⦋0⦌) x)
    obtain ⟨e, he, rfl, hc⟩ := lift x g hs hg
    exact ⟨e, he, hg, hc⟩
  refine ⟨fun f => ⟨fun hf => ?_, fun h => localize h.1 h.2⟩,
    (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P).2 fun x => ?_⟩
  · obtain ⟨e, hs, hg, he⟩ := chooseLift (edgeSource f)
    obtain ⟨σ, h₂, h₁, h₀⟩ := exists_triangle_of_isLocalizationMorphism P (localize hg he) hf hs
    constructor
    · refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy Q _).2
        ⟨((isLocalizationMorphism_iff_mem_arrowsInvertedBy P f).1 hf).1, ?_⟩
      rw [← h₁, Category.assoc]
      refine (arrowsInvertedBy_twoOfThree Q (σ ≫ p)).1 ?_ ?_
      · rw [← Category.assoc, h₂]
        exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy Q _).1 hg).2
      · rw [← Category.assoc]
        exact mem_arrowsInvertedBy_of_isEquivalenceEdge Q
          (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h₀ p)
    · rw [← h₁, isCocartesianEdge_iff_shared]
      apply (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first p σ
        ((isCocartesianEdge_iff_shared p _).1 (h₂.symm ▸ he))).1
      exact isCocartesianEdge_of_invStruct p _ ((isIso_homMk_iff_nonempty_invStruct _).1 h₀)
  · obtain ⟨e, hs, hg, he⟩ := chooseLift x
    exact ⟨e, hs, localize hg he⟩
