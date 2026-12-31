module

public import HASpec.Ch01.S04.S03.I004
import HABook.Ch01.S04.S02.I017
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.Generation.OrthogonalPair
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
-- Reuse the general mapping-space tests for finality, adjunction and change of source.
import all HigherToposTheory.Chapter7.ClosedSubtoposLocalization
import all HigherToposTheory.Chapter7.ToposShape.PointInitiality
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.PointedObjects HigherAlgebra.Stable
open HigherToposTheory.ClosedSubtoposLocalization
  (isFinal_iff_forall_isWeaklyContractible isWeaklyContractible_leftMappingSpace_iff_of_adjoint)
open LeanFormalizations.Quasicategories (IsFinal leftMappingSpace)
open scoped Simplicial

universe u

namespace HABook

-- The images of a small family of colimit generators under the left adjoint
-- detect finality after applying the right adjoint.
private theorem detectFinal {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u + 1} C)
    {L : C ⟶ D} {R : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R) :
    ∃ (I : Type u) (X : I → D _⦋0⦌), ∀ y : D _⦋0⦌,
      IsFinal C (R.app (op ⦋0⦌) y) ↔ ∀ i, IsWeaklyContractible (leftMappingSpace (X i) y) := by
  obtain ⟨-, κ, hκ⟩ := hc.1
  obtain ⟨G, hs, gen⟩ :=
    SmallSetLocality.HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hκ
  let e : G ≃ Shrink.{u} G := equivShrink _
  refine ⟨Shrink.{u} G, fun i ↦ L.app (op ⦋0⦌) (e.symm i).val, fun y ↦ ?_⟩
  rw [isFinal_iff_forall_isWeaklyContractible]
  constructor
  · exact fun h i ↦ (isWeaklyContractible_leftMappingSpace_iff_of_adjoint adj _ y).mp (h _)
  · intro h z
    obtain ⟨K, _, c, hcol, hbase, ⟨i⟩⟩ := gen z
    apply ToposShape.isWeaklyContractible_leftMappingSpace_of_iso_left i
    rw [app_simplicialRightConeVertex, colimitConeApex_eq_app_coneApex]
    apply ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram c hcol
    intro k
    apply (isWeaklyContractible_leftMappingSpace_iff_of_adjoint adj _ y).mpr
    simpa only [Equiv.symm_apply_apply] using h (e ⟨_, hbase k⟩)

/-- HA Proposition 1.4.3.4. Apply the generation criterion of 1.4.4.11 to
the suspension spectra of a small family of generators. By adjunction their
right orthogonal consists of spectra whose evaluation is final. -/
public theorem spectrumObjectsTStructure : HASpec.spectrumObjectsTStructure.{u} := by
  unfold HASpec.spectrumObjectsTStructure
  intro vertex fiber cofiber stable suspension shift tStructure pt zeroSphere
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨f, hf⟩ := exists_leftAdjoint_pointedObjectsTarget
    exists_isFinal_finiteSpaces.{u} admitsFiniteColimits_finiteSpaces
  refine ⟨⟨f.app (op ⦋0⦌) pt, f, hf, ⟨Iso.refl _⟩⟩, ?_⟩
  intro C _ hc E
  let : E.Quasicategory := quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  have st : IsStable E := isStable_iff_isStableQuasicategory.mpr
    (stableSpectrumObjects C
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mp
        hc.admitsFiniteLimits))
  obtain ⟨pres, eval⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hc
  refine ⟨inferInstance, st, pres, ?_⟩
  -- Evaluation admits a left adjoint at every vertex, hence at every allowed sphere.
  intro s _
  obtain ⟨L, adj⟩ := eval s
  obtain ⟨I, X, test⟩ := detectFinal (D := E) hc adj
  exact Generation.existsUnique_of_orthogonal (D := E) pres st I X _ test

end HABook
