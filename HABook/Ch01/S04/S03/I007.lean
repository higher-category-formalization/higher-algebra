module

public import HASpec.Ch01.S04.S03.I007
import all HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.Excision.FilteredColimits
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Presentable.CompactGeneration
import HigherAlgebra.Presentable.CompactlyGeneratedFilteredColimits
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Presentable HigherAlgebra.Excision HigherAlgebra.FiniteSpaces
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

/-- HA Proposition 1.4.3.7 (p. 152). Apply the Ind and adjunction argument
to evaluation at every pointed finite space. These evaluations detect equivalences
pointwise, so no reduction to a family of sphere evaluations is needed. -/
public theorem HABook.spectrumObjectsCompactlyGenerated :
    HASpec.spectrumObjectsCompactlyGenerated.{u} := by
  intro C _ hC
  let K : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : K.Quasicategory := pointedFiniteSpaces_quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let hSp : (reducedExcisiveFunctors K C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors K C
  obtain ⟨hp, ha⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC.1
  refine ⟨hSp, isKappaCompactlyGenerated_of_jointlyConservative
    (D := (reducedExcisiveFunctors K C : SSet.{u + 1})) hp Cardinal.isRegular_aleph0
    (I := K _⦋0⦌) (A := fun _ ↦ C) (fun _ ↦ hC.2)
    (fun x ↦ (reducedExcisiveFunctors K C).ι ≫ evalAtVertex x C) ha ?_ ?_⟩
  · intro x
    have h := (AccessibleFunctorsDefinition.isSmallKappaContinuous_lift_iff.{u+1, 0, u, u}).mpr
      (isSmallKappaContinuous_eval_reducedExcisiveFunctors
        (HigherAlgebra.hasLeftExactFilteredColimits_of_compactlyGenerated hC) x)
    rwa [Cardinal.lift_aleph0] at h
  · intro x y f hf
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    apply SliceClassification.isIso_homMk_of_fullSubcategory_ι (reducedExcisive_full K C) e
    exact (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).mpr hf
