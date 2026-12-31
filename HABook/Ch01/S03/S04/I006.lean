module

public import HASpec.Ch01.S03.S04.I006
import HigherAlgebra.DGCategory.Nerve.ProjectiveCoreflection
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Localization.InvertingEdgeClasses

public section

universe v u

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory HigherAlgebra
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Localization
open scoped Simplicial

namespace HABook

/-- Higher Algebra, Proposition 1.3.4.6: the inclusion of the derived ∞-category into the
differential graded nerve of all right-bounded complexes has a right adjoint, and every right
adjoint inverts exactly the quasi-isomorphisms. -/
theorem derivedRightAdjoint : HASpec.derivedRightAdjoint.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData Inverts ChMinusProj ChMinusA incl D eD M eM
    IsInclusion IsQuasiIsoEdge W
  let model {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
      {S : SSet.{max u v}} (eQ : NerveData Q S) : (fullChainComplexDGCategory Q).NerveModel :=
    ⟨S, fun n => (eQ.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (eQ.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (eQ.1 n s).1).symm⟩
  let N' := model ChMinusProj eD
  let M' := model ChMinusA eM
  have : D.Quasicategory := N'.quasicategory
  have : M.Quasicategory := M'.quasicategory
  have hW {x y : M _⦋0⦌} (E : M.Edge x y) : SSet.yonedaEquiv.symm E.edge ∈ W ↔
      QuasiIso (M'.edgeEquivFullChainMap x y E).hom :=
    NerveModel.exists_quasiIso_iff_edgeEquivFullChainMap (M := M') E
      (Equiv.apply_symm_apply _ _).symm
  obtain ⟨j, -, hj, -⟩ := exists_mono_nerve_of_fullSubcategory
    (fun K => (NerveModel.boundedBelow_isProjective_iff K).1) N' M'
  refine ⟨⟨j, hj⟩, fun j hj => ?_⟩
  obtain ⟨h₁, h₂⟩ := NerveModel.exists_rightAdjoint_and_isLocalizationAt_quasiIso
    (N := N') (M := M') hj
  have hW' : (fun ⦃x y : M _⦋0⦌⦄ (E : M.Edge x y) => SSet.yonedaEquiv.symm E.edge ∈ W) =
      fun x y E => QuasiIso (M'.edgeEquivFullChainMap x y E).hom := by
    funext x y E
    exact propext (hW E)
  refine ⟨h₁, fun G hG => ⟨fun α => ?_, ?_, fun Q _ q hq => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective α
    let E : M.Edge _ _ := SSet.Edge.mk s rfl rfl
    exact (isEquivalenceEdge_yonedaEquiv_symm_comp_iff E G).trans
      (((h₂ G hG).1 E).trans (hW E).symm)
  · exact isLocalizationAt_mem_iff.1 (hW' ▸ (h₂ G hG).2.1)
  · exact (h₂ G hG).2.2 Q q (hW' ▸ isLocalizationAt_mem_iff.2 hq)

end HABook
