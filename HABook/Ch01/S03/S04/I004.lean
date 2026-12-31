module

public import HASpec.Ch01.S03.S04.I004
import HigherAlgebra.DGCategory.Nerve.QuasiIsoLocalization
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses

public section

universe v u

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory HigherAlgebra
open HigherAlgebra.DGCategory HigherAlgebra.Localization
open scoped Simplicial

namespace HABook

/-- Higher Algebra, Theorem 1.3.4.4: the derived ∞-category of an abelian category with enough
projective objects is obtained from the category of right-bounded chain complexes by inverting the
quasi-isomorphisms. -/
theorem derivedInvertsQuasiIsomorphisms : HASpec.derivedInvertsQuasiIsomorphisms.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData strict Inverts ChMinusProj ChMinusA incl
    inclCh inc W D e IsStrictInclusion
  let N : (fullChainComplexDGCategory ChMinusProj).NerveModel :=
    ⟨D, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have : D.Quasicategory := N.quasicategory
  obtain ⟨i, L, hi, hL, hiL⟩ := NerveModel.exists_isLocalizationAt_quasiIso N
    fun K => (inclCh.obj K).property
  have hW : (fun ⦃x y : (nerve ChMinusA.FullSubcategory) _⦋0⦌⦄ (E : SSet.Edge x y) =>
      SSet.yonedaEquiv.symm E.edge ∈ W) = fun x y E => QuasiIso ((E.edge :
        ComposableArrows ChMinusA.FullSubcategory 1).map (homOfLE (Fin.zero_le 1))).hom := by
    funext x y E
    exact congrArg (fun v : ComposableArrows ChMinusA.FullSubcategory 1 =>
      QuasiIso (v.map (homOfLE (Fin.zero_le 1))).hom) (SSet.yonedaEquiv.apply_symm_apply E.edge)
  have hL' := (congrArg (fun S => IsLocalizationAt S L) hW).mpr hL
  refine ⟨i, L, fun n F => (hi n F).trans (ofComposableArrows_fullChainMapEquivZeroCycles F),
    isLocalizationAt_mem_iff.1 hL', hiL, fun Q _ q hq => ?_⟩
  have hq' := isLocalizationAt_mem_iff.2 hq
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hq' hL'.1
  exact ⟨k, categoricalEquivalences_of_isLocalizationAt hq' hL' hk, hk⟩

end HABook
