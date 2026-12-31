module

public import HASpec.Ch01.S04.S04.I004
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Spectra.Presentable

open CategoryTheory HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra

universe u

/-- Higher Algebra, Proposition 1.4.4.4 (pp. 156–157). For a presentable
quasicategory `C`, the quasicategory `Sp(C)` of spectrum objects is presentable
and evaluation `Ω∞` at any pointed zero-sphere admits a left adjoint. Moreover,
an exact functor `G : D ⟶ Sp(C)` from a presentable stable quasicategory `D`
admits a left adjoint if and only if `G ≫ Ω∞` admits a left adjoint. -/
public theorem HABook.presentableSpectrumObjects : HASpec.presentableSpectrumObjects.{u} := by
  refine ⟨nonempty_zeroSphere, fun C _ hC => ?_⟩
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have hq : (spectrumObjects C : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C
  obtain ⟨hpres, hadj⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hC
  refine ⟨hq, hpres, fun z => ⟨hadj z.val, fun D _ hD hDst G hG => ?_⟩⟩
  exact exists_leftAdjoint_iff_comp_omegaInfinity hC hD hDst z G hG
