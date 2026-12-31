module

public import HASpec.Ch01.S03.S05.I018
import HigherAlgebra.GrothendieckAbelian.ChainComplexTStructure
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Proof of Higher Algebra, Proposition 1.3.5.18 -/

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.GrothendieckAbelian
open scoped ZeroObject

universe w v u

/-- Higher Algebra, Proposition 1.3.5.18. For every Grothendieck abelian category `A`, the full
subcategories `Ndg(Ch(A))≥0` and `D(A)≤0` determine a t-structure on the stable ∞-category
`Ndg(Ch(A))`. -/
theorem HABook.dgNerveChainComplexTStructure : HASpec.dgNerveChainComplexTStructure.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant ChAll Map d comp IsSub Fam Eqn op NerveData vertex
    FiberSequence CofiberSequence Stable Suspension shift IsTStructure N e cx geZero dLeZero
  have : EnoughInjectives A := IsGrothendieckAbelian.enoughInjectives.{w}
  let M : (fullChainComplexDGCategory ChAll).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have htriv : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  have hdLe : dLeZero = coconnectiveFibrant M := by
    ext X
    exact exists_congr fun x => and_congr_right fun _ =>
      and_congr_left fun _ => Iff.of_eq (congrArg (fun P => P.rlp (0 : cx x ⟶ 0)) htriv)
  rw [hdLe]
  exact quasicategory_and_isStable_and_isTStructure_of_chainComplexes M
