module

public import HASpec.Ch01.S03.S05.I009
import HigherAlgebra.GrothendieckAbelian.DerivedCategoryStable

/-! # Proof of Higher Algebra, Proposition 1.3.5.9 -/

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.GrothendieckAbelian
open scoped ZeroObject

universe w v u

/-- Higher Algebra, Proposition 1.3.5.9. For every Grothendieck abelian category `A`, the derived
∞-category `D(A)` is stable. The argument works in every abelian category. -/
theorem HABook.grothendieckDerivedStable : HASpec.grothendieckDerivedStable.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant Map d comp IsSub Fam Eqn op NerveData corner
    FiberSequence CofiberSequence Stable N e
  let M : (fullChainComplexDGCategory Fibrant).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have htriv : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  have hF : Fibrant = fun K : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : K ⟶ 0) := by
    funext K
    exact congrArg (fun P => P.rlp (0 : K ⟶ 0)) htriv
  change M.toSSet.Quasicategory ∧ Stable M.toSSet
  clear_value M
  generalize Fibrant = Q at M hF
  subst hF
  exact quasicategory_and_isStable_of_fibrant M
