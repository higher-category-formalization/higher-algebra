module

public import HASpec.Ch01.S03.S05.I013
import HigherAlgebra.GrothendieckAbelian.DerivedLocalization

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.GrothendieckAbelian
open scoped Simplicial ZeroObject

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.5.13. The derived ∞-category `D(A)` of a Grothendieck abelian
category `A` is a localization of the differential graded nerve `N_dg(Ch(A))`. -/
theorem grothendieckDerivedLocalization : HASpec.grothendieckDerivedLocalization.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant ChAll Map d comp IsSub Fam Eqn op NerveData
    N e N' e'
  have htriv : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  let M : (fullChainComplexDGCategory Fibrant).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let eqAll (n : ℕ) : (fullChainComplexDGCategory ChAll).Family n ≃
      (chainComplexDGCategory A).Family n :=
    { toFun := ofInduced
      invFun := fun y => ⟨fun i => ⟨y.1 i, trivial⟩, fun I {_ _ _} h => y.2 I h⟩
      left_inv := fun ⟨X, f⟩ => Sigma.ext (funext fun _ => rfl) (heq_of_eq rfl)
      right_inv := fun ⟨X, f⟩ => rfl }
  let M' : (chainComplexDGCategory A).NerveModel :=
    ⟨N', fun n => (e'.1 n).trans ((Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm).trans
        (Equiv.subtypeEquiv (eqAll n) fun _ => Iff.rfl)),
      fun m n α s => congrArg (eqAll m) ((e'.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e'.1 n s).1).symm)⟩
  obtain ⟨j, L, hj_eq, hj_mono, hj_ff, hL⟩ := exists_derivedLocalization.{w, v, u}
    (Q := Fibrant) (fun X => by change trivialCofibrations.rlp (0 : X ⟶ 0) ↔ _; rw [htriv]) M M'
  refine ⟨j, L, fun n s => ?_, hj_mono, hj_ff, hL⟩
  exact (eqAll n).injective (hj_eq n s)

end HABook
