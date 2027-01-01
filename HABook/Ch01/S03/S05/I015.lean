module

public import HASpec.Ch01.S03.S05.I015
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.GrothendieckAbelian.DerivedLocalization
import HigherAlgebra.GrothendieckAbelian.OrdinaryNerveLocalization

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.GrothendieckAbelian
open scoped Simplicial ZeroObject

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.5.15. The derived ∞-category of a Grothendieck abelian category
is the localization of the nerve of the category of chain complexes at the quasi-isomorphisms. -/
theorem grothendieckOrdinaryNerveLocalization :
    HASpec.grothendieckOrdinaryNerveLocalization.{w, v, u} := by
  intro A _ _ _ Fibrant ChAll Map d comp IsSub Fam Eqn op NerveData strict N e N' e' IsComparison
  let M : (fullChainComplexDGCategory Fibrant).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let eqAll (n : ℕ) : (fullChainComplexDGCategory ChAll).Family n ≃
      (chainComplexDGCategory A).Family n :=
    { toFun := ofInduced
      invFun := fun y => ⟨fun i => ⟨y.1 i, trivial⟩, fun I {_ _ _} h => y.2 I h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M' : (chainComplexDGCategory A).NerveModel :=
    ⟨N', fun n => (e'.1 n).trans ((Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm).trans
        (Equiv.subtypeEquiv (eqAll n) fun _ => Iff.rfl)),
      fun m n α s => congrArg (eqAll m) ((e'.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e'.1 n s).1).symm)⟩
  have hstrict {n : ℕ} (F : ComposableArrows (ChainComplex A ℤ) n) :
      eqAll n (strict F) = ofComposableArrows chainMapEquivZeroCycles F :=
    (ofComposableArrows_chainMapEquivZeroCycles F).symm
  refine ⟨?_, fun g j L ⟨hg, hj, hj', hL⟩ => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := M'.exists_nerve_iso_strictSubcomplex
      (chainComplexUnderlyingCategory A).equiv (chainComplexUnderlyingCategory A).equiv_id
      fun _ _ _ => (chainComplexUnderlyingCategory A).equiv_comp
    obtain ⟨j, L, hj, -, hj', hL⟩ := exists_derivedLocalization.{w, v, u} (fun _ => Iff.rfl) M M'
    exact ⟨φ.hom ≫ M'.strictSubcomplex.ι, j, L,
      fun n F => (eqAll n).injective ((hφ n F).trans (hstrict F).symm),
      fun n s => (eqAll n).injective (hj n s), hj', hL⟩
  · exact isLocalizationAt_quasiIso_nerve_comp_leftAdjoint.{w} (M := M) (M' := M')
      (fun _ => Iff.rfl) (fun n s => congrArg (eqAll n) (hj n s)) hj' hL
      fun n F => (congrArg (eqAll n) (hg n F)).trans (hstrict F)

end HABook
