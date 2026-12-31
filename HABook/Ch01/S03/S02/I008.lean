module

public import HASpec.Ch01.S03.S02.I008
import HigherAlgebra.DGCategory.Nerve.ComplexDuality
import HigherAlgebra.DGCategory.Nerve.LowSimplices
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import HigherAlgebra.DGCategory.Nerve.Quasicategory

/-! # Proof of Higher Algebra, Variant 1.3.2.8 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

/-- Higher Algebra, Variant 1.3.2.8. The ∞-category of left bounded complexes of injective objects
exists and is unique, and its opposite is the derived ∞-category of the opposite category. -/
theorem HABook.derivedInfinityCategoryInjective :
    HASpec.derivedInfinityCategoryInjective.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChPlus ChMinus dual
  let model {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
      {N : SSet} (e : NerveData Q N) : (fullChainComplexDGCategory Q).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let M := (fullChainComplexDGCategory ChPlus).nerveModel
  have hQ (K) : ChMinus (dual K) ↔ ChPlus K :=
    boundedBelow_dualComplex_iff (injectiveOpFunctor A) K
  refine ⟨⟨M.toSSet, ⟨fun n => (M.equiv n).trans (Equiv.subtypeEquivRight
      isCoherent_fullChainComplexDGCategory_iff), fun m n α s => (M.equiv_map m n α s).trans
        (pullback_fullChainComplexDGCategory _ _)⟩⟩, fun N e => ⟨(model _ e).quasicategory,
    (model _ e).vertex_bijective, fun N' e' => ?_⟩, inferInstance, fun K => (hQ K).2,
    fun N e N' e' => existsUnique_iso_op_nerve_dualComplex (injectiveOpFunctor A)
      (injectiveOpFunctor_obj_bijective A) hQ (model _ e) (model _ e')⟩
  obtain ⟨Φ, h, h'⟩ := (model _ e').existsUnique_iso_nerveModel (model _ e)
  exact ⟨Φ, fun n s => Subtype.ext (Subtype.ext_iff.1 (h n s) :),
    fun Ψ hΨ => h' Ψ fun n s => Subtype.ext (Subtype.ext_iff.1 (hΨ n s) :)⟩
