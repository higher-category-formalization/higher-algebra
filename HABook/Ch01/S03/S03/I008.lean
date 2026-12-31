module

public import HASpec.Ch01.S03.S03.I008
import HigherAlgebra.DGCategory.Nerve.ConnectiveUniversalProperty

/-! # Proof of Higher Algebra, Theorem 1.3.3.8 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

/-- Higher Algebra, Theorem 1.3.3.8. Let `A` be an abelian category with enough projective objects,
and let `C` be an ∞-category with geometric realizations. The functors from the connective part of
the derived ∞-category to `C` that preserve geometric realizations are the functors from the nerve
of the projective objects to `C`. Such a functor preserves finite coproducts exactly when its
restriction to the projective objects does. -/
theorem HABook.connectiveDerivedUniversalProperty :
    HASpec.connectiveDerivedUniversalProperty.{v, u} := by
  intro A _ _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl diagram Δop Admits Preserves
    PreservesCoproducts N e cx geZero inZero connective DegreeZero
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have h (j : nerve (isProjective A).FullSubcategory ⟶ (connective : SSet)) :
      M.IsDegreeZeroInclusion (j ≫ connective.ι) ↔ DegreeZero j :=
    NerveModel.isDegreeZeroInclusion_iff (M := M)
  exact ⟨(existsUnique_congr h).1 M.existsUnique_isDegreeZeroInclusion_connective,
    fun C _ hC j hj ↦ ⟨NerveModel.categoricalEquivalences_restrict_degreeZero ((h j).2 hj) hC,
      fun F hF ↦ NerveModel.preservesFiniteCoproducts_iff_restrict_degreeZero ((h j).2 hj) hF⟩⟩
