module

public import HASpec.Ch01.S03.S03.I014
import HigherAlgebra.DGCategory.Nerve.ConnectivePresheaves.Equivalence

/-! # Proof of Higher Algebra, Proposition 1.3.3.14 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.DGCategory.ConnectivePresheaves HigherAlgebra.ProjectiveObjects Opposite

universe u

/-- Higher Algebra, Proposition 1.3.3.14. Let `A` be a small abelian category with enough
projective objects, let `Aproj` be its full subcategory of projective objects, and let `Ahat` be
the category of finite-product-preserving presheaves on `Aproj`. Then representable presheaves on
`Aproj` are projective in `Ahat`, and for any abelian structure on `Ahat` there is a unique
degree-zero inclusion `ι : ulift(N(Aproj)) ⟶ D⁻≥0(Ahat)` and a categorical equivalence
`ψ : D⁻≥0(Ahat) ⟶ P_Σ(N(Aproj))` such that `ι ≫ ψ` is homotopic to the Yoneda embedding
into `P_Σ(N(Aproj))`. -/
theorem HABook.connectiveDerivedIndEquivalence : HASpec.connectiveDerivedIndEquivalence.{u} := by
  intro A _ _ _ Aproj ProdPreserving Ahat yA
  refine ⟨projective_representableProductPreserving A, ?_⟩
  intro yProj' _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl N e cx geZero connective
    inZero DegreeZero
  let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
    ⟨N, fun n ↦ (e.1 n).trans (Equiv.subtypeEquivRight fun x ↦
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s ↦ (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  obtain ⟨j₀, hj₀, -⟩ := M.existsUnique_isDegreeZeroInclusion_connective
  let ι₀ := uliftNerveMap (representableProjective A) ≫ j₀
  have hι₀ : DegreeZero ι₀ := by
    intro n s
    exact (NerveModel.isDegreeZeroInclusion_iff (M := M)).1 hj₀ n
      (s.down ⋙ representableProjective A)
  have huniq : ∀ ι, DegreeZero ι → ι = ι₀ := by
    intro ι hι
    apply NatTrans.ext
    funext n
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply (e.1 n).injective
    apply Subtype.ext
    exact (hι n s).trans (hι₀ n s).symm
  refine ⟨⟨ι₀, hι₀, huniq⟩, fun ι hι ↦ ?_⟩
  rw [huniq ι hι]
  exact exists_equivalence_connective_productPreservingPresheaves A M hj₀
