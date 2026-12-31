module

public import HASpec.Ch04.S05.S01.I003
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (AreHomotopic IsJoyalHomotopyPullback)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HASpec

namespace Ch04S05S01

/-- Given a functor `Ψ : Mod(C) ⟶ LMod(C)` fitting into a strictly commutative square over
`CAlg(C) ⟶ Alg(C)`, the induced map on strict fibers `Mod_A(C) ⟶ LMod_A(C)` for
`A ∈ CAlg(C)`. -/
noncomputable def commModToLModOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (Ψ : commModules p ⟶ (leftModules p : SSet.{u}))
    (sq : CommSq Ψ (commModulesToCAlg p) (lmodToAlg p) (calgToAlg p))
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    commModulesOver p A ⟶ leftModulesOver p ((calgToAlg p).app (op ⦋0⦌) A) :=
  strictPullbackLift
    (commModulesOverToCommModules p A ≫ Ψ)
    { app _ := TypeCat.ofHom fun x ↦ x.1.1.1.2
      naturality _ _ _ := rfl }
    (by
      rw [Category.assoc, sq.w]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change (calgToAlg p).app n ((commModulesOperadToCAlg p).app n x.1.1.1.1) =
        (SSet.const ((calgToAlg p).app (op ⦋0⦌) A) :
          (Δ[0] : SSet.{u}) ⟶ (assocAlgebras p : SSet.{u})).app n x.1.1.1.2
      rw [x.1.1.2]
      have hconst : ∀ {X : SSet.{u}} (v : X _⦋0⦌) (y : (Δ[0] : SSet.{u}).obj n),
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X).app n y =
            X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v := by
        intro X v y
        have hy : y = (Δ[0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) :=
          ULift.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
            Fin.ext (by
              have h1 : (y.down.toOrderHom i).val < 1 := (y.down.toOrderHom i).isLt
              have h2 : (((Δ[0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
                (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).down.toOrderHom i).val < 1 :=
                (((Δ[0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
                  (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).down.toOrderHom i).isLt
              omega))))
        rw [hy]
        have hnat := NatTrans.naturality_apply (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X)
          (SimplexCategory.const n.unop ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        have hv : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v := by
          simp
        exact hnat.trans (congrArg (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) hv)
      rw [hconst, hconst]
      exact congrArg (fun g : (commAlgebras p : SSet.{u}).obj (op ⦋0⦌) ⟶
        (assocAlgebras p : SSet.{u}).obj n ↦ g A)
        ((calgToAlg p).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op))

end Ch04S05S01

/-- Higher Algebra, Corollary 4.5.1.6 (Sept 2017, p. 594). Let `p : C⊗ ⟶ N(Fin∗)` be an
∞-operad. Combining Proposition 4.5.1.4 with the equivalence `LMod(C) ⟶ LMod^{A∞}(C)` of
Proposition 4.2.2.12 yields a functor `Ψ : Mod(C) ⟶ LMod(C)` over `CAlg(C) ⟶ Alg(C)` such that:
1. The resulting square `Mod(C) ⟶ LMod(C)` over `CAlg(C) ⟶ Alg(C)` is a homotopy pullback of
   ∞-categories.
2. The composite `Mod(C) →Ψ→ LMod(C) ⟶ LMod^{A∞}(C)` is homotopic to the functor `Θ` of
   Construction 4.5.1.3.
3. For every `A ∈ CAlg(C)`, the induced map on fibers `Mod_A(C) ⟶ LMod_A(C)` is a categorical
   equivalence compatible up to homotopy with `Mod_A(C) →Θ_A→ LMod^{A∞}_A(C)` and
   `LMod_A(C) ⟶ LMod^{A∞}_A(C)`. -/
def commModulesLeftModulesComparison : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    Ch04S05S01.isInfinityOperad C p →
      ∃ (Ψ : Ch04S05S01.commModules p ⟶ (Ch04S05S01.leftModules p : SSet.{u}))
        (sq : CommSq Ψ (Ch04S05S01.commModulesToCAlg p)
          (Ch04S05S01.lmodToAlg p) (Ch04S05S01.calgToAlg p)),
        IsJoyalHomotopyPullback sq ∧
        AreHomotopic (Ψ ≫ Ch04S05S01.lmodToLModAInf p) (Ch04S05S01.commModToLModAInf p) ∧
        ∀ A : (Ch04S05S01.commAlgebras p : SSet.{u}) _⦋0⦌,
          IsCategoricalEquivalence (Ch04S05S01.commModToLModOver p Ψ sq A) ∧
          AreHomotopic
            (Ch04S05S01.commModToLModOver p Ψ sq A ≫
              Ch04S05S01.lmodToLModAInfOver p ((Ch04S05S01.calgToAlg p).app (op ⦋0⦌) A))
            (Ch04S05S01.commModToLModAInfOver p A)

end HASpec
