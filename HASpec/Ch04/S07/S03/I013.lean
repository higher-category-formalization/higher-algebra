module

public import HASpec.Ch04.S07.S03.I005

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsColimitDiagram IsQuasicategoryLeftAdjoint simplexCategoryNerve
  simplicialJoinInl simplicialRightCone)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 4.7.3.13 (September 2017, p. 688). Let `G : D ⟶ C` admit a left
adjoint `F` and let `(T, Gbar)` be an endomorphism monad for `G`. If every `G`-split simplicial
object of `D` admits a colimit and `G` preserves these colimits, then the induced comparison
functor `G' : D ⟶ LMod_T(C)` admits a fully faithful left adjoint.

We use the split extension and colimit tests of 4.7.3.5(c)(2) and quantify over the canonical
functor characterized in 4.7.3.4. All ∞-categories are modeled in the same universe. -/
def monadicComparisonHasFullyFaithfulLeftAdjoint : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (F : C ⟶ D),
    IsQuasicategoryLeftAdjoint F G →
    ∀ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌),
      IsEndomorphismMonad G
        ((pullback.fst (restrictFun C D)
          (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
            (op ⦋0⦌) Gbar) →
      (∀ V : (simplexCategoryNerve.{u}).op ⟶ D,
        (∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl.{u} ≫ W = V ≫ G) →
        (∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
          simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V ∧
          IsColimitDiagram q) ∧
        (∀ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
          simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V →
          IsColimitDiagram q → IsColimitDiagram (q ≫ G))) →
      ∀ G' : D ⟶ LModObjOfMonad C T, IsInducedModFunctor Gbar G' →
        ∃ L : LModObjOfMonad C T ⟶ D, IsQuasicategoryLeftAdjoint L G' ∧ IsFullyFaithful L

end HASpec
