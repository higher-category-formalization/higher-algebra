module

public import HASpec.Ch04.S07.S03.I005

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsColimitDiagram simplexCategoryNerve simplicialJoinInl simplicialRightCone)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 4.7.3.12 (September 2017, pp. 687–688). Let `M` be left-tensored
over a monoidal ∞-category `C`, let `A` be an algebra in `C`, and let `θ : LMod_A(M) ⟶ M`
be the forgetful functor. Every `θ`-split simplicial object `V` has a colimit in `LMod_A(M)`,
its underlying simplicial object has a colimit in `M`, and `θ` preserves every colimit of `V`.

The printed clause (1) places the colimit in `M`. We include both this conclusion for
the underlying diagram and the colimit in `LMod_A(M)` constructed in the proof on p. 688
and needed for Theorem 4.7.3.5(c)(2). As in `barrBeckLurie`, the coCartesian fibration
of ∞-operads `q` encodes the left action, `M` is its module fiber, and `θ` evaluates
at the module color on the fiber of restriction over `A`. The splitting is an extension
of `V ≫ θ` along the inclusion of `N(Δ)ᵒᵖ` into `N(Δ₋∞)ᵒᵖ`. -/
def leftModuleSplitColimits : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LM.{u}),
    isOperadCocartesianFibration lmMap q →
    ∀ A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌,
      let pointA : (Δ[0] : SSet.{u}) ⟶ FunOver assocIncl q :=
        SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A)
      let LModA := pullback (restrictToAlg q) pointA
      let M := pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u})
      let θ : LModA ⟶ M := pullback.fst (restrictToAlg q) pointA ≫ forgetToFiber q
      let K := (simplexCategoryNerve.{u}).op
      let incl := simplicialJoinInl K (Δ[0] : SSet.{u})
      ∀ V : K ⟶ LModA,
        (∃ W : negInfIndex.{u} ⟶ M, negInfOrdinaryIncl.{u} ≫ W = V ≫ θ) →
        (∃ c : simplicialRightCone K ⟶ LModA, incl ≫ c = V ∧ IsColimitDiagram c) ∧
        (∃ d : simplicialRightCone K ⟶ M, incl ≫ d = V ≫ θ ∧ IsColimitDiagram d) ∧
        (∀ c : simplicialRightCone K ⟶ LModA, incl ≫ c = V →
          IsColimitDiagram c → IsColimitDiagram (c ≫ θ))

end HASpec
