module

public import HigherAlgebra.Differentiation.Defs

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Differentiation HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Example 6.2.1.4 (September 2017, p. 1073).
Postcomposition with a left exact functor restricts to spectrum objects.
Every such restriction is exact and its canonical comparison exhibits it
as a derivative. Exactness here is preservation of finite limits between
stable categories, as in the unary derivative test. Taking both functors
to be identities gives the identity case. -/
@[expose] public def HASpec.derivativeOfLeftExactFunctor : Prop :=
  let finiteLimits (X : SSet.{u + 1}) : Prop :=
    ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ X), ∃ q : simplicialLeftCone J ⟶ X,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D),
    finiteLimits C → finiteLimits D → PreservesFiniteLimits F →
    let induced (f : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1})) :=
      f ≫ (spectrumObjects D).ι = (spectrumObjects C).ι ≫ (ihom P).map F
    (∃ f, induced f) ∧
    ∀ f, induced f → PreservesFiniteLimits f ∧
      ∀ s : {x : P _⦋0⦌ // IsZeroSphere x},
        let x := functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F)
        let y := ((ihom _).map (omegaInfinity D s)).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f)
        ∃ h : x = y, ExhibitsUnaryDerivative s F f ((Edge.id x).ofEq rfl h)
