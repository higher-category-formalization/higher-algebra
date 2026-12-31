module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Notation 1.4.2.20 (p. 146). For a quasicategory `C` admitting
finite limits, `Ω∞` evaluates a spectrum object at the pointed zero-sphere.
For every integer `n`, the functor `Ω∞−n` first shifts by `n` and then applies
`Ω∞`. For natural `n` this is equivalent to evaluation at the pointed n-sphere.

The shift uses the suspension and loop sections of Notation 1.1.2.7 on
`Sp(C)`. We require choices to exist and the resulting functors to be
independent of them up to equivalence. In pointed finite spaces we allow
any representative isomorphic in the homotopy category to the n-fold
suspension of the chosen zero-sphere. -/
@[expose] public def HASpec.shiftedSpectrumEvaluation : Prop :=
  let P : SSet.{u+1} := pointedFiniteSpaces.{u}
  let Sphere := {x : P _⦋0⦌ // IsZeroSphere x}
  let Q := (Δ[1] : SSet.{u+1}) ⊗ Δ[1]
  let Squares (X : SSet.{u+1}) := (ihom Q).obj X
  let Corners (X : SSet.{u+1}) (q : Q ⟶ X) :=
    IsZero X (q.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    IsZero X (q.app (op ⦋0⦌) (squareShapeVertex 0 1))
  let Susp (X : SSet.{u+1}) (s : X ⟶ Squares X) :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) X = 𝟙 X ∧
    ∀ x : X _⦋0⦌,
      let q := (functionSpaceVertexEquiv Q X).symm (s.app (op ⦋0⦌) x)
      Corners X q ∧ IsPushoutSquare q
  let Loop (X : SSet.{u+1}) (t : X ⟶ Squares X) :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) X = 𝟙 X ∧
    ∀ x : X _⦋0⦌,
      let q := (functionSpaceVertexEquiv Q X).symm (t.app (op ⦋0⦌) x)
      Corners X q ∧ IsPullbackSquare q
  let power {X : SSet.{u+1}} (F : X ⟶ X) (n : ℕ) := (fun G ↦ G ≫ F)^[n] (𝟙 X)
  Nonempty Sphere ∧ (∃ a, Susp P a) ∧
  ∀ (C : SSet.{u+1}) [C.Quasicategory],
    (∀ (K : SSet.{u+1}) [K.Finite] (p : K ⟶ C), ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) →
    let E : SSet.{u+1} := spectrumObjects C
    let shift (s t : E ⟶ Squares E) (n : ℤ) :=
      if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) E) n.toNat
      else power (t ≫ evalAtVertex (squareShapeVertex 0 0) E) (-n).toNat
    let level (z : Sphere) (s t : E ⟶ Squares E) (n : ℤ) :=
      shift s t n ≫ omegaInfinity C z
    (∃ s t, Susp E s ∧ Loop E t) ∧
    ∀ (z : Sphere) (s t : E ⟶ Squares E), Susp E s → Loop E t →
      omegaInfinity C z = (spectrumObjects C).ι ≫ evalAtVertex z.val C ∧
      level z s t 0 = omegaInfinity C z ∧
      (∀ (z' : Sphere) (s' t' : E ⟶ Squares E), Susp E s' → Loop E t' →
        ∀ n : ℤ, AreHomotopic (level z s t n) (level z' s' t' n)) ∧
      ∀ (a : P ⟶ Squares P), Susp P a → ∀ (n : ℕ) (x : P _⦋0⦌),
        Nonempty (HomotopyCategory.mk
          ((power (a ≫ evalAtVertex (squareShapeVertex 1 1) P) n).app (op ⦋0⦌) z.val) ≅
            HomotopyCategory.mk x) →
        AreHomotopic (level z s t n) ((spectrumObjects C).ι ≫ evalAtVertex x C)
