module

public import HASpec.Ch02.S03.S03.I014

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (simplicialGeometricWeakEquivalences)
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 2.3.3.16 (September 2017, pp. 263–264).
The point of the slice denoted by {⟨m⟩} in the display is the whole
active arrow α with that domain. The source structure map is f ≫ p,
as required by commutation over the nerve of pointed finite sets. -/
@[expose] public def HASpec.weakApproximationIffActiveFiberEquivalences : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p → unaryKan p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O),
      isGeneralizedInfinityOperad C (f ≫ p) → isOperadMap (f ≫ p) p f →
      (isWeakApproximation p f ↔ ∀ (c : C _⦋0⦌)
        (α : (sliceAt ((f ≫ p).app (op ⦋0⦌) c)) _⦋0⦌), isActiveVertex α →
          simplicialGeometricWeakEquivalences
            (comparison p f c (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _)))
