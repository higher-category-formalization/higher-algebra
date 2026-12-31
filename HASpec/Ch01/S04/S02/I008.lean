module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter4.FiniteColimits

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.4.2.8 (p. 142). For every quasicategory `C`
admitting finite limits, a spectrum object of `C` is a reduced, excisive
functor from pointed finite spaces to `C`, and `Sp(C)` coincides with
`Exc_*(S^{fin}_*, C)` as the full subcategory of `Fun(S^{fin}_*, C)` spanned
by the spectrum objects.

The final clause characterizes being the full subcategory spanned by spectrum
objects via unique factorization of diagrams whose vertices are spectrum
objects, matching Definition 1.4.2.1. -/
@[expose] public def HASpec.spectrumObjects : Prop :=
  let S : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let FiniteLimits (X : SSet.{u + 1}) : Prop :=
    ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ X), ∃ q : simplicialLeftCone J ⟶ X,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], FiniteLimits C →
    (∀ X : S ⟶ C, IsSpectrumObject X ↔ IsReduced X ∧ IsExcisive X) ∧
    HigherAlgebra.Spectra.spectrumObjects C = reducedExcisiveFunctors S C ∧
    (HigherAlgebra.Spectra.spectrumObjects C : SSet.{u + 1}).Quasicategory ∧
    ∀ (K : SSet.{u + 1}) (g : K ⟶ (ihom S).obj C),
      (∃! h : K ⟶ (HigherAlgebra.Spectra.spectrumObjects C : SSet.{u + 1}),
        h ≫ (HigherAlgebra.Spectra.spectrumObjects C).ι = g) ↔
        ∀ k : K _⦋0⦌, IsSpectrumObject ((functionSpaceVertexEquiv S C).symm (g.app (op ⦋0⦌) k))
