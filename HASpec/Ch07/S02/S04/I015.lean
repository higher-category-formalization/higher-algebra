module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Defs

/-! # Higher Algebra, Lemma 7.2.4.15 -/

universe u v w

/-- Over a left coherent associative ring, finitely generated submodules of
finite free and finitely presented left modules are finitely presented. The
kernel and cokernel of a map between finitely presented left modules are
finitely presented. The coherence hypothesis concerns left ideals of the
left regular module, and the cokernel is the quotient by the actual range. -/
@[expose] public def HASpec.finitePresentationOverLeftCoherent : Prop :=
  ∀ (R : Type u) [Ring R],
    (∀ I : Ideal R, I.FG → Module.FinitePresentation R I) →
    (∀ (n : ℕ) (P : Submodule R (Fin n → R)), P.FG → Module.FinitePresentation R P) ∧
    (∀ (N : Type v) [AddCommGroup N] [Module R N] [Module.FinitePresentation R N]
      (P : Submodule R N), P.FG → Module.FinitePresentation R P) ∧
    (∀ (M : Type v) (N : Type w) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
      [AddCommGroup N] [Module R N] [Module.FinitePresentation R N] (f : M →ₗ[R] N),
      Module.FinitePresentation R (LinearMap.ker f) ∧
        Module.FinitePresentation R (N ⧸ LinearMap.range f))
