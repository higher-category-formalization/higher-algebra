module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

universe u v

/-- Higher Algebra, Definition 7.1.4.1 (September 2017, p. 1220).

The degree `-1` component maps on an associative graded `R`-algebra form a
differential when they square to zero and satisfy the signed Leibniz rule.
They then give a unique differential on the total algebra preserving these
conditions. A graded algebra homomorphism commutes with the differential if
this holds on each homogeneous component. These maps contain the identities
and are closed under graded algebra homomorphism composition. -/
@[expose] public def HASpec.differentialGradedAlgebraCharacterization : Prop :=
  ∀ (R : Type u) [CommRing R],
    let Commutes {A B : Type v} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
        {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
        (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (f : GradedAlgHom R 𝒜 ℬ) : Prop :=
      f.toAlgHom.toLinearMap.comp dA = dB.comp f.toAlgHom.toLinearMap
    (∀ (A : Type v) [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
      (d : ∀ n : ℤ, 𝒜 n →ₗ[R] 𝒜 (n - 1)),
      ((∀ n, (d (n - 1)).comp (d n) = 0) ∧
        ∀ (m n : ℤ) (x : 𝒜 m) (y : 𝒜 n),
          (d (m + n) ⟨(x : A) * (y : A), SetLike.mul_mem_graded x.property y.property⟩ : A) =
            (d m x : A) * (y : A) + (m.negOnePow : ℤ) • ((x : A) * (d n y : A))) ↔
      ∃! total : A →ₗ[R] A,
        (∀ (n : ℤ) (x : 𝒜 n), total (x : A) = (d n x : A)) ∧
          total.comp total = 0 ∧
          ∀ (m n : ℤ) (x : 𝒜 m) (y : 𝒜 n),
            total ((x : A) * (y : A)) =
              total (x : A) * (y : A) + (m.negOnePow : ℤ) • ((x : A) * total (y : A))) ∧
    (∀ (A B : Type v) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (f : GradedAlgHom R 𝒜 ℬ),
      (∀ (n : ℤ) (x : 𝒜 n), f (dA (x : A)) = dB (f (x : A))) ↔ Commutes dA dB f) ∧
    (∀ (A : Type v) [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
      (d : A →ₗ[R] A), Commutes d d (GradedAlgHom.id R 𝒜)) ∧
    ∀ (A B C : Type v) [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
      (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) (𝒞 : ℤ → Submodule R C)
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
      (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (dC : C →ₗ[R] C)
      (f : GradedAlgHom R 𝒜 ℬ) (g : GradedAlgHom R ℬ 𝒞),
      Commutes dA dB f → Commutes dB dC g → Commutes dA dC (g.comp f)
