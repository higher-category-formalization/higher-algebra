module

public import HASpec.Ch01.S04.S02.I020
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Spectra
open HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

/-- Higher Algebra, Notation 1.4.2.20 (p. 146). Zero-spheres and suspension
sections exist in pointed finite spaces, spectrum objects in a quasicategory
with finite limits admit suspension and loop sections, the shifted evaluation
functors `Ω∞−n` are independent of choices up to homotopy, and for natural `n`
they agree with evaluation at the `n`-fold suspension of the zero-sphere. -/
public theorem HABook.shiftedSpectrumEvaluation : HASpec.shiftedSpectrumEvaluation.{u} := by
  have toSusp {X : SSet.{u + 1}}
      {s : X ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj X}
      (hs : IsSuspensionSection s) :
      s ≫ evalAtVertex (squareShapeVertex 0 0) X = 𝟙 X ∧
        ∀ x : X _⦋0⦌,
          let q := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) X).symm
            (s.app (op ⦋0⦌) x)
          (LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧
            IsPushoutSquare q := by
    obtain ⟨h₀, h₁⟩ := isSuspensionSection_iff.mp hs
    exact ⟨h₀, fun x => ⟨⟨(h₁ x).1, (h₁ x).2.1⟩, (h₁ x).2.2⟩⟩
  have ofSusp {X : SSet.{u + 1}}
      {s : X ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj X}
      (hs : s ≫ evalAtVertex (squareShapeVertex 0 0) X = 𝟙 X ∧
        ∀ x : X _⦋0⦌,
          let q := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) X).symm
            (s.app (op ⦋0⦌) x)
          (LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧
            IsPushoutSquare q) : IsSuspensionSection s :=
    isSuspensionSection_iff.mpr ⟨hs.1, fun x => ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩
  have toLoop {X : SSet.{u + 1}}
      {t : X ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj X}
      (ht : IsLoopSection t) :
      t ≫ evalAtVertex (squareShapeVertex 1 1) X = 𝟙 X ∧
        ∀ x : X _⦋0⦌,
          let q := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) X).symm
            (t.app (op ⦋0⦌) x)
          (LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧
            IsPullbackSquare q := by
    obtain ⟨h₀, h₁⟩ := isLoopSection_iff.mp ht
    exact ⟨h₀, fun x => ⟨⟨(h₁ x).1, (h₁ x).2.1⟩, (h₁ x).2.2⟩⟩
  have ofLoop {X : SSet.{u + 1}}
      {t : X ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj X}
      (ht : t ≫ evalAtVertex (squareShapeVertex 1 1) X = 𝟙 X ∧
        ∀ x : X _⦋0⦌,
          let q := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) X).symm
            (t.app (op ⦋0⦌) x)
          (LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            LeanFormalizations.Quasicategories.IsZero X
              (q.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧
            IsPullbackSquare q) : IsLoopSection t :=
    isLoopSection_iff.mpr ⟨ht.1, fun x => ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩
  refine ⟨nonempty_zeroSphere, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_isSuspensionSection_pointedFiniteSpaces
    exact ⟨a, toSusp ha⟩
  · intro C _ lim
    have ht : ∃ t, IsFinal C t :=
      exists_isFinal_of_admitsFiniteColimits_op
        ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).mpr lim)
    have hp : AdmitsPullbacks C := fun p => lim _ p
    refine ⟨?_, ?_⟩
    · obtain ⟨s, t, hs, htLoop⟩ := exists_sections_spectrumObjects C ht hp
      exact ⟨s, t, toSusp hs, toLoop htLoop⟩
    · intro z s t hs htLoop
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change shiftFunctor s t 0 ≫ omegaInfinity C z = omegaInfinity C z
        rw [shiftFunctor, functorZPow_zero, Category.id_comp]
      · intro z' s' t' hs' htLoop' n
        exact areHomotopic_shiftedOmegaInfinity C ht hp z z'
          (ofSusp hs) (ofSusp hs') (ofLoop htLoop) (ofLoop htLoop') n
      · intro a ha n x hx
        exact areHomotopic_shiftedOmegaInfinity_evalAtVertex C ht hp z
          (ofSusp hs) (ofLoop htLoop) (ofSusp ha) n x hx
