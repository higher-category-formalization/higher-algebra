module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.IntChainComplex
import HigherAlgebra.Homology.ProjectiveReplacement
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology

/-!
# Projective covers of the upper part of a chain complex

Let `K` be a chain complex in an abelian category with enough projective objects and let `n` be an
integer. We prove that there is a complex `P` of projective objects that vanishes below degree `n`,
with a map to `K` that is an isomorphism on homology in the degrees from `n` on.

The complex `P` is a projective replacement of the subcomplex of `K` that agrees with `K` above
degree `n`, consists of the cycles in degree `n` and vanishes below degree `n`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A] [Abelian A] [EnoughProjectives A]

/-- Every chain complex `K` receives a map from a complex of projective objects that vanishes below
degree `n`, such that the map is an isomorphism on homology in the degrees from `n` on. -/
theorem exists_projective_isIso_homologyMap (K : ChainComplex A ℤ) (n : ℤ) :
    ∃ (P : ChainComplex A ℤ) (f : P ⟶ K), (∀ k, Projective (P.X k)) ∧
      (∀ k < n, IsZero (P.X k)) ∧ ∀ k ≥ n, IsIso (homologyMap f k) := by
  let e := embeddingDownIntGE n
  have hK : ∀ k < n, IsZero ((K.truncLE e).X k) := by
    have h : strictlySupported e A (K.truncLE e) := inferInstance
    rwa [strictlySupported_embeddingDownIntGE] at h
  obtain ⟨P, f, hP, hP', _⟩ := exists_quasiIso_projective (K.truncLE e) n hK
  refine ⟨P, f ≫ K.ιTruncLE e, hP, hP', fun k hk => ?_⟩
  have h₁ := (quasiIsoAt_iff_isIso_homologyMap f k).1 inferInstance
  have h₂ := (quasiIsoAt_iff_isIso_homologyMap (K.ιTruncLE e) k).1
    (K.quasiIsoAt_ιTruncLE e (j := (k - n).toNat) (by simp [e]; lia))
  rw [homologyMap_comp]
  infer_instance

end HigherAlgebra.Homology
