module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.Opposite

/-!
# Projective replacements of bounded below chain complexes

Let `A` be an abelian category with enough projective objects. We prove that every chain complex in
`A` that vanishes below a degree `a` has a quasi-isomorphism from a complex of projective objects
that also vanishes below `a`.

Mathlib has the dual statement for cochain complexes and injective objects. We apply it in the
opposite category.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]

/-- A chain complex that vanishes below `a` has a quasi-isomorphism from a complex of projective
objects that vanishes below `a`. -/
theorem exists_quasiIso_projective (K : ChainComplex A ℤ) (a : ℤ)
    (hK : ∀ n < a, IsZero (K.X n)) :
    ∃ (P : ChainComplex A ℤ) (f : P ⟶ K), (∀ n, Projective (P.X n)) ∧
      (∀ n < a, IsZero (P.X n)) ∧ QuasiIso f := by
  let K' : CochainComplex Aᵒᵖ ℤ := K.op
  have : K'.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => (hK n hn).op
  obtain ⟨L, i, hi, hL, hL'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K' a
  let P : ChainComplex A ℤ := HomologicalComplex.unop L
  let f : P ⟶ K := (HomologicalComplex.unopFunctor A (.up ℤ)).map i.op
  exact ⟨P, f, fun n => have := hL n; inferInstanceAs (Projective (L.X n).unop),
    fun n hn => (L.isZero_of_isStrictlyGE a n hn).unop,
    (HomologicalComplex.quasiIso_unopFunctor_map_iff i).2 hi⟩

end HigherAlgebra.Homology
