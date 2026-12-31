module

public import HigherAlgebra.Homology.StrictSupport

/-!
# Chain complexes in degrees `≥ 0`

Chain complexes indexed by the integers whose terms in negative degrees are zero objects are the
same as chain complexes indexed by the natural numbers. We define the property `nonnegative` and the
functor `restrictNat`, which forgets the terms in negative degrees, and we show that `restrictNat`
is an equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Homology

variable (A : Type u) [Category.{v} A]

section

variable [HasZeroMorphisms A]

/-- The chain complexes whose terms in negative degrees are zero objects. -/
def nonnegative : ObjectProperty (ChainComplex A ℤ) := fun M => ∀ n < 0, IsZero (M.X n)

/-- The functor that forgets the terms in negative degrees. -/
def restrictNat : (nonnegative A).FullSubcategory ⥤ ChainComplex A ℕ where
  obj M :=
    { X := fun n => M.obj.X n
      d := fun i j => M.obj.d i j
      shape := fun i j h => M.obj.shape _ _ fun h' => h (by
        simp only [ComplexShape.down_Rel] at h' ⊢; lia)
      d_comp_d' := fun i j k _ _ => M.obj.d_comp_d _ _ _ }
  map f := { f := fun n => f.hom.f n, comm' := fun i j _ => f.hom.comm _ _ }

/-- The inclusion of the natural numbers into the integers as an embedding of complex shapes. -/
private def embeddingNat : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  .mk' _ _ (fun n => (n : ℤ)) (fun _ _ h => Int.ofNat.inj h) fun i j => by
    simp only [ComplexShape.down_Rel]; lia

private instance : embeddingNat.IsRelIff :=
  ComplexShape.Embedding.instIsRelIffMk' _ _ _ _ _

/-- Forgetting the terms in negative degrees is an equivalence. -/
theorem isEquivalence_restrictNat [HasZeroObject A] : (restrictNat A).IsEquivalence := by
  have h : strictlySupported embeddingNat A = nonnegative A := by
    ext K
    refine ⟨fun h n hn => h.isZero n fun i hi => ?_, fun h => ⟨fun n hn => h n ?_⟩⟩
    · change (i : ℤ) = n at hi; lia
    · by_contra h'
      exact hn n.toNat (Int.toNat_of_nonneg (not_lt.1 h'))
  change ((nonnegative A).ι ⋙ embeddingNat.restrictionFunctor A).IsEquivalence
  rw [← h]
  exact isEquivalence_restrictionFunctor embeddingNat A

end

end HigherAlgebra.Homology
