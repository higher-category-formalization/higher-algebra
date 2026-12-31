module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Chain complexes from maps to a shifted object

Let `T` and `L` be endofunctors of a category with an isomorphism `η : 𝟭 ≅ T ⋙ L`. We define the
powers of `T` for all integers, with powers of `L` for negative exponents. Let `A n` be objects with
maps `A n ⟶ T (A (n - 1))` such that every composite `A n ⟶ T (T (A (n - 2)))` is zero. If `T` and
`L` are full, the objects `A n` shifted by `-n` form a chain complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

/-- Objects `X n` with maps `d n : X n ⟶ X (n - 1)` with zero composites are a chain complex. -/
theorem exists_chainComplex {V : Type*} [Category* V] [HasZeroMorphisms V] (X : ℤ → V)
    (d : ∀ n, X n ⟶ X (n - 1)) (h : ∀ n, d n ≫ d (n - 1) = 0) :
    ∃ (K : ChainComplex V ℤ) (e : ∀ n, K.X n ≅ X n),
      ∀ n, K.d n (n - 1) ≫ (e (n - 1)).hom = (e n).hom ≫ d n := by
  refine ⟨{ X := X
            d i j := if h : i - 1 = j then d i ≫ eqToHom (by rw [h]) else 0
            shape i j hij := dite_eq_right fun h' => hij (by change j + 1 = i; omega)
            d_comp_d' i j k hij hjk := ?_ }, fun n => Iso.refl _, fun n => by simp⟩
  obtain rfl : i - 1 = j := by change j + 1 = i at hij; omega
  obtain rfl : i - 1 - 1 = k := by change k + 1 = i - 1 at hjk; omega
  simp [h]

variable {D : Type*} [Category* D] (T L : D ⥤ D)

/-- The powers of an endofunctor. -/
abbrev endofunctorPow (G : D ⥤ D) (n : ℕ) : D ⥤ D :=
  Nat.rec (motive := fun _ ↦ D ⥤ D) (𝟭 D) (fun _ H ↦ G ⋙ H) n

/-- The powers of `T` for all integers. For negative exponents these are powers of `L`. -/
abbrev endofunctorZPow (n : ℤ) : D ⥤ D :=
  match n with
  | .ofNat k => endofunctorPow T k
  | .negSucc k => endofunctorPow L (k + 1)

variable {T L} (η : 𝟭 D ≅ T ⋙ L)

/-- The comparison of the power `m + 1` with `T` followed by the power `m`. For `m < 0` it cancels
`T` with the first factor `L`. -/
abbrev endofunctorZPowSucc (m : ℤ) : T ⋙ endofunctorZPow T L m ⟶ endofunctorZPow T L (m + 1) :=
  match m with
  | .ofNat _ => 𝟙 _
  | .negSucc 0 => η.inv
  | .negSucc (k + 1) => Functor.whiskerRight η.inv (endofunctorPow L (k + 1))

private theorem full_endofunctorPow [T.Full] (n : ℕ) : (endofunctorPow T n).Full := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 D).Full
  | succ n ih => exact inferInstanceAs (T ⋙ endofunctorPow T n).Full

private theorem full_endofunctorZPow [T.Full] [L.Full] (n : ℤ) : (endofunctorZPow T L n).Full := by
  cases n with
  | ofNat k => exact full_endofunctorPow k
  | negSucc k => exact full_endofunctorPow (k + 1)

/-- Let `f : A ⟶ T B` and `g : B ⟶ T E` have zero composite in `T (T E)`. Then the composite of `f`
shifted by `m` with `g` shifted by `m + 1` is zero. -/
theorem map_comp_endofunctorZPowSucc_comp_map [HasZeroMorphisms D] [T.Full] [L.Full] {m m' : ℤ}
    (hm : m + 1 = m') {A B E : D} (f : A ⟶ T.obj B) (g : B ⟶ T.obj E) (h : f ≫ T.map g = 0)
    (e : (endofunctorZPow T L (m + 1)).obj B = (endofunctorZPow T L m').obj B) :
    ((endofunctorZPow T L m).map f ≫ (endofunctorZPowSucc η m).app B ≫ eqToHom e) ≫
      (endofunctorZPow T L m').map g = 0 := by
  subst hm
  have := full_endofunctorZPow (T := T) (L := L) m
  have n := (endofunctorZPowSucc η m).naturality g
  rw [eqToHom_refl, Category.comp_id, Category.assoc, ← n]
  change (endofunctorZPow T L m).map f ≫ (endofunctorZPow T L m).map (T.map g) ≫ _ = 0
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_zero, zero_comp]

end HigherAlgebra.Homology
