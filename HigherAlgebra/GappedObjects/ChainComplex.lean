module

public import HigherAlgebra.GappedObjects.BoundaryMaps
public import HigherAlgebra.Homology.ShiftedDifferentials
public import HigherAlgebra.Stable.ShiftFunctors

/-!
# The chain complex of a gapped object

Let `F` be a gapped object indexed by the integers in a stable quasicategory. The boundary maps
from `F (n - 1, n)` to the suspension of `F (n - 2, n - 1)` have zero composites. So the objects
`F (n - 1, n)` shifted by `-n` form a chain complex in the homotopy category.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

variable {C : SSet.{u}} [C.Quasicategory] {F : nerve (OrderedPairs (ULift.{u} ℤ)) ⟶ C}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The value `F (i, j)` in the homotopy category. -/
abbrev intValue (F : nerve (OrderedPairs (ULift.{u} ℤ)) ⟶ C) (i j : ℤ) (h : i ≤ j) :
    C.HomotopyCategory :=
  mk (F.app _ (OrderedPairs.vertex (i := (⟨i⟩ : ULift.{u} ℤ)) (j := ⟨j⟩) h))

/-- Let `T` be the suspension on the homotopy category and let `L` be a full functor with an
isomorphism `η : 𝟭 ≅ T ⋙ L`. The boundary maps `δ n` of a gapped object `F`, shifted by `-n`, are
the differentials of a chain complex with the objects `F (n - 1, n)` shifted by `-n`. -/
theorem IsGapped.exists_chainComplex [Limits.HasZeroMorphisms C.HomotopyCategory] (hF : IsGapped F)
    (hσ : IsSuspensionSection σ) [(mapHomotopyCategory (suspension σ)).IsEquivalence]
    {L : C.HomotopyCategory ⥤ C.HomotopyCategory} [L.Full]
    (η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension σ) ⋙ L)
    (δ : ∀ n : ℤ, intValue F (n - 1) n (sub_one_lt n).le ⟶
      (mapHomotopyCategory (suspension σ)).obj (intValue F (n - 1 - 1) (n - 1) (sub_one_lt _).le))
    (hδ : ∀ n : ℤ, IsBoundary σ F _ _ (δ n)) :
    let S (n : ℤ) := endofunctorZPow (mapHomotopyCategory (suspension σ)) L n
    let X (n : ℤ) := (S (-n)).obj (intValue F (n - 1) n (sub_one_lt n).le)
    let d (n : ℤ) : X n ⟶ X (n - 1) := (S (-n)).map (δ n) ≫ (endofunctorZPowSucc η (-n)).app _ ≫
      eqToHom (show (S (-n + 1)).obj _ = (S (-(n - 1))).obj _ by rw [neg_sub, neg_add_eq_sub])
    (∀ n, d n ≫ d (n - 1) = 0) ∧ ∃ (K : ChainComplex C.HomotopyCategory ℤ) (e : ∀ n, K.X n ≅ X n),
      ∀ n, K.d n (n - 1) ≫ (e (n - 1)).hom = (e n).hom ≫ d n := by
  intro S X d
  have h (n) : d n ≫ d (n - 1) = 0 := by
    have := map_comp_endofunctorZPowSucc_comp_map η (m := -n) (m' := -(n - 1)) (by ring) (δ n)
      (δ (n - 1)) (hF.comp_map_eq_zero hσ (hδ n) (hδ (n - 1)))
      (by rw [neg_sub, neg_add_eq_sub])
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) this).trans Limits.zero_comp)
  exact ⟨h, Homology.exists_chainComplex X d h⟩

end HigherAlgebra.GappedObjects
