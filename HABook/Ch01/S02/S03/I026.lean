module

public import HASpec.Ch01.S02.S03.I026
import HigherAlgebra.DoldKan.AlexanderWhitney.Monoidal

/-!
# Proof of Higher Algebra, Example 1.2.3.26

The monoidal structure on complexes is that of Mathlib. The oplax monoidal structures and the lax
monoidal structure are constructed in `HigherAlgebra.DoldKan.AlexanderWhitney.Monoidal`. The lax
monoidal structure uses one chosen quasi-inverse of the Dold–Kan construction, and its formulas hold
for every quasi-inverse.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherAlgebra HigherAlgebra.DoldKan ChainComplex
open HigherToposTheory.ChainComplexMappingComposition (seg)

universe v u

/-- Higher Algebra, Example 1.2.3.26. -/
theorem HABook.alexanderWhitneyMonoidal : HASpec.alexanderWhitneyMonoidal.{v, u} := by
  intro A _ _ _ _ _ hL hR _ C DK front back
  have : HasZeroObject A := hasZeroObject_of_hasFiniteBiproducts A
  have : MonoidalPreadditive A := monoidalPreadditive_of_preservesFiniteProducts hL hR
  have : DK.IsEquivalence := isEquivalence_Γ₀
  let t := tensorTotalData A
  let e₀ : DK.inv ⋙ DK ≅ 𝟭 (SimplicialObject A) := DK.asEquivalence.counitIso
  refine ⟨inferInstance, t.ι, tensorUnitXIso A, fun K L m => ⟨t.isColimit K L m⟩, ?_,
    fun f g => t.ι_map f g, isZero_tensorUnit_X_succ A, ?_, ι_leftUnitor_hom_f,
    ι_rightUnitor_hom_f, chainsOplaxMonoidal A, gammaLaxMonoidal e₀, ?_, chainsUnitHom_f_zero A,
    fun N e => ⟨Normalization.projection e, Normalization.compIso e,
      normalizedChainsOplaxMonoidal e, Normalization.ofQuasiInverse_r_f e,
      projection_comp_normalizedTensorAlexanderWhitney e,
      projection_comp_normalizedChainsUnitHom e, Normalization.map_compIso_hom_app e,
      gammaLaxMonoidal_μ e₀ e, gammaLaxMonoidal_ε e₀ e⟩⟩
  · intro K L p q m h
    rw [← map₂_tensor_id_right, ← map₂_tensor_id_left]
    exact t.ι_d K L p q m h
  · intro K L M p q r a b m h₁ h₂ h₃ h₄
    rw [← map₂_tensor_id_right, ← map₂_tensor_id_left]
    exact isAssociator_tensor K L M p q r a b m h₁ h₂ h₃ h₄
  · intro X Y m
    have hf (p q : ℕ) (h : p + q = m) : seg 0 p (by omega) = front p q m h :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext (Nat.zero_add _)))
    refine (tensorAlexanderWhitney_f X Y m).trans (Finset.sum_congr rfl fun x _ => ?_)
    exact congrArg (fun φ => (X.map φ.op ⊗ₘ _) ≫ _) (hf _ x.1.2 (Finset.mem_antidiagonal.1 x.2))
