module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HigherAlgebra.Additive.PreadditiveOfGroups
import HigherAlgebra.Pointed.SuspensionCoproducts
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# The additive structure given by suspension

Let `C` be a pointed quasicategory in which every arrow has a cofiber. If the suspension functor is
full and essentially surjective on the homotopy category, for example if it is an equivalence, then
the homotopy category is additive. Every object is isomorphic to a suspension, and every morphism
between two suspensions is a suspension. So the groups of morphisms from suspensions are compatible
with composition on both sides, and coproducts with suspensions exist.

In every additive structure on the homotopy category, the sum of morphisms from a suspension is the
composition of loops, and the transpose of a zero square is classified by the negative morphism.
These two statements are not needed for the additive structure itself. They are meant for the
triangulated structure, where the sign appears in the rotation of a triangle.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Additive HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero IsPointed IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- A zero object of a quasicategory is a zero object of the homotopy category. -/
theorem isZero_homotopyCategory {z : C _⦋0⦌} (hz : IsZero C z) :
    CategoryTheory.Limits.IsZero (SSet.HomotopyCategory.mk z) := by
  obtain ⟨a⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  obtain ⟨b⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  exact ⟨fun Y => ⟨⟨⟨a.to Y⟩, fun _ => a.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨b.from Y⟩, fun _ => b.hom_ext _ _⟩⟩⟩

/-- Let `C` be a pointed quasicategory in which every arrow has a cofiber. If a suspension functor
is full and essentially surjective on the homotopy category, then the homotopy category has finite
products and a preadditive structure. -/
theorem IsSuspensionSection.hasFiniteProducts_and_nonempty_preadditive (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    [(SSet.mapHomotopyCategory (suspension σ)).Full]
    [(SSet.mapHomotopyCategory (suspension σ)).EssSurj] :
    HasFiniteProducts C.HomotopyCategory ∧ Nonempty (Preadditive C.HomotopyCategory) := by
  let F := SSet.mapHomotopyCategory (suspension σ)
  let S (x : C _⦋0⦌) : C.HomotopyCategory := SSet.HomotopyCategory.mk ((suspension σ).app _ x)
  have hS (Y : C.HomotopyCategory) : ∃ x, Nonempty (S x ≅ Y) :=
    ⟨SSet.HomotopyCategory.objEquiv (F.objPreimage Y), ⟨F.objObjPreimageIso Y⟩⟩
  let (x : C _⦋0⦌) (Y : C.HomotopyCategory) : Group (S x ⟶ Y) :=
    (hσ.isSuspensionSquare x).group (SSet.HomotopyCategory.objEquiv Y)
  obtain ⟨hP⟩ : Nonempty (Preadditive C.HomotopyCategory) := by
    refine nonempty_preadditive_of_groups S hS
      (fun f g h => (hσ.isSuspensionSquare _).mul_comp f g h) fun {x y Y} f g h => ?_
    obtain ⟨φ, rfl⟩ := F.map_surjective (X := SSet.HomotopyCategory.mk x)
      (Y := SSet.HomotopyCategory.mk y) f
    exact (hσ.isSuspensionSquare y).comp_mul (hσ.isSuspensionSquare x) (hσ.hasSquareMap φ) g h
  have : HasBinaryCoproducts C.HomotopyCategory :=
    hasBinaryCoproducts_of_suspensions h fun Y => by
      obtain ⟨x, hx⟩ := hS (.mk Y)
      have hq := hσ.isSuspensionSquare x
      obtain ⟨ρ, hρ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective (σ.app _ x)
      rw [← hρ] at hq
      obtain ⟨⟨-, h₁₁, h₁₀, h₀₁⟩, hp⟩ := hq
      rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₁₁ h₁₀ h₀₁
      rw [Equiv.symm_apply_apply] at hp
      exact ⟨ρ, hp, h₁₀, h₀₁, h₁₁ ▸ hx⟩
  obtain ⟨z, hz⟩ := hC
  have : HasInitial C.HomotopyCategory := (isZero_homotopyCategory hz).isInitial.hasInitial
  have := hasFiniteCoproducts_of_has_binary_and_initial (C := C.HomotopyCategory)
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := C.HomotopyCategory)
  exact ⟨inferInstance, ⟨hP⟩⟩

namespace IsSuspensionSquare

variable {X S Y : C _⦋0⦌} {s q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

/-- In every preadditive structure with binary biproducts, the composition of loops is the sum of
morphisms from a suspension. -/
theorem mul_eq_add [Preadditive C.HomotopyCategory] [HasBinaryBiproducts C.HomotopyCategory]
    (hs : IsSuspensionSquare X S s)
    (θ θ' : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    (hs.group Y).mul θ θ' = θ + θ' := by
  let (Y : C.HomotopyCategory) : Group (SSet.HomotopyCategory.mk S ⟶ Y) :=
    hs.group (SSet.HomotopyCategory.objEquiv Y)
  exact mul_eq_add_of_comp (S := SSet.HomotopyCategory.mk S) (fun f g h => hs.mul_comp f g h) θ θ'

/-- If `θ` classifies the zero square `q`, then `-θ` classifies the transposed square. -/
theorem hasSquareMap_swap_neg [Preadditive C.HomotopyCategory]
    [HasBinaryBiproducts C.HomotopyCategory] (hs : IsSuspensionSquare X S s)
    (hq : IsZeroSquare X Y q) {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y}
    (h : HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ) :
    HasSquareMap s (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ q)
      (𝟙 (SSet.HomotopyCategory.mk X)) (-θ) := by
  let := hs.group Y
  have h₁ : (1 : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) = 0 :=
    add_eq_left.1 ((hs.mul_eq_add 1 1).symm.trans (one_mul 1))
  rw [neg_eq_of_add_eq_zero_right ((hs.mul_eq_add θ θ⁻¹).symm.trans ((mul_inv_cancel θ).trans h₁))]
  exact hs.hasSquareMap_swap hq h

end IsSuspensionSquare

end HigherAlgebra.Pointed
