module

public import HigherAlgebra.Stable.HomotopyObjectFunctors

/-!
# Shifts and homotopy objects

The shift functors of a stable quasicategory are categorical equivalences. For a t-structure whose
heart maps to the nerve of a category `A`, we compare the homotopy object functors with values in
`A` with the shifts. The `q`th homotopy object of the shift of `x` by `k` is the homotopy object of
`x` in degree `q - k`. The functor `π q` with values in `A` is the composite of a homotopy object
functor with values in the heart and the functor from the heart to `A`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

/-- The shift functors of a stable quasicategory are categorical equivalences. -/
theorem IsStable.categoricalEquivalences_shiftFunctor {C : SSet.{u}} [C.Quasicategory]
    (hC : IsStable C) {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ) (n : ℤ) :
    SSet.categoricalEquivalences (shiftFunctor σ τ n) := by
  have h₀ : shiftFunctor σ τ 0 = 𝟙 C := rfl
  have h₁ := hC.areHomotopic_shiftFunctor_add hσ hτ n (-n)
  have h₂ := hC.areHomotopic_shiftFunctor_add hσ hτ (-n) n
  rw [add_neg_cancel, h₀] at h₁
  rw [neg_add_cancel, h₀] at h₂
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂⟩

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A} [HasShift C.HomotopyCategory ℤ]

/-- The homotopy objects of a shift. -/
theorem IsStable.nonempty_shiftFunctor_comp_homotopyObjectFunctor_iso (hC : IsStable C)
    (hσ : IsSuspensionSection σ)
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} (hτ : IsLoopSection τ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) (k q q' : ℤ) (hq : q' = q - k) :
    Nonempty (mapHomotopyCategory (shiftFunctor σ τ k) ⋙ homotopyObjectFunctor π₀ e q ≅
      homotopyObjectFunctor π₀ e q') := by
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι k
  exact ⟨Functor.isoWhiskerRight i.symm _ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CategoryTheory.shiftFunctorAdd' C.HomotopyCategory k (-q) (-q')
      (by omega)).symm _⟩

/-- The functor `π n` with values in `A` is the composite of an `n`th homotopy object functor with
values in the heart and the functor from the heart to `A`. -/
theorem IsDoubleTruncation.exists_isHomotopyObjectFunctor_iso (hC : IsStable C)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) (n : ℤ) :
    ∃ π, IsHomotopyObjectFunctor P Q n π ∧ Nonempty (homotopyObjectFunctor π₀ e n ≅
      mapHomotopyCategory π ⋙ mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  refine ⟨_, ⟨σ, τ, π₀, hσ, hτ, hπ, rfl⟩, ⟨Functor.isoWhiskerRight i _ ≪≫ eqToIso ?_⟩⟩
  have h₁ : mapHomotopyCategory (shiftFunctor σ τ (-n) ≫ π₀) =
      mapHomotopyCategory (shiftFunctor σ τ (-n)) ⋙ mapHomotopyCategory π₀ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  have h₂ : mapHomotopyCategory (π₀ ≫ e) = mapHomotopyCategory π₀ ⋙ mapHomotopyCategory e :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  rw [h₁, heartFunctor, h₂]
  rfl

end HigherAlgebra.Stable
