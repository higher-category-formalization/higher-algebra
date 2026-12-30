module

public import HigherAlgebra.Quasicategories.NerveHomotopyCategory
public import HigherAlgebra.Stable.HeartFunctors
public import HigherAlgebra.Stable.Pretriangulated
import HigherAlgebra.Stable.HeartExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion

/-!
# The functor to the heart is homological

Let `C` be a stable quasicategory with a t-structure whose heart is equivalent to the nerve of an
abelian category `A`. The functor `π₀` from `C` to the heart gives a functor from the homotopy
category of `C` to `A`. We show that this is a homological functor for the triangulated structure
that comes from the cofiber sequences. The shift on the homotopy category and its comparison with
the suspension functor are arbitrary.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open HigherToposTheory HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- The conditions of a double truncation for a t-structure can be stated with the classes
`shift P 0` and `shift Q 0`. -/
theorem IsTStructure.isDoubleTruncation_of_shift_zero (hC : IsStable C) (h : IsTStructure P Q)
    {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}
    {L : C ⟶ (fullSubcategory C (shift Q 0) : SSet.{u})}
    {R : C ⟶ (fullSubcategory C (shift P 0) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C (shift Q 0)).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C (shift P 0)).ι R)
    (hπ : π₀ ≫ (fullSubcategory C (P ⊓ Q)).ι =
      (R ≫ (fullSubcategory C (shift P 0)).ι) ≫ L ≫ (fullSubcategory C (shift Q 0)).ι) :
    IsDoubleTruncation P Q π₀ := by
  have key : ∀ {P₀ Q₀ : ObjectProperty C.HomotopyCategory}, P₀ = P → Q₀ = Q →
      ∀ {L : C ⟶ (fullSubcategory C Q₀ : SSet.{u})}
        {R : C ⟶ (fullSubcategory C P₀ : SSet.{u})},
        IsQuasicategoryLeftAdjoint L (fullSubcategory C Q₀).ι →
          IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι R →
            π₀ ≫ (fullSubcategory C (P ⊓ Q)).ι =
              (R ≫ (fullSubcategory C P₀).ι) ≫ L ≫ (fullSubcategory C Q₀).ι →
                IsDoubleTruncation P Q π₀ := by
    rintro _ _ rfl rfl L R hL hR hπ
    exact ⟨L, R, hL, hR, hπ⟩
  exact key (shift_zero hC h.1) (shift_zero hC h.2.1) hL hR hπ

end

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}

/-- The functor from the homotopy category to `A` given by a functor `π₀` to the heart and a functor
`e` from the heart to the nerve of `A`. -/
noncomputable abbrev heartFunctor (π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v}))
    (e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A) : C.HomotopyCategory ⥤ A :=
  mapHomotopyCategory (π₀ ≫ e) ⋙ nerveHomotopyCategoryFunctor A

variable [Abelian A] [HasShift C.HomotopyCategory ℤ]

/-- **The functor to the heart is homological.** Let `C` be a stable quasicategory with a
t-structure whose heart is equivalent to the nerve of an abelian category `A` by `e`. The functor
from the homotopy category to `A` given by `π₀` and `e` is homological for every triangulated
structure whose triangles are the cofiber sequences. -/
theorem IsDoubleTruncation.isHomological_heartFunctor [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory] (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)} (H : IsSuspensionTriangulation σ ι) :
    (heartFunctor π₀ e).IsHomological :=
  have : (mapHomotopyCategory e).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  H.isHomological hC _ fun hfg ↦
    hπ.exact hC h (mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A) hfg

/-- For every isomorphism `ι` from the shift by one to the suspension functor, the homotopy category
is a triangulated category whose triangles are the cofiber sequences, and the functor to `A` given
by `π₀` and `e` is homological. -/
theorem IsDoubleTruncation.exists_isHomological (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) :
    ∃ (_ : Preadditive C.HomotopyCategory) (_ : HasZeroObject C.HomotopyCategory)
      (_ : ∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive)
      (_ : Pretriangulated C.HomotopyCategory),
      IsTriangulated C.HomotopyCategory ∧ IsSuspensionTriangulation σ ι ∧
        (heartFunctor π₀ e).IsHomological := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  obtain ⟨_, _, ht, H⟩ := hC.exists_isSuspensionTriangulation hσ ι
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, ht, H,
    hπ.isHomological_heartFunctor hC h he H⟩

end HigherAlgebra.Stable
