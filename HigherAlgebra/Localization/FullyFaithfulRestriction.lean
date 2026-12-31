module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter6.TruncationFiniteProducts

/-!
# Restriction of a localization along a fully faithful functor

Let `L` be a reflector of a quasicategory `C` onto the full subcategory on a class `B` of objects,
and let `i : E ⟶ C` be fully faithful. Suppose that `L` restricts to a functor `τ` from `E` to
itself. Then `τ` is a localization functor, and an object of `E` lies in its essential image if and
only if its image in `C` belongs to `B`.

For the proof, let `V` be the class of the objects of `E` whose image belongs to `B`. The functor
`τ` takes values in `V`, and it is a left adjoint of the inclusion of the full subcategory on `V`,
because `i` is fully faithful and the adjunction for `L` can be restricted.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
  {B : ObjectProperty C.HomotopyCategory} [B.IsClosedUnderIsomorphisms]

/-- Let `L` be a reflector onto the full subcategory on `B`, let `i` be fully faithful, and let `τ`
be a restriction of `L` along `i`. Then `τ` is a localization functor, and its essential image
consists of the objects whose image under `i` belongs to `B`. -/
theorem isLocalizationEndofunctor_of_comp_isFullyFaithful {i : E ⟶ C}
    (hi : SimplicialMap.IsFullyFaithful i) {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) {τ : E ⟶ E}
    (hτ : τ ≫ i = i ≫ L ≫ (fullSubcategory C B).ι) :
    IsLocalizationEndofunctor τ ∧ ∀ c : E _⦋0⦌, essentialImageProperty τ (HomotopyCategory.mk c) ↔
      B (HomotopyCategory.mk (i.app (op ⦋0⦌) c)) := by
  have := fullSubcategory_quasicategory B
  let V : ObjectProperty E.HomotopyCategory := B.inverseImage (mapHomotopyCategory i)
  have := fullSubcategory_quasicategory V
  have hB (x : (fullSubcategory C B : SSet.{u}) _⦋0⦌) : B (HomotopyCategory.mk x.1) :=
    (mem_fullSubcategory_obj_zero B _).1 x.2
  have hr : Subcomplex.range τ ≤ fullSubcategory E V :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ (congrArg (fun k ↦ B (HomotopyCategory.mk
      (k.app (op ⦋0⦌) x))) hτ).mpr (hB (L.app (op ⦋0⦌) (i.app (op ⦋0⦌) x)))
  have hj : Subcomplex.range ((fullSubcategory E V).ι ≫ i) ≤ fullSubcategory C B :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ (mem_fullSubcategory_obj_zero V _).1 x.2
  have hj' : Subcomplex.lift _ hj ≫ (fullSubcategory C B).ι = (fullSubcategory E V).ι ≫ i :=
    Subcomplex.lift_ι _ _
  have hL' : IsQuasicategoryLeftAdjoint (Subcomplex.lift τ hr) (fullSubcategory E V).ι := by
    refine isQuasicategoryLeftAdjoint_of_fullyFaithful (j := Subcomplex.lift _ hj) hi
      (isFullyFaithful_restrict_fullSubcategories hi hj') hL ?_ (hj' ▸ .refl _)
    have : i ≫ L = Subcomplex.lift τ hr ≫ Subcomplex.lift _ hj := by
      rw [← cancel_mono (fullSubcategory C B).ι, Category.assoc, Category.assoc, hj', ← hτ]
      rfl
    exact this ▸ .refl _
  have h : Subcomplex.lift τ hr ≫ (fullSubcategory E V).ι = τ := Subcomplex.lift_ι _ _
  refine ⟨h ▸ isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL', fun c ↦ ?_⟩
  have h' := essentialImageProperty_of_leftAdjoint_fullSubcategory hL'
  rw [h] at h'
  rw [h']
  rfl

end HigherAlgebra.Localization
