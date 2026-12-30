module

public import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# A criterion for a fully faithful left adjoint

Let `L` be left adjoint to `R : B ⟶ A`, and let `i : S ⟶ B` be a fully faithful map whose essential
image contains the values of `L`. Suppose that the restriction `i ≫ R` is fully faithful and
essentially surjective. Then `L` is fully faithful and has the same essential image as `i`.

All these conditions can be checked in the homotopy categories. There `L` factors through a left
adjoint of the equivalence `i ≫ R`. This left adjoint is also an equivalence.
-/

public section

open CategoryTheory SSet
open HigherToposTheory (IsQuasicategoryLeftAdjoint)

universe v₁ v₂ v₃ u₁ u₂ u₃ u

/-- Let `L` be left adjoint to `R`, and let `I` be a fully faithful functor whose essential image
contains the values of `L`. If `I ⋙ R` is an equivalence, then `L` is fully faithful and has the
same essential image as `I`. -/
theorem CategoryTheory.Adjunction.fullyFaithful_of_isEquivalence_comp {A : Type u₁} {B : Type u₂}
    {S : Type u₃} [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} S] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) (I : S ⥤ B) [I.Full] [I.Faithful] [(I ⋙ R).IsEquivalence]
    (hL : ∀ a, I.essImage (L.obj a)) :
    Nonempty L.FullyFaithful ∧ L.essImage = I.essImage := by
  let L' : A ⥤ S := I.essImage.lift L hL ⋙ I.toEssImage.inv
  let e : L' ⋙ I ≅ L := Functor.isoWhiskerLeft (I.essImage.lift L hL)
    (Functor.isoWhiskerLeft I.toEssImage.inv I.toEssImageCompι.symm ≪≫
      Functor.isoWhiskerRight I.toEssImage.asEquivalence.counitIso I.essImage.ι)
  let adj' : L' ⊣ I ⋙ R := adj.restrictFullyFaithful (.id A) (.ofFullyFaithful I)
    (L.leftUnitor ≪≫ e.symm) (I ⋙ R).rightUnitor.symm
  have : L'.IsEquivalence := adj'.isEquivalence_left_of_isEquivalence_right
  refine ⟨⟨((Functor.FullyFaithful.ofFullyFaithful L').comp (.ofFullyFaithful I)).ofIso e⟩, ?_⟩
  ext b
  exact ⟨fun ⟨a, ⟨i⟩⟩ ↦ I.essImage.prop_of_iso i (hL a),
    fun ⟨s, ⟨i⟩⟩ ↦ ⟨L'.objPreimage s, ⟨(e.app _).symm ≪≫ I.mapIso (L'.objObjPreimageIso s) ≪≫ i⟩⟩⟩

namespace HigherAlgebra.Quasicategory

/-- Let `L` be left adjoint to `R : B ⟶ A`, and let `i : S ⟶ B` be a fully faithful map whose
essential image contains the values of `L`. If `i ≫ R` is fully faithful and essentially surjective,
then `L` is fully faithful and has the same essential image as `i`. -/
theorem isFullyFaithful_and_essImage_eq_of_isQuasicategoryLeftAdjoint {A B S : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {L : A ⟶ B} {R : B ⟶ A}
    (h : IsQuasicategoryLeftAdjoint L R) {i : S ⟶ B}
    (hi : HigherToposTheory.SimplicialMap.IsFullyFaithful i)
    (hiR : HigherToposTheory.SimplicialMap.IsFullyFaithful (i ≫ R))
    (hs : HigherToposTheory.SimplicialMap.IsEssentiallySurjective (i ≫ R))
    (hL : ∀ x, (mapHomotopyCategory i).essImage ((mapHomotopyCategory L).obj x)) :
    HigherToposTheory.SimplicialMap.IsFullyFaithful L ∧
      (mapHomotopyCategory L).essImage = (mapHomotopyCategory i).essImage := by
  obtain ⟨adj⟩ := h.nonempty_adjunction
  obtain ⟨hi'⟩ := hi.ordinary
  have := hi'.full
  have := hi'.faithful
  have : (mapHomotopyCategory i ⋙ mapHomotopyCategory R).IsEquivalence :=
    (congrArg (fun F ↦ (Cat.Hom.toFunctor F).IsEquivalence) (hoFunctor.map_comp i R)).mp
      (hiR.isEquivalence_iff.2 hs)
  exact (adj.fullyFaithful_of_isEquivalence_comp _ hL).imp_left
    h.isFullyFaithful_iff_nonempty_fullyFaithful.2

end HigherAlgebra.Quasicategory
