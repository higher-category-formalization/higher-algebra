module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Equivalence

/-!
# Objects that are unique up to a unique isomorphism

Let `R` be a functor that is isomorphic to an equivalence followed by a fully faithful functor `W`.
Then every object in the essential image of `W` is isomorphic to a value of `R`, and the object
with this value is unique up to a unique isomorphism.
-/

public section

open CategoryTheory

namespace HigherAlgebra

/-- Let `R` be isomorphic to the composite of an equivalence `T` and a fully faithful functor `W`,
and let `y` be isomorphic to an object in the image of `W`. Then `y` is isomorphic to a value `R F`,
and `F` is unique up to a unique isomorphism which is compatible with the isomorphism to `y`. -/
theorem existsUnique_iso_of_iso_comp {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    {R : X ⥤ Z} {T : X ⥤ Y} {W : Y ⥤ Z} [T.IsEquivalence] [W.Full] [W.Faithful] (i : R ≅ T ⋙ W)
    {b : Y} {y : Z} (e : W.obj b ≅ y) :
    (∃ F, Nonempty (R.obj F ≅ y)) ∧ ∀ F F' (α : R.obj F ≅ y) (α' : R.obj F' ≅ y),
      ∃! β : F ≅ F', R.map β.hom ≫ α'.hom = α.hom := by
  have : R.Full := Functor.Full.of_iso i.symm
  have : R.Faithful := Functor.Faithful.of_iso i.symm
  refine ⟨⟨T.objPreimage b, ⟨i.app _ ≪≫ W.mapIso (T.objObjPreimageIso b) ≪≫ e⟩⟩,
    fun F F' α α' ↦ ⟨R.preimageIso (α ≪≫ α'.symm), by simp, fun β hβ ↦ ?_⟩⟩
  ext
  apply R.map_injective
  rw [← cancel_mono α'.hom]
  simpa using hβ

end HigherAlgebra
