module

public import HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# The homotopy category of a full subcategory

Let `P` be a property of the objects of the homotopy category of a quasicategory `C`. We describe
the functor from the homotopy category of the full subcategory on `P` to that of `C`. It is fully
faithful, and its values are the objects with the property `P`. We also show that a map to `C` with
values in `P` lifts to the full subcategory.

Two general statements come first: the functor of a composite is the composite of the functors, and
a functor on a homotopy category is determined by its values on the classes of the edges.
-/

public section

open CategoryTheory MonoidalClosed Opposite HigherToposTheory
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K C D E : SSet.{u}}

/-- The functor on homotopy categories of a composite is the composite of the functors. -/
theorem mapHomotopyCategory_comp_eq_comp (f : C ⟶ D) (g : D ⟶ E) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

/-- Two functors on a homotopy category agree if they agree on the arrows given by edges. -/
theorem homotopyCategory_functor_ext {X : SSet} {B : Type*} [Category* B]
    {F G : X.HomotopyCategory ⥤ B} (h : ∀ (x y : X _⦋0⦌) (t : SSet.Edge x y),
      Arrow.mk (F.map (homMk t)) = Arrow.mk (G.map (homMk t))) : F = G :=
  SSet.Truncated.HomotopyCategory.functor_ext (V := (SSet.truncation 2).obj X)
    (fun x ↦ congrArg Comma.left (h x x (.id x)))
      fun x y t ↦ ((Arrow.mk_eq_mk_iff _ _).1 (h x y (.ofTruncated t))).2.2

/-- Every object of the homotopy category of a functor quasicategory is given by a map. -/
theorem exists_functorHomotopyObj_eq (X : ((ihom K).obj C).HomotopyCategory) :
    ∃ f : K ⟶ C, functorHomotopyObj f = X := by
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact ⟨(SSet.functionSpaceVertexEquiv K C).symm x,
      congrArg mk (Equiv.apply_symm_apply _ _)⟩

/-- The objects of the full subcategory on `P` have the property `P`. -/
theorem mapHomotopyCategory_fullSubcategory_ι_obj_mem {P : ObjectProperty C.HomotopyCategory}
    (X : (fullSubcategory C P : SSet.{u}).HomotopyCategory) :
    P ((mapHomotopyCategory (fullSubcategory C P).ι).obj X) := by
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact (mem_fullSubcategory_obj_zero _ _).1 x.2

/-- Every object with the property `P` comes from the full subcategory on `P`. -/
theorem exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
    {P : ObjectProperty C.HomotopyCategory} {X : C.HomotopyCategory} (hX : P X) :
    ∃ Y : (fullSubcategory C P : SSet.{u}).HomotopyCategory,
      (mapHomotopyCategory (fullSubcategory C P).ι).obj Y = X := by
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact ⟨mk ⟨x, (mem_fullSubcategory_obj_zero _ x).2 hX⟩, rfl⟩

/-- A map whose values have the property `P` lifts to the full subcategory on `P`. -/
theorem exists_comp_fullSubcategory_ι_eq {P : ObjectProperty C.HomotopyCategory} (f : K ⟶ C)
    (h : ∀ X, P ((mapHomotopyCategory f).obj X)) :
    ∃ g : K ⟶ (fullSubcategory C P : SSet.{u}), g ≫ (fullSubcategory C P).ι = f :=
  ⟨SSet.Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ _ fun x ↦ h (mk x)),
    SSet.Subcomplex.lift_ι _ _⟩

variable [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)

/-- The functor from the homotopy category of a full subcategory is full. -/
instance full_mapHomotopyCategory_fullSubcategory_ι :
    (mapHomotopyCategory (fullSubcategory C P).ι).Full := by
  obtain ⟨h⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  exact h.full

/-- The functor from the homotopy category of a full subcategory is faithful. -/
instance faithful_mapHomotopyCategory_fullSubcategory_ι :
    (mapHomotopyCategory (fullSubcategory C P).ι).Faithful := by
  obtain ⟨h⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  exact h.faithful

end HigherAlgebra.Quasicategories
