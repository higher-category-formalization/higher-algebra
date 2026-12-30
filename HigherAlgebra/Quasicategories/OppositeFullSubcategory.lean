module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Opposites of full subcategories

Let `E` be an isomorphism from the opposite of a simplicial set `X` to a simplicial set `Y`. It
restricts to an isomorphism from the opposite of a full subcategory of `X` to the full subcategory
of `Y` on the corresponding objects (`exists_fullSubcategory_op_iso`). So a restriction of the
opposite of a functor to full subcategories gives a restriction of the functor itself
(`exists_fullSubcategory_restriction_of_op`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (fullSubcategoryOppositeIso oppositeObjectProperty
  oppositeObjectProperty_mk)
open SSet (opFunctor)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {X X' Y Y' : SSet.{u}}

/-- An isomorphism from the opposite of `X` to `Y` restricts to an isomorphism from the opposite of
the full subcategory of `X` on a class `A` to the full subcategory of `Y` on the corresponding class
`B`. -/
theorem exists_fullSubcategory_op_iso (E : X.op ≅ Y) {A : ObjectProperty X.HomotopyCategory}
    {B : ObjectProperty Y.HomotopyCategory}
    (h : ∀ x : X _⦋0⦌, A (mk x) ↔ B (mk (E.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))) :
    ∃ e : (fullSubcategory X A : SSet.{u}).op ≅ (fullSubcategory Y B : SSet.{u}),
      e.hom ≫ (fullSubcategory Y B).ι = opFunctor.map (fullSubcategory X A).ι ≫ E.hom := by
  have hf := range_le_fullSubcategory_of_vertices B
    ((fullSubcategory X.op (oppositeObjectProperty A)).ι ≫ E.hom) fun x ↦ by
      obtain ⟨y, hy⟩ := SSet.opObjEquiv.symm.surjective x.1
      have := (mem_fullSubcategory_obj_zero _ _).1 x.2
      rw [← hy, oppositeObjectProperty_mk, h, hy] at this
      exact this
  have hg := range_le_fullSubcategory_of_vertices (oppositeObjectProperty A)
    ((fullSubcategory Y B).ι ≫ E.inv) fun y ↦ by
      obtain ⟨x, hx⟩ := SSet.opObjEquiv.symm.surjective (E.inv.app (op ⦋0⦌) y.1)
      have := (mem_fullSubcategory_obj_zero _ _).1 y.2
      have e : E.hom.app (op ⦋0⦌) (E.inv.app (op ⦋0⦌) y.1) = y.1 :=
        ConcreteCategory.congr_hom (congr_app E.inv_hom_id (op ⦋0⦌)) y.1
      rw [← e, ← hx, ← h] at this
      change oppositeObjectProperty A (mk (E.inv.app (op ⦋0⦌) y.1))
      rwa [← hx, oppositeObjectProperty_mk]
  refine ⟨fullSubcategoryOppositeIso A ≪≫
    ⟨SSet.Subcomplex.lift _ hf, SSet.Subcomplex.lift _ hg, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (fullSubcategory X.op (oppositeObjectProperty A)).ι]
    simp
  · rw [← cancel_mono (fullSubcategory Y B).ι]
    simp
  · simp

/-- Let `f : X ⟶ X'` be a functor, and let its opposite correspond to `f' : Y ⟶ Y'` under
isomorphisms from the opposites of `X` and `X'` to `Y` and `Y'`. If `f'` restricts to an equivalence
between full subcategories, then `f` restricts to an equivalence between the full subcategories on
the corresponding classes. -/
theorem exists_fullSubcategory_restriction_of_op (E : X.op ≅ Y) (E' : X'.op ≅ Y') {f : X ⟶ X'}
    {f' : Y ⟶ Y'} (hf : opFunctor.map f ≫ E'.hom = E.hom ≫ f')
    {A : ObjectProperty X.HomotopyCategory} {B : ObjectProperty Y.HomotopyCategory}
    {A' : ObjectProperty X'.HomotopyCategory} {B' : ObjectProperty Y'.HomotopyCategory}
    (h : ∀ x : X _⦋0⦌, A (mk x) ↔ B (mk (E.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))))
    (h' : ∀ x : X' _⦋0⦌, A' (mk x) ↔ B' (mk (E'.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))))
    {g' : (fullSubcategory Y B : SSet.{u}) ⟶ (fullSubcategory Y' B' : SSet.{u})}
    (hg' : g' ≫ (fullSubcategory Y' B').ι = (fullSubcategory Y B).ι ≫ f')
    (hg : SSet.categoricalEquivalences g') :
    ∃ g : (fullSubcategory X A : SSet.{u}) ⟶ (fullSubcategory X' A' : SSet.{u}),
      g ≫ (fullSubcategory X' A').ι = (fullSubcategory X A).ι ≫ f ∧
        SSet.categoricalEquivalences g := by
  obtain ⟨e, he⟩ := exists_fullSubcategory_op_iso E h
  obtain ⟨e', he'⟩ := exists_fullSubcategory_op_iso E' h'
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  have : opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  obtain ⟨g, hh⟩ := opFunctor.map_surjective (e.hom ≫ g' ≫ e'.inv)
  refine ⟨g, opFunctor.map_injective ?_, ?_⟩
  · rw [← cancel_mono E'.hom, Functor.map_comp, Functor.map_comp, Category.assoc, ← he', hh,
      Category.assoc, Category.assoc, e'.inv_hom_id_assoc, hg', ← Category.assoc, he,
      Category.assoc, Category.assoc, hf]
  · rw [← SSet.categoricalEquivalences_op_iff, hh]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hg (SSet.categoricalEquivalences.of_isIso _))

end HigherAlgebra.Quasicategories
