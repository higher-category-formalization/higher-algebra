module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Equivalences between corresponding subcomplexes

Let `α : X ≅ X'` and `β : Y ≅ Y'` be isomorphisms of simplicial sets that identify the maps `g` and
`g'`. Then `g` restricts to an equivalence between the preimages of two subcomplexes if and only if
`g'` restricts to an equivalence between these subcomplexes.
-/

public section

open CategoryTheory SSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

universe u

namespace HigherAlgebra.Quasicategory

private theorem exists_iso_preimage {X X' : SSet.{u}} (α : X ≅ X') (U : X'.Subcomplex) :
    ∃ i : (U.preimage α.hom : SSet.{u}) ≅ (U : SSet.{u}), i.hom ≫ U.ι =
      (U.preimage α.hom).ι ≫ α.hom := by
  have : Mono (U.fromPreimage α.hom) := mono_of_mono_fac (Subcomplex.fromPreimage_ι _ α.hom)
  have : Epi (U.fromPreimage α.hom) := by
    refine (NatTrans.epi_iff_epi_app _).2 fun n ↦ (epi_iff_surjective _).2 fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := (α.app n).toEquiv.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  have := isIso_of_mono_of_epi (U.fromPreimage α.hom)
  exact ⟨asIso (U.fromPreimage α.hom), by rw [asIso_hom, Subcomplex.fromPreimage_ι]⟩

/-- The map `g` restricts to an equivalence between the preimages of `U` and `V` if and only if `g'`
restricts to an equivalence between `U` and `V`. -/
theorem exists_isCategoricalEquivalence_preimage_iff {X X' Y Y' : SSet.{u}} (α : X ≅ X')
    (β : Y ≅ Y') {g : X ⟶ Y} {g' : X' ⟶ Y'} (w : g ≫ β.hom = α.hom ≫ g') (U : X'.Subcomplex)
    (V : Y'.Subcomplex) :
    (∃ φ : (U.preimage α.hom : SSet.{u}) ⟶ (V.preimage β.hom : SSet.{u}),
      φ ≫ (V.preimage β.hom).ι = (U.preimage α.hom).ι ≫ g ∧ IsCategoricalEquivalence φ) ↔
    ∃ ψ : (U : SSet.{u}) ⟶ (V : SSet.{u}), ψ ≫ V.ι = U.ι ≫ g' ∧ IsCategoricalEquivalence ψ := by
  obtain ⟨i, hi⟩ := exists_iso_preimage α U
  obtain ⟨j, hj⟩ := exists_iso_preimage β V
  simp only [HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  constructor
  · rintro ⟨φ, h, h'⟩
    refine ⟨i.inv ≫ φ ≫ j.hom, ?_, categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ h' (categoricalEquivalences.of_isIso _))⟩
    rw [Category.assoc, Category.assoc, hj, reassoc_of% h, w, ← reassoc_of% hi, i.inv_hom_id_assoc]
  · rintro ⟨ψ, h, h'⟩
    refine ⟨i.hom ≫ ψ ≫ j.inv, (cancel_mono β.hom).1 ?_, categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ h' (categoricalEquivalences.of_isIso _))⟩
    rw [Category.assoc, Category.assoc, Category.assoc, ← hj, j.inv_hom_id_assoc, h,
      reassoc_of% hi, Category.assoc, w]

end HigherAlgebra.Quasicategory
