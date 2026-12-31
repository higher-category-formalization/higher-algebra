module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits

/-!
# Restricting equivalences to smaller full subcategories

Let `Φ : X ⟶ Y` be a map of quasicategories. Suppose that `Φ` restricts to a categorical equivalence
between a simplicial subset `A` of `X` and a simplicial subset `B` of `Y`. Let `P` and `Q` be
properties of the objects of `X` and `Y` such that the full subcategory on `P` is contained in `A`
and the full subcategory on `Q` is contained in `B`. If an object of `A` has the property `P`
exactly when its image under `Φ` has the property `Q`, then `Φ` also restricts to a categorical
equivalence between the full subcategories on `P` and `Q`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero
  range_le_fullSubcategory_of_vertices)
open HigherToposTheory.CompactlyGeneratedLocalization
  (categoricalEquivalences_fullSubcategory_of_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y : SSet.{u}}

/-- A full subcategory of `X` that is contained in the simplicial subset `A` is a full subcategory
of `A`. -/
private theorem exists_iso_fullSubcategory {A : X.Subcomplex}
    {P : ObjectProperty X.HomotopyCategory} (h : fullSubcategory X P ≤ A) :
    ∃ e : (fullSubcategory X P : SSet.{u}) ≅
        (fullSubcategory (A : SSet.{u}) (P.inverseImage (mapHomotopyCategory A.ι)) : SSet.{u}),
      e.hom ≫ (fullSubcategory (A : SSet.{u}) _).ι ≫ A.ι = (fullSubcategory X P).ι := by
  let j := Subcomplex.homOfLE h
  have hj : j ≫ A.ι = (fullSubcategory X P).ι := rfl
  let Q := P.inverseImage (mapHomotopyCategory A.ι)
  let e₁ := Subcomplex.lift j (range_le_fullSubcategory_of_vertices Q j
    fun x ↦ prop_fullSubcategory x)
  let e₂ := Subcomplex.lift ((fullSubcategory (A : SSet.{u}) Q).ι ≫ A.ι)
    (range_le_fullSubcategory_of_vertices P _ fun x ↦ prop_fullSubcategory x)
  refine ⟨⟨e₁, e₂, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (fullSubcategory X P).ι]
    rfl
  · rw [← cancel_mono (fullSubcategory (A : SSet.{u}) Q).ι, ← cancel_mono A.ι]
    rfl
  · rfl

/-- An equivalence between simplicial subsets restricts to an equivalence between smaller full
subcategories that correspond to each other. In
`isCategoricalEquivalence_of_restrict_fullSubcategory` the larger simplicial subsets are full
subcategories and the restricted map is given; here they are any simplicial subsets that are
quasicategories, and the restricted map is constructed. -/
theorem exists_categoricalEquivalences_of_le {A : X.Subcomplex} {B : Y.Subcomplex}
    [(A : SSet.{u}).Quasicategory] [(B : SSet.{u}).Quasicategory] {Φ : X ⟶ Y}
    {θ : (A : SSet.{u}) ⟶ (B : SSet.{u})} (hθ : θ ≫ B.ι = A.ι ≫ Φ)
    (hθe : SSet.categoricalEquivalences θ) {P : ObjectProperty X.HomotopyCategory}
    {Q : ObjectProperty Y.HomotopyCategory} [Q.IsClosedUnderIsomorphisms]
    (hP : fullSubcategory X P ≤ A) (hQ : fullSubcategory Y Q ≤ B)
    (h : ∀ x : (A : SSet.{u}) _⦋0⦌, P (mk x.val) ↔ Q (mk (Φ.app (op ⦋0⦌) x.val))) :
    ∃ φ : (fullSubcategory X P : SSet.{u}) ⟶ (fullSubcategory Y Q : SSet.{u}),
      φ ≫ (fullSubcategory Y Q).ι = (fullSubcategory X P).ι ≫ Φ ∧
        SSet.categoricalEquivalences φ := by
  obtain ⟨e, he⟩ := exists_iso_fullSubcategory hP
  obtain ⟨e', he'⟩ := exists_iso_fullSubcategory hQ
  let P' := P.inverseImage (mapHomotopyCategory A.ι)
  let Q' := Q.inverseImage (mapHomotopyCategory B.ι)
  have hPQ (x : (A : SSet.{u}) _⦋0⦌) : P' (mk x) ↔ Q' (mk (θ.app (op ⦋0⦌) x)) := by
    refine (h x).trans (iff_of_eq (congrArg (fun y ↦ Q (mk y)) ?_))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) x).symm
  refine ⟨e.hom ≫ Subcomplex.lift ((fullSubcategory (A : SSet.{u}) P').ι ≫ θ)
    (range_le_fullSubcategory_of_vertices Q' _ fun x ↦ (hPQ x.val).1 (prop_fullSubcategory x)) ≫
      e'.inv, ?_, ?_⟩
  · rw [← he', ← he, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι_assoc,
      Category.assoc, Category.assoc, Category.assoc, hθ]
  · refine SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ ?_ (SSet.categoricalEquivalences.of_isIso _))
    exact categoricalEquivalences_fullSubcategory_of_iff P' Q' θ hθe hPQ fun ⟨i⟩ ↦
      Q.prop_iff_of_iso ((mapHomotopyCategory B.ι).mapIso i)

end HigherAlgebra.Quasicategory
