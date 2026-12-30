module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.StrictDiagramFullyFaithful
import HigherToposTheory.Chapter6.LocalicLeftRestriction

/-!
# Equivalences on directed unions of full subcategories

Let `F : C ⟶ D` be a functor of quasicategories, and let `R i` and `S i` be classes of objects of
`C` and `D`. Suppose that `F` restricts to an equivalence from the full subcategory on `R i` to the
full subcategory on `S i`, for all `i`. We show that `F` restricts to an equivalence between the
full subcategories on the unions of these classes, if any two of the classes `R i` lie in a third
one.

Full faithfulness is a condition on two objects at a time. Two objects of the union lie in one class
`R i`, and there the condition holds.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Quasicategories

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {ι : Type v}
  {R : ι → ObjectProperty C.HomotopyCategory} {S : ι → ObjectProperty D.HomotopyCategory}

/-- **Equivalences on directed unions.** If a functor restricts to equivalences between the full
subcategories on `R i` and on `S i`, and if the classes `R i` are directed, then the functor
restricts to an equivalence between the full subcategories on the unions of these classes. -/
theorem exists_categoricalEquivalences_directedUnion {F : C ⟶ D}
    (hR : ∀ i j, ∃ k, R i ≤ R k ∧ R j ≤ R k)
    (h : ∀ i, ∃ G : (fullSubcategory C (R i) : SSet.{u}) ⟶ (fullSubcategory D (S i) : SSet.{u}),
      G ≫ (fullSubcategory D (S i)).ι = (fullSubcategory C (R i)).ι ≫ F ∧
        SSet.categoricalEquivalences G) :
    ∃ G : (fullSubcategory C fun X ↦ ∃ i, R i X : SSet.{u}) ⟶
        (fullSubcategory D fun X ↦ ∃ i, S i X : SSet.{u}),
      G ≫ (fullSubcategory D _).ι = (fullSubcategory C _).ι ≫ F ∧
        SSet.categoricalEquivalences G := by
  choose G hG hG' using h
  let A := fullSubcategory C fun X ↦ ∃ i, R i X
  let B := fullSubcategory D fun X ↦ ∃ i, S i X
  have (i : ι) : (fullSubcategory C (R i) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have (i : ι) : (fullSubcategory D (S i) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hG₀ (i : ι) (x : (fullSubcategory C (R i) : SSet.{u}) _⦋0⦌) :
      ((G i).app (op ⦋0⦌) x).1 = F.app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app (hG i) (op ⦋0⦌)) x
    exact this
  obtain ⟨H, hH⟩ : ∃ H : (A : SSet.{u}) ⟶ B, H ≫ B.ι = A.ι ≫ F := by
    refine ⟨SSet.Subcomplex.lift (A.ι ≫ F) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_),
      SSet.Subcomplex.lift_ι _ _⟩
    obtain ⟨i, hi⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.2
    let y : (fullSubcategory C (R i) : SSet.{u}) _⦋0⦌ :=
      ⟨x.1, (mem_fullSubcategory_obj_zero _ _).2 hi⟩
    exact ⟨i, (congrArg (fun z ↦ S i (mk z)) (hG₀ i y)).mp
      ((mem_fullSubcategory_obj_zero _ _).1 ((G i).app (op ⦋0⦌) y).2)⟩
  refine ⟨H, hH, categoricalEquivalences_of_fullyFaithful_comp hH
    (StrictDiagram.isFullyFaithful_of_cover fun x y ↦ ?_)
    (isFullyFaithful_fullSubcategory_ι _) fun b ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.2
    obtain ⟨j, hj⟩ := (mem_fullSubcategory_obj_zero _ _).1 y.2
    obtain ⟨k, hik, hjk⟩ := hR i j
    let l : (fullSubcategory C (R k) : SSet.{u}) ⟶ A := SSet.Subcomplex.lift
      (fullSubcategory C (R k)).ι (range_le_fullSubcategory_of_vertices _ _ fun x ↦
        ⟨k, (mem_fullSubcategory_obj_zero _ _).1 x.2⟩)
    refine ⟨_, l, ⟨x.1, (mem_fullSubcategory_obj_zero _ _).2 (hik _ hi)⟩,
      ⟨y.1, (mem_fullSubcategory_obj_zero _ _).2 (hjk _ hj)⟩, rfl, rfl, ?_, ?_⟩
    · exact SimplicialMap.IsFullyFaithful.of_comp (g := A.ι)
        (isFullyFaithful_fullSubcategory_ι (C := C) (R k)) (isFullyFaithful_fullSubcategory_ι _)
    · have : l ≫ A.ι ≫ F = G k ≫ (fullSubcategory D (S k)).ι := (hG k).symm
      rw [this]
      exact ((SimplicialMap.isGeometricEquivalence_iff (G k)).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 (hG' k))).1.comp
          (isFullyFaithful_fullSubcategory_ι _)
  · obtain ⟨i, hi⟩ := (mem_fullSubcategory_obj_zero _ _).1 b.2
    obtain ⟨X, ⟨e⟩⟩ := ((SimplicialMap.isGeometricEquivalence_iff (G i)).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (hG' i))).2.mem_essImage (mk ⟨b.1, (mem_fullSubcategory_obj_zero _ _).2 hi⟩)
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    refine ⟨⟨x.1, (mem_fullSubcategory_obj_zero _ _).2
      ⟨i, (mem_fullSubcategory_obj_zero _ _).1 x.2⟩⟩, ?_⟩
    have e' := (SSet.mapHomotopyCategory (fullSubcategory D (S i)).ι).mapIso e
    exact ⟨eqToIso (congrArg mk (hG₀ i x)).symm ≪≫ e'⟩

end HigherAlgebra.Quasicategories
