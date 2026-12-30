module

public import HigherAlgebra.Excision.Defs
import all HigherAlgebra.Limits.FullSubcategory
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Change of source for reduced excisive functors

Precomposition along an equivalence preserves pushout squares and final vertices.
The inverse homotopies for precomposition on the ambient functor categories lift
through the full inclusions. No colimit or limit existence assumption is needed.
-/

open CategoryTheory MonoidalClosed SSet Opposite HigherToposTheory
open HigherAlgebra.Limits
open HigherToposTheory.ZeroToposDisjointCoproducts
open HigherToposTheory.LiteralColimitPreservingPresentability (areHomotopic_pre)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A C D : SSet.{u}} [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]

private noncomputable abbrev E (C D : SSet.{u}) :=
  (reducedExcisiveFunctors C D : SSet.{u})

private noncomputable abbrev inc (C D : SSet.{u}) := (reducedExcisiveFunctors C D).ι

private theorem reducedExcisive_full (C D : SSet.{u}) :
    ∃ P, reducedExcisiveFunctors C D = fullSubcategory ((ihom C).obj D) P :=
  HigherAlgebra.Limits.intersection_full (C := (ihom C).obj D)
    (fun x => IsExcisive ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)))
    (fun x => IsReduced ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)))

/-- The intersection of the two full functor subcategories is a quasicategory. -/
public theorem quasicategory_reducedExcisiveFunctors (C D : SSet.{u}) [D.Quasicategory] :
    (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨P, e⟩ := reducedExcisive_full C D
  rw [e]
  exact fullSubcategory_quasicategory P

private theorem restrict_reducedExcisive (D : SSet.{u}) {e : A ⟶ C}
    (he : categoricalEquivalences e) :
    ∃ r : E C D ⟶ E A D, r ≫ inc A D = inc C D ≫ (pre e).app D := by
  let k := inc C D ≫ (pre e).app D
  have h : Subcomplex.range k ≤ reducedExcisiveFunctors A D := by
    apply le_inf
    · apply range_le_fullSubcategory_of_vertices
      intro x
      have hf := (mem_fullSubcategory_obj_zero _ _).mp x.property.1
      change IsExcisive ((functionSpaceVertexEquiv A D).symm
        (((pre e).app D).app (op ⦋0⦌) x.val))
      obtain ⟨F, hx⟩ := (functionSpaceVertexEquiv C D).surjective x.val
      change IsExcisive ((functionSpaceVertexEquiv C D).symm x.val) at hf
      rw [← hx, Equiv.symm_apply_apply] at hf
      rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      intro σ hσ
      rw [← Category.assoc]
      exact hf _ ((isPushoutSquare_comp_iff_of_categoricalEquivalences he σ).mpr hσ)
    · apply range_le_fullSubcategory_of_vertices
      intro x
      have hf := (mem_fullSubcategory_obj_zero _ _).mp x.property.2
      change IsReduced ((functionSpaceVertexEquiv A D).symm
        (((pre e).app D).app (op ⦋0⦌) x.val))
      obtain ⟨F, hx⟩ := (functionSpaceVertexEquiv C D).surjective x.val
      change IsReduced ((functionSpaceVertexEquiv C D).symm x.val) at hf
      rw [← hx, Equiv.symm_apply_apply] at hf
      rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact fun a ha => hf _ ((isFinal_iff_of_categoricalEquivalences he a).mp ha)
  exact ⟨Subcomplex.lift k h, Subcomplex.lift_ι _ _⟩

omit [A.Quasicategory] [C.Quasicategory] in
private theorem restrict_composite {e : A ⟶ C} {g : C ⟶ A} (h : AreHomotopic (g ≫ e) (𝟙 C))
    {r : E C D ⟶ E A D} {s : E A D ⟶ E C D}
    (hr : r ≫ inc A D = inc C D ≫ (pre e).app D)
    (hs : s ≫ inc C D = inc A D ≫ (pre g).app D) :
    AreHomotopic (r ≫ s) (𝟙 (E C D)) := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι (reducedExcisive_full C D)
  change AreHomotopic ((r ≫ s) ≫ inc C D) (𝟙 _ ≫ inc C D)
  rw [Category.assoc, hs, ← Category.assoc, hr, Category.assoc,
    ← NatTrans.comp_app, ← pre_map, Category.id_comp]
  have k := (areHomotopic_pre (D := D) h).comp_left (inc C D)
  rw [pre_id, NatTrans.id_app, Category.comp_id] at k
  exact k

/-- Precomposition along a categorical equivalence induces a categorical
equivalence of reduced excisive functor categories. The comparison commutes
strictly with their inclusions into the ambient functor categories. -/
public theorem exists_categoricalEquivalence_reducedExcisiveFunctors_pre
    (D : SSet.{u}) [D.Quasicategory] {e : A ⟶ C} (he : categoricalEquivalences e) :
    ∃ r : (reducedExcisiveFunctors C D : SSet.{u}) ⟶
        (reducedExcisiveFunctors A D : SSet.{u}), categoricalEquivalences r ∧
      r ≫ (reducedExcisiveFunctors A D).ι = (reducedExcisiveFunctors C D).ι ≫ (pre e).app D := by
  obtain ⟨g, hA, hC⟩ := PresheafToposCotensors.exists_homotopyInverse he
  have hg : categoricalEquivalences g := (SSet.categoricalEquivalences_iff_exists_inverse _).mpr
    ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hC,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hA⟩
  let : (E C D).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  let : (E A D).Quasicategory := quasicategory_reducedExcisiveFunctors A D
  obtain ⟨r, hr⟩ := restrict_reducedExcisive D he
  obtain ⟨s, hs⟩ := restrict_reducedExcisive D hg
  have h := restrict_composite hC hr hs
  have k := restrict_composite hA hs hr
  refine ⟨r, (SSet.categoricalEquivalences_iff_exists_inverse _).mpr ?_, hr⟩
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp h,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp k⟩

end HigherAlgebra.Excision
