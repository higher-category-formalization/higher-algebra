module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.LTopProducts

/-!
# Limit cones in full subcategories

A fixed ambient limit cone with values in a full subcategory lifts uniquely
through the inclusion. Existence of one such cone suffices for the inclusion
to preserve every limit of its base. We apply this to intersections without
requiring either subcategory to admit all limits.
-/

public section

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C K : SSet.{u}} {A : C.Subcomplex}

/-- The lift of a specified ambient limit cone is unique. It restricts to the
given diagram and is limiting inside the full subcategory. -/
theorem existsUnique_limitLift (hA : ∃ P, A = fullSubcategory C P)
    (p : K ⟶ (A : SSet.{u})) (c : simplicialLeftCone K ⟶ C)
    (hb : simplicialLeftConeDiagram.app K ≫ c = p ≫ A.ι) (hc : IsLimitDiagram c)
    (hr : Subcomplex.range c ≤ A) :
    ∃! q : simplicialLeftCone K ⟶ (A : SSet.{u}),
      q ≫ A.ι = c ∧ simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  obtain ⟨P, rfl⟩ := hA
  let q := Subcomplex.lift c hr
  have hq : q ≫ (fullSubcategory C P).ι = c := Subcomplex.lift_ι c hr
  refine ⟨q, ⟨hq, ?_, isLimitDiagram_of_fullSubcategory P q ?_⟩, ?_⟩
  · apply (cancel_mono (fullSubcategory C P).ι).mp
    rw [Category.assoc, hq, hb]
  · exact hq.symm ▸ hc
  · exact fun _ h => (cancel_mono (fullSubcategory C P).ι).mp (h.1.trans hq.symm)

/-- One ambient limit cone on the same diagram with range in the full subcategory
suffices to test every internal cone in the ambient category. -/
theorem isLimitDiagram_iff_of_limitLift [C.Quasicategory]
    (hA : ∃ P, A = fullSubcategory C P) (q : simplicialLeftCone K ⟶ (A : SSet.{u}))
    (c : simplicialLeftCone K ⟶ C)
    (hb : simplicialLeftConeDiagram.app K ≫ c = (simplicialLeftConeDiagram.app K ≫ q) ≫ A.ι)
    (hc : IsLimitDiagram c) (hr : Subcomplex.range c ≤ A) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ A.ι) := by
  obtain ⟨r, ⟨he, hbase, hlim⟩, _⟩ := existsUnique_limitLift hA _ c hb hc hr
  obtain ⟨P, rfl⟩ := hA
  refine ⟨fun hq => ?_, isLimitDiagram_of_fullSubcategory P q⟩
  exact isLimitDiagram_postcomp_of_exists_preserved_limit (fullSubcategory C P).ι
    hbase hlim hq (he.symm ▸ hc)

section Intersection

variable (P Q : ObjectProperty C.HomotopyCategory)
  (hP : ∀ c : simplicialLeftCone K ⟶ C, IsLimitDiagram c →
    Subcomplex.range (simplicialLeftConeDiagram.app K ≫ c) ≤ fullSubcategory C P →
      Subcomplex.range c ≤ fullSubcategory C P)
  (hQ : ∀ c : simplicialLeftCone K ⟶ C, IsLimitDiagram c →
    Subcomplex.range (simplicialLeftConeDiagram.app K ≫ c) ≤ fullSubcategory C Q →
      Subcomplex.range c ≤ fullSubcategory C Q)

local notation "D" => (fullSubcategory C P ⊓ fullSubcategory C Q : C.Subcomplex)

private theorem intersection_full :
    ∃ R, D = fullSubcategory C R := by
  refine ⟨fun x => P x ∧ Q x, ?_⟩
  ext n x
  exact forall_and.symm

include hP hQ

private theorem range_intersection
    (p : K ⟶ (D : SSet.{u}))
    (c : simplicialLeftCone K ⟶ C)
    (hb : simplicialLeftConeDiagram.app K ≫ c = p ≫ Subcomplex.ι D)
    (hc : IsLimitDiagram c) : Subcomplex.range c ≤ D := by
  have h : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ c) ≤ D := by
    rw [hb]
    rintro n _ ⟨x, rfl⟩
    exact (p.app n x).property
  exact le_inf (hP c hc (h.trans inf_le_left)) (hQ c hc (h.trans inf_le_right))

/-- For two full subcategories closed under limits of shape `K`, a diagram in
their intersection that admits an ambient limit has a limit in the intersection.
The inclusion preserves the resulting cone. -/
theorem exists_limit_of_closed_intersection
    (p : K ⟶ (D : SSet.{u}))
    (h : ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      p ≫ Subcomplex.ι D ∧ IsLimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ (D : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        IsLimitDiagram (q ≫ Subcomplex.ι D) := by
  obtain ⟨c, hb, hc⟩ := h
  obtain ⟨q, ⟨he, hq, hlim⟩, _⟩ := existsUnique_limitLift (intersection_full P Q) p c hb hc
    (range_intersection P Q hP hQ p c hb hc)
  exact ⟨q, hq, hlim, he.symm ▸ hc⟩

/-- On a diagram admitting an ambient limit, the inclusion of the intersection
of two limit-closed full subcategories preserves and reflects all limit cones. -/
theorem isLimitDiagram_iff_of_closed_intersection [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (D : SSet.{u}))
    (h : ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ q) ≫ Subcomplex.ι D ∧
        IsLimitDiagram c) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ Subcomplex.ι D) := by
  obtain ⟨c, hb, hc⟩ := h
  exact isLimitDiagram_iff_of_limitLift (intersection_full P Q) q c hb hc
    (range_intersection P Q hP hQ _ c hb hc)

end Intersection

end HigherAlgebra.Limits
