module

public import HigherAlgebra.Adjunction.UniversalArrowComposition
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# Universal arrows in full subcategories

Let `R : X ⟶ Y` be a functor of quasicategories which restricts to a functor `θ` between full
subcategories. An arrow of the full subcategory of `Y` which is universal for `R` is universal for
`θ`. We also write the definition of a universal arrow as a simplicial homotopy equivalence.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

/-- An arrow is universal with respect to `z` if and only if composition with the arrow is a
simplicial homotopy equivalence of mapping spaces. -/
theorem isUniversalArrowAt_iff_hasSimplicialHomotopyInverse {g : X ⟶ Y} {x : Y _⦋0⦌} {y z : X _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} :
    letI : Y.op.Quasicategory := HigherToposTheory.quasicategory_op
    IsUniversalArrowAt g u z ↔ HasSimplicialHomotopyInverse (UniversalMappingMap g x y z u) := by
  let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : Y.op.Quasicategory := HigherToposTheory.quasicategory_op
  have := rightMappingSpace_kanComplex (opObjEquiv.symm z) (opObjEquiv.symm y)
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opObjEquiv.symm x)
  exact isIso_toKanHomotopyCategory_map_iff_of_kan _

/-- If `θ` is the restriction of `R` to full subcategories and an arrow is universal for `R` with
respect to `z`, then it is universal for `θ`. -/
theorem IsUniversalArrowAt.of_fullSubcategory {R : X ⟶ Y} {P : ObjectProperty X.HomotopyCategory}
    {Q : ObjectProperty Y.HomotopyCategory} [(fullSubcategory X P : SSet.{u}).Quasicategory]
    [(fullSubcategory Y Q : SSet.{u}).Quasicategory]
    {θ : (fullSubcategory X P : SSet.{u}) ⟶ (fullSubcategory Y Q : SSet.{u})}
    (hθ : θ ≫ (fullSubcategory Y Q).ι = (fullSubcategory X P).ι ≫ R)
    {x : (fullSubcategory Y Q : SSet.{u}) _⦋0⦌} {y z : (fullSubcategory X P : SSet.{u}) _⦋0⦌}
    (f : Edge x (θ.app (op ⦋0⦌) y)) {f' : Edge x.1 (R.app (op ⦋0⦌) y.1)}
    (hf : f'.edge = f.edge.1) (hu : IsUniversalArrowAt R f' z.1) : IsUniversalArrowAt θ f z := by
  have hff {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
      (a b : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap (fullSubcategory C P).ι a b) := by
    have := isIso_rightMappingSpaceMap_fullSubcategory_ι P a b
    exact hasSimplicialHomotopyInverse_of_isIso _
  let k := (fullSubcategory X P).ι ≫ R
  let t : Edge x.1 (k.app (op ⦋0⦌) y) := f'
  have ht : IsUniversalArrowAt k t z :=
    IsUniversalArrowAt.comp_fullyFaithful (g := R) (g' := (fullSubcategory X P).ι) rfl (u := f')
      rfl (hff P y z) hu
  let ι := (fullSubcategory Y Q).ι
  have hi : IsIso (homMk (Edge.id (ι.app (op ⦋0⦌) x))) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  exact (isUniversalArrowAt_iff_of_compStruct (g := ι) (g' := θ) hθ (u := Edge.id _) (v := f)
    (t := t) (t' := f.map ι) hf ((isUniversalArrowAt_iff_of_isIso hi).2 (hff Q _ _))
    (Edge.CompStruct.idComp _)).1 ht

end HigherAlgebra.Adjunction
