module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
-- `catInfinityColimitSimplicialToCatInfinity` is not exposed; `import all` unfolds its action on
-- objects and hom complexes when comparing it with the simplicial subcategory inclusion.
import all HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherToposTheory.Chapter5.CompactlyGeneratedDuality
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# The subcategory of `Cat_∞` spanned by colimit-preserving functors

For a collection `𝒦` of simplicial sets, we consider the subcategory of `catInfinity` whose
objects are the small quasicategories admitting `𝒦`-indexed colimits and whose edges are the
functors preserving `𝒦`-indexed colimits.

We show that the mapping complexes `colimitPreservingHom 𝒦 C D` coincide with the vertex-spanned
subcomplexes defining the simplicial subcategory of `catInfinitySimplicial`, deduce an isomorphism
of simplicial categories `catInfinityColimitSimplicial 𝒦 ≅ simplicialSubcategory`, and pass to
simplicial nerves to identify `catInfinityColimit 𝒦` with this subcategory of `Cat_∞` compatibly
with the ambient inclusions.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint

universe u

namespace HigherAlgebra.Quasicategory

/-- The subcategory of `Cat_∞` spanned by small quasicategories admitting `𝒦`-indexed colimits
and functors preserving them. -/
abbrev colimitPreservingSubcategory (𝒦 : ObjectProperty SSet.{u}) :
    (catInfinity.{u}).Subcomplex :=
  catInfinitySubcategory
    (fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
    (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)

/-- Closure of `𝒦`-colimit-preserving functors under identities and composition provides the
simplicial subcategory data in `catInfinitySimplicial`. -/
theorem colimitPreservingSubcategory_data (𝒦 : ObjectProperty SSet.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u})
      (fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
      (catInfinity.vertexPredicate (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)) :=
  catInfinity.isSimplicialSubcategoryData
    (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1)
    (fun _ _ _ _ _ hf hg ↦ hf.comp hg)

/-- The full subcomplex `colimitPreservingHom 𝒦 C D` agrees with the vertex-spanned subcomplex
for the induced predicate on hom vertices. -/
theorem colimitPreservingHom_eq_vertexSpannedSubcomplex (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) :
    colimitPreservingHom 𝒦 C D =
      vertexSpannedSubcomplex
        (catInfinity.vertexPredicate (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f) C D) :=
  le_antisymm (fun _ _ hσ i ↦ hσ i) (fun _ _ hσ i ↦ hσ i)

private theorem eqToIso_hom_ι {X : SSet.{u + 1}} {A B : X.Subcomplex} (h : A = B) :
    (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
  rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

private theorem eqToIso_inv_ι {X : SSet.{u + 1}} {A B : X.Subcomplex} (h : A = B) :
    (Subcomplex.eqToIso h).inv ≫ A.ι = B.ι := by
  rw [← eqToIso_hom_ι h, Iso.inv_hom_id_assoc]

/-- Isomorphism of simplicial categories between `catInfinityColimitSimplicial 𝒦` and the
simplicial subcategory of `catInfinitySimplicial` associated to `colimitPreservingSubcategory 𝒦`. -/
noncomputable def catInfinityColimitSimplicialIso (𝒦 : ObjectProperty SSet.{u}) :
    catInfinityColimitSimplicial 𝒦 ≅
      (colimitPreservingSubcategory_data 𝒦).simplicialSubcategory where
  hom :=
    { obj := fun C ↦ C
      map := fun C D ↦
        (Subcomplex.eqToIso (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1)).hom
      map_id := fun C ↦ (cancel_mono (vertexSpannedSubcomplex _).ι).1 <|
        (Category.assoc _ _ _).trans <|
          (congrArg (eId SSet.{u + 1} C ≫ ·)
            (eqToIso_hom_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 C.1))).trans <|
          ((catInfinityColimitSimplicialToCatInfinity 𝒦).map_id C).trans
            ((colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryInclusion.map_id C).symm
      map_comp := fun C D E ↦ (cancel_mono (vertexSpannedSubcomplex _).ι).1 <|
        let hL :=
          (Category.assoc _ _ _).trans <|
            (congrArg (eComp SSet.{u + 1} C D E ≫ ·)
              (eqToIso_hom_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 E.1))).trans
            ((catInfinityColimitSimplicialToCatInfinity 𝒦).map_comp C D E)
        let hR :=
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·)
              ((colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryInclusion.map_comp
                C D E)).trans <|
            (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
            congrArg (· ≫ eComp SSet.{u + 1} C.1 D.1 E.1)
              (congrArg₂ (· ⊗ₘ ·)
                (eqToIso_hom_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1))
                (eqToIso_hom_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 D.1 E.1)))
        hL.trans hR.symm }
  inv :=
    { obj := fun C ↦ C
      map := fun C D ↦
        (Subcomplex.eqToIso (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1)).inv
      map_id := fun C ↦ (cancel_mono (colimitPreservingHom 𝒦 C.1 C.1).ι).1 <|
        (Category.assoc _ _ _).trans <|
          (congrArg (eId SSet.{u + 1} C ≫ ·)
            (eqToIso_inv_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 C.1))).trans <|
          ((colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryInclusion.map_id C).trans
            ((catInfinityColimitSimplicialToCatInfinity 𝒦).map_id C).symm
      map_comp := fun C D E ↦ (cancel_mono (colimitPreservingHom 𝒦 C.1 E.1).ι).1 <|
        let hL :=
          (Category.assoc _ _ _).trans <|
            (congrArg (eComp SSet.{u + 1} C D E ≫ ·)
              (eqToIso_inv_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 E.1))).trans
            ((colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryInclusion.map_comp C D E)
        let hR :=
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·)
              ((catInfinityColimitSimplicialToCatInfinity 𝒦).map_comp C D E)).trans <|
            (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
            congrArg (· ≫ eComp SSet.{u + 1} C.1 D.1 E.1)
              (congrArg₂ (· ⊗ₘ ·)
                (eqToIso_inv_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1))
                (eqToIso_inv_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 D.1 E.1)))
        hL.trans hR.symm }
  hom_inv_id :=
    EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun C D ↦
      (Subcomplex.eqToIso (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1)).hom_inv_id
  inv_hom_id :=
    EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun C D ↦
      (Subcomplex.eqToIso (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1)).inv_hom_id

/-- The isomorphism `catInfinityColimitSimplicialIso 𝒦` is compatible with the inclusions into
`catInfinitySimplicial`. -/
theorem catInfinityColimitSimplicialIso_hom_comp (𝒦 : ObjectProperty SSet.{u}) :
    (catInfinityColimitSimplicialIso 𝒦).hom ≫
      (colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryInclusion =
      catInfinityColimitSimplicialToCatInfinity 𝒦 :=
  EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun C D ↦
    eqToIso_hom_ι (colimitPreservingHom_eq_vertexSpannedSubcomplex 𝒦 C.1 D.1)

/-- Isomorphism between the coherent nerve of `catInfinityColimitSimplicial 𝒦` and
`colimitPreservingSubcategory 𝒦`. -/
noncomputable def catInfinityColimitIsoSubcategory (𝒦 : ObjectProperty SSet.{u}) :
    simplicialNerveFunctor.obj (catInfinityColimitSimplicial 𝒦) ≅
      (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) :=
  simplicialNerveFunctor.mapIso (catInfinityColimitSimplicialIso 𝒦) ≪≫
    (colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryNerveIso

/-- The isomorphism `catInfinityColimitIsoSubcategory 𝒦` commutes with the ambient inclusions into
`Cat_∞`. -/
theorem catInfinityColimitIsoSubcategory_hom_ι (𝒦 : ObjectProperty SSet.{u}) :
    (catInfinityColimitIsoSubcategory 𝒦).hom ≫ (colimitPreservingSubcategory 𝒦).ι =
      catInfinityColimitToCatInfinity 𝒦 :=
  (Category.assoc _ _ _).trans <|
    (congrArg (simplicialNerveFunctor.map (catInfinityColimitSimplicialIso 𝒦).hom ≫ ·)
      (colimitPreservingSubcategory_data 𝒦).simplicialSubcategoryNerveIso_hom_ι).trans <|
    (simplicialNerveFunctor.map_comp _ _).symm.trans <|
      congrArg simplicialNerveFunctor.map (catInfinityColimitSimplicialIso_hom_comp 𝒦)

/-- `colimitPreservingSubcategory 𝒦` is a quasicategory. -/
theorem quasicategory_colimitPreservingSubcategory (𝒦 : ObjectProperty SSet.{u}) :
    (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}).Quasicategory :=
  quasicategory_catInfinitySubcategory
    (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1)
    (fun _ _ _ _ _ hf hg ↦ hf.comp hg)
    (fun {_ D} _ _ _ _ h hf ↦ letI := D.2; hf.of_areHomotopic h)

/-- The subcategory of `Cat_∞` spanned by small quasicategories admitting `𝒦`-indexed colimits
and functors preserving them is a quasicategory and is isomorphic over `Cat_∞` to the coherent
nerve of `catInfinityColimitSimplicial 𝒦`. -/
theorem exists_iso_catInfinityColimit_colimitPreservingSubcategory (𝒦 : ObjectProperty SSet.{u}) :
    let C := catInfinitySubcategory
      (fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
      (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
    ∃ e : simplicialNerveFunctor.obj (catInfinityColimitSimplicial 𝒦) ≅ (C : SSet.{u + 1}),
      e.hom ≫ C.ι = catInfinityColimitToCatInfinity 𝒦 ∧
        (C : SSet.{u + 1}).Quasicategory :=
  ⟨catInfinityColimitIsoSubcategory 𝒦,
    catInfinityColimitIsoSubcategory_hom_ι 𝒦,
    quasicategory_colimitPreservingSubcategory 𝒦⟩

end HigherAlgebra.Quasicategory
