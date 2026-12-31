module

public import HigherAlgebra.RelativeSlices.Defs
public import LeanFormalizations.Quasicategories.SimplicialSliceRelativeExtension

/-!
# Representing the two relative slices

For a diagram over a simplicial base, both orientations of the cone give an exact
extension problem in the slice. The parameter is the *second* factor of the slice
product in the extension classifier, but the *first* factor of the family of diagrams
in Higher Algebra, Definition 2.2.2.1. We identify these products and track the
restriction and the action on test objects separately.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {S X K B : SSet.{u}} (q : X ⟶ S) (p : Over.mk (fst S K) ⟶ Over.mk q)

private def inclusion (S : SSet.{u}) (i : K ⟶ B) : Over.mk (fst S K) ⟶ Over.mk (fst S B) :=
  Over.homMk (S ◁ i) (whiskerLeft_fst S i)

open Limits (pullback)

/-- The family with parameter `Y` and shape `B` is the product in the slice of
the constant family of shape `B` and `Y`. -/
private def family (Y : Over S) (B : SSet.{u}) :
    Y.left ⊗ B ≅ (Over.mk (fst S B) ⊗ Y).left where
  hom := pullback.lift (Y.hom ▷ B) (fst _ _) (whiskerRight_fst _ _)
  inv := lift (pullback.snd (fst S B) Y.hom) (pullback.fst (fst S B) Y.hom ≫ snd S B)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Over.mk_hom, Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, pullback.condition]
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    · simp

private theorem family_shape (Y : Over S) (i : K ⟶ B) :
    (family Y K).hom ≫ (inclusion S i ▷ Y).left = Y.left ◁ i ≫ (family Y B).hom := by
  apply Over.tensorObj_ext
  · rw [Category.assoc, Over.whiskerRight_left_fst, ← Category.assoc]
    simp only [inclusion, Over.homMk_left, family, pullback.lift_fst, Category.assoc,
      whisker_exchange]
  · rw [Category.assoc, Over.whiskerRight_left_snd]
    simp [family]

private theorem family_test {Y Z : Over S} (g : Z ⟶ Y) (B : SSet.{u}) :
    (family Z B).hom ≫ (Over.mk (fst S B) ◁ g).left =
      g.left ▷ B ≫ (family Y B).hom := by
  apply Over.tensorObj_ext
  · rw [Category.assoc, Over.whiskerLeft_left_fst]
    simp [family, ← comp_whiskerRight]
  · rw [Category.assoc, Over.whiskerLeft_left_snd]
    simp [family]

private abbrev extensions (i : K ⟶ B) (Y : Over S) :=
  { f : Y.left ⊗ B ⟶ X //
    f ≫ q = fst _ _ ≫ Y.hom ∧ Y.left ◁ i ≫ f = Y.hom ▷ K ≫ p.left }

private def classify (i : K ⟶ B) (Y : Over S) :
    (Y ⟶ simplicialSliceRelativeExtension (inclusion S i) p) ≃ extensions q p i Y := by
  refine (simplicialSliceRelativeExtensionHomEquiv _ _ Y).trans ?_
  refine
    { toFun := fun h ↦ ⟨(family Y B).hom ≫ h.val.left, ?_, ?_⟩
      invFun := fun f ↦ ⟨Over.homMk ((family Y B).inv ≫ f.val) ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Category.assoc, show h.val.left ≫ q = _ from Over.w h.val,
      Over.tensorObj_hom, ← Category.assoc]
    simp [family]
  · rw [← Category.assoc, ← family_shape, Category.assoc, ← Over.comp_left, h.property,
      Over.comp_left, Over.fst_left]
    simp [family]
  · simp only [Over.mk_hom, Category.assoc, f.property.1, Over.tensorObj_hom, family,
      lift_fst_assoc, pullback.condition]
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left, Over.fst_left]
    apply (cancel_epi (family Y K).hom).mp
    rw [← Category.assoc, family_shape, Category.assoc, Iso.hom_inv_id_assoc, f.property.2]
    simp [family]
  · intro h
    apply Subtype.ext
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, Iso.inv_hom_id_assoc]
  · intro f
    apply Subtype.ext
    simp only [Over.homMk_left, Iso.hom_inv_id_assoc]

private theorem classify_naturality (i : K ⟶ B) {Y Z : Over S} (g : Z ⟶ Y)
    (h : Y ⟶ simplicialSliceRelativeExtension (inclusion S i) p) :
    (classify q p i Z (g ≫ h)).val = g.left ▷ B ≫ (classify q p i Y h).val := by
  change (family Z B).hom ≫ (simplicialSliceRelativeExtensionHomEquiv _ p Z (g ≫ h)).val.left =
    g.left ▷ B ≫ (family Y B).hom ≫ (simplicialSliceRelativeExtensionHomEquiv _ p Y h).val.left
  rw [simplicialSliceRelativeExtensionHomEquiv_precomp, Over.comp_left, ← Category.assoc,
    family_test, Category.assoc]

/-- The relative undercategory, obtained by extending across the inclusion into the right cone. -/
public def under : Over S :=
  simplicialSliceRelativeExtension (inclusion S (simplicialJoinInl K Δ[0])) p

/-- The relative overcategory, obtained by extending across the inclusion into the left cone. -/
public def over : Over S :=
  simplicialSliceRelativeExtension (inclusion S (simplicialJoinInr Δ[0] K)) p

/-- The right cone classifies extensions over the base, naturally in the test object. -/
public def underRepresentableBy : (underDiagrams q p).RepresentableBy (under q p) where
  homEquiv := classify q p (simplicialJoinInl K Δ[0]) _
  homEquiv_comp g h := Subtype.ext (classify_naturality q p (simplicialJoinInl K Δ[0]) g h)

/-- The left cone classifies extensions over the base, naturally in the test object. -/
public def overRepresentableBy : (overDiagrams q p).RepresentableBy (over q p) where
  homEquiv := classify q p (simplicialJoinInr Δ[0] K) _
  homEquiv_comp g h := Subtype.ext (classify_naturality q p (simplicialJoinInr Δ[0] K) g h)

end

end HigherAlgebra.RelativeSlices
