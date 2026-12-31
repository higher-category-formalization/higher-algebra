module

public import HigherAlgebra.Nerve.CostructuredArrowCones
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity

/-!
# Restriction and transitivity of left Kan extensions

We prove two rules for the left Kan extensions from a full subcategory.

* Let `r` be a functor from `E` to `D`, and let `P` be a property of the objects of `D`. If every
  arrow `y ⟶ r e` from an object with the property `P` has an initial factorization through an
  arrow `z ⟶ e` of `E` such that `r z` has the property `P`, then a functor on `D` satisfies the
  condition of a left Kan extension at `r e` exactly when its restriction to `E` satisfies the
  condition at `e` (`isColimitDiagram_inducedCommaCone_comp_iff`). If `r` is the inclusion of a full
  subcategory which contains the objects with the property `P`, then this is true at all objects
  (`isColimitDiagram_inducedCommaCone_comp_iff_of_full`).
* Let `P₀` be a stronger property than `P₁`, and suppose that a functor satisfies the condition of
  a left Kan extension from `P₀` at all objects with the property `P₁`. Then it is a left Kan
  extension from `P₀` exactly when it is one from `P₁` (`isPointwiseLeftKan_iff_of_le`).
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

private theorem isRelativeColimitDiagram_terminal_iff {K C : SSet.{u}}
    (q : simplicialJoin K Δ[0] ⟶ C) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from C) q ↔ IsColimitDiagram q := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    HigherToposTheory.isRelativeColimitDiagram_terminal_iff]

section Restriction

variable {E D : Type u} [SmallCategory E] [SmallCategory D] {r : E ⥤ D} {e : E}
  {P : ObjectProperty (nerve D).HomotopyCategory} {P' : ObjectProperty (nerve E).HomotopyCategory}
  {C : SSet.{u}} [C.Quasicategory]

/-- Suppose that every arrow `f : y ⟶ r e` from an object with the property `P` has an initial
factorization through an arrow `z ⟶ e` such that `z` has the property `P'`. Then `F` satisfies the
condition of a left Kan extension from `P` at `r e` if and only if its restriction along `r`
satisfies the condition of a left Kan extension from `P'` at `e`. -/
theorem isColimitDiagram_inducedCommaCone_comp_iff
    (hP : ∀ z, objectsOf P' z → objectsOf P (r.obj z))
    (h : ∀ y, objectsOf P y → ∀ f : y ⟶ r.obj e, ∃ (z : E) (_ : objectsOf P' z)
      (g : y ⟶ r.obj z) (k : z ⟶ e), g ≫ r.map k = f ∧ ∀ (z' : E) (_ : objectsOf P' z')
        (g' : y ⟶ r.obj z') (k' : z' ⟶ e), g' ≫ r.map k' = f →
          ∃! l : z ⟶ z', g ≫ r.map l = g' ∧ l ≫ k' = k)
    (F : nerve D ⟶ C) :
    IsColimitDiagram (inducedCommaCone P' (nerveMap r ≫ F) (nerveVertex e)) ↔
      IsColimitDiagram (inducedCommaCone P F (nerveVertex (r.obj e))) := by
  let j := (objectsOf P').ι
  have h₁ : HasInitialFactorizations P' (𝟭 (CostructuredArrow j e)) := by
    refine fun x hx f ↦ ⟨.mk (Y := (⟨x, hx⟩ : (objectsOf P').FullSubcategory)) f, 𝟙 x,
      Category.id_comp f, fun t g hg ↦ ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) hg,
        Category.id_comp g, fun k hk ↦ ?_⟩⟩
    exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      ((Category.id_comp _).symm.trans hk))
  have h₂ : HasInitialFactorizations P (CostructuredArrow.post j r e) := by
    intro y hy f
    obtain ⟨z, hz, g, k, hk, hu⟩ := h y hy f
    refine ⟨.mk (Y := (⟨z, hz⟩ : (objectsOf P').FullSubcategory)) k, g, hk, fun t g' hg' ↦ ?_⟩
    obtain ⟨l, ⟨hl, hl'⟩, hu⟩ := hu t.left.obj t.left.property g' t.hom hg'
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk l) hl', hl, fun m hm ↦ ?_⟩
    exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (hu m.left.hom ⟨hm, CostructuredArrow.w m⟩))
  rw [isColimitDiagram_inducedCommaCone_iff (j := j) (fun a ↦ a.property) h₁, ← Category.assoc,
    costructuredCone_comp_nerveMap]
  exact (isColimitDiagram_inducedCommaCone_iff (j := j ⋙ r)
    (fun a ↦ hP _ (ObjectProperty.FullSubcategory.property a)) h₂ F).symm

/-- Let `r` be fully faithful, and suppose that every object with the property `P` which has an
arrow to `r e` is the image of an object with the property `P'`. Then the conditions of a left Kan
extension at `r e` and, for the restriction along `r`, at `e` are equivalent. -/
theorem isColimitDiagram_inducedCommaCone_comp_iff_of_full [r.Full] [r.Faithful]
    (hP : ∀ z, objectsOf P' z → objectsOf P (r.obj z))
    (h : ∀ y, objectsOf P y → ∀ _ : y ⟶ r.obj e, ∃ z, objectsOf P' z ∧ r.obj z = y)
    (F : nerve D ⟶ C) :
    IsColimitDiagram (inducedCommaCone P' (nerveMap r ≫ F) (nerveVertex e)) ↔
      IsColimitDiagram (inducedCommaCone P F (nerveVertex (r.obj e))) := by
  refine isColimitDiagram_inducedCommaCone_comp_iff hP (fun y hy f ↦ ?_) F
  obtain ⟨z, hz, rfl⟩ := h y hy f
  refine ⟨z, hz, 𝟙 _, r.preimage f, by simp, fun z' _ g' k' h' ↦ ⟨r.preimage g', ⟨by simp, ?_⟩,
    fun l hl ↦ r.map_injective (by simpa using hl.1)⟩⟩
  exact r.map_injective (by simpa using h')

/-- **Transitivity of left Kan extensions.** Let `P₀` be a stronger property than `P₁`. Suppose that
`F` satisfies the condition of a left Kan extension from `P₀` at all objects with the property
`P₁`. Then `F` is a left Kan extension from `P₁` if and only if it is one from `P₀`. -/
theorem isPointwiseLeftKan_iff_of_le {P₀ P₁ : ObjectProperty (nerve D).HomotopyCategory}
    (h : P₀ ≤ P₁) (F : nerve D ⟶ C)
    (hF : ∀ d, objectsOf P₁ d → IsColimitDiagram (inducedCommaCone P₀ F (nerveVertex d))) :
    IsPointwiseLeftKan P₁ F ↔ IsPointwiseLeftKan P₀ F := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have key (P : ObjectProperty (nerve D).HomotopyCategory) : IsPointwiseLeftKan P F ↔
      IsPointwiseRelativeLeftKanExtension P ((fullSubcategory (nerve D) P).ι ≫ F)
        (terminal.from C) (terminal.from (nerve D)) F :=
    ⟨fun h ↦ ⟨rfl, terminal.hom_ext _ _, fun x ↦ (isRelativeColimitDiagram_terminal_iff _).2 (h x)⟩,
      fun h x ↦ (isRelativeColimitDiagram_terminal_iff _).1 (h.pointwise x)⟩
  rw [key, key]
  refine isPointwiseRelativeLeftKanExtension_iff_of_middleExtension h F _ _
    ⟨rfl, terminal.hom_ext _ _, fun x ↦ (isRelativeColimitDiagram_terminal_iff _).2 ?_⟩
  -- The full simplicial subset of the vertices with the property `P₁` is a nerve.
  let f := nerveToFullSubcategory P₁
  obtain ⟨y, rfl⟩ : ∃ y, f.app _ (nerveVertex y) = x := by
    obtain ⟨y, hy⟩ := nerveVertex_surjective ((inv f).app _ x)
    exact ⟨y, by rw [hy, ← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl⟩
  have hf : IsRightFibration f :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ f)
  have hP (z) : objectsOf ((P₀.inverseImage (mapHomotopyCategory
      (fullSubcategory (nerve D) P₁).ι)).inverseImage (mapHomotopyCategory f)) z ↔
        objectsOf P₀ z.obj := by
    change P₀ (HomotopyCategory.mk ((f ≫ (fullSubcategory (nerve D) P₁).ι).app _ _)) ↔ _
    rw [nerveToFullSubcategory_ι]
    exact iff_of_eq (congrArg (fun x ↦ P₀ (HomotopyCategory.mk x)) (ComposableArrows.ext₀ rfl))
  refine (isColimitDiagram_restrict_iff (isCofinal_of_trivialKanFibrations
    (trivialKanFibrations_commaProjection f hf _ _)) _).2 ?_
  rw [commaProjection_inducedCone, ← Category.assoc, nerveToFullSubcategory_ι]
  exact (isColimitDiagram_inducedCommaCone_comp_iff_of_full (r := (objectsOf P₁).ι)
    (fun z ↦ (hP z).1) (fun d hd _ ↦ ⟨⟨d, h _ hd⟩, (hP _).2 hd, rfl⟩) F).2 (hF _ y.property)

end Restriction

end HigherAlgebra.Nerve
