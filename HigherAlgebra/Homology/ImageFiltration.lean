module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The filtration of a colimit by images

Let `U` be a diagram on a preorder, and let `c` be a cocone on `U` with cone point `T`. The images
of the maps `U j ⟶ T` form an increasing family of subobjects of `T`. If `c` is a colimit cocone,
then `T` is also the colimit of these subobjects. In an abelian category we describe the kernel of
the map from `U j` to the quotient of two steps of the filtration.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

variable {A J : Type*} [Category* A] [HasImages A] [HasEqualizers A] [Preorder J] {U : J ⥤ A}

omit [HasEqualizers A] in
/-- The images of the maps to the cone point increase. -/
theorem monotone_imageSubobject (c : Cocone U) : Monotone fun j ↦ imageSubobject (c.ι.app j) :=
  fun a b h ↦ by
    dsimp only
    rw [← c.w (homOfLE h)]
    exact imageSubobject_comp_le _ _

/-- The cone point of a colimit cocone is the colimit of the images of the maps to it. -/
theorem nonempty_isColimit_imageSubobject {c : Cocone U} (hc : IsColimit c) :
    Nonempty (IsColimit (Cocone.mk c.pt
      { app j := (imageSubobject (c.ι.app j)).arrow
        naturality _ _ _ := (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm } :
          Cocone ((monotone_imageSubobject c).functor ⋙ Subobject.underlying))) := by
  let d (s : Cocone ((monotone_imageSubobject c).functor ⋙ Subobject.underlying)) : Cocone U :=
    { pt := s.pt
      ι := { app j := factorThruImageSubobject (c.ι.app j) ≫ s.ι.app j
             naturality i j h := by
               have h₁ : U.map h ≫ factorThruImageSubobject (c.ι.app j) =
                   factorThruImageSubobject (c.ι.app i) ≫
                     ((monotone_imageSubobject c).functor ⋙ Subobject.underlying).map h := by
                 rw [← cancel_mono (imageSubobject (c.ι.app j)).arrow, Category.assoc,
                   Category.assoc, imageSubobject_arrow_comp, c.w]
                 refine (imageSubobject_arrow_comp _).symm.trans (congrArg (_ ≫ ·) ?_)
                 exact (Subobject.ofLE_arrow _).symm
               rw [← Category.assoc, h₁, Category.assoc, s.w h]
               exact (Category.comp_id _).symm } }
  refine ⟨{ desc s := hc.desc (d s), fac s j := ?_, uniq s f hf := ?_ }⟩
  · rw [← cancel_epi (factorThruImageSubobject (c.ι.app j)), ← Category.assoc]
    exact (congrArg (· ≫ _) (imageSubobject_arrow_comp _)).trans (hc.fac (d s) j)
  · refine hc.hom_ext fun j ↦ ?_
    rw [hc.fac, ← imageSubobject_arrow_comp (c.ι.app j), Category.assoc]
    exact congrArg (_ ≫ ·) (hf j)

/-- Let the image of `g : Y ⟶ T` be contained in the image of `f : X ⟶ T`. A map to `X` becomes zero
in the quotient of the two images if and only if its composite with `f` factors through `g` after
an epimorphism. -/
theorem comp_factorThruImageSubobject_comp_cokernel_π_eq_zero_iff {A : Type*} [Category* A]
    [Abelian A] {X Y T V : A} (f : X ⟶ T) (g : Y ⟶ T) (h : imageSubobject g ≤ imageSubobject f)
    (x : V ⟶ X) : x ≫ factorThruImageSubobject f ≫ cokernel.π (Subobject.ofLE _ _ h) = 0 ↔
      ∃ (V' : A) (π : V' ⟶ V) (_ : Epi π) (y : V' ⟶ Y), π ≫ x ≫ f = y ≫ g := by
  rw [← Category.assoc]
  refine (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel (Subobject.ofLE _ _ h)) _).trans ⟨?_, ?_⟩
  · rintro ⟨V₁, π₁, _, y₁, h₁⟩
    obtain ⟨V₂, π₂, _, y₂, h₂⟩ :=
      surjective_up_to_refinements_of_epi (factorThruImageSubobject g) y₁
    refine ⟨V₂, π₂ ≫ π₁, inferInstance, y₂, ?_⟩
    have h₁ := congrArg (π₂ ≫ · ≫ (imageSubobject f).arrow) h₁
    simp only [Category.assoc, imageSubobject_arrow_comp, Subobject.ofLE_arrow] at h₁
    rwa [reassoc_of% h₂, imageSubobject_arrow_comp, ← Category.assoc] at h₁
  · rintro ⟨V', π, _, y, h₁⟩
    refine ⟨V', π, inferInstance, y ≫ factorThruImageSubobject g, ?_⟩
    rw [← cancel_mono (imageSubobject f).arrow]
    simpa only [Category.assoc, imageSubobject_arrow_comp, Subobject.ofLE_arrow] using h₁

end HigherAlgebra.Homology
