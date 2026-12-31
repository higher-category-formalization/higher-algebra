module

public import HigherAlgebra.Nerve.ReflectionHomotopy
-- `natTransCylinderFunctor` is not exposed, and no lemma describes its composite with a functor.
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The homotopy of a strict reflection lies over the retraction

The nerve of a strict reflection is a homotopy from the identity to a retraction. The retraction
sends each universal morphism to an identity, so its composite with the homotopy is constant.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory (nerveNatTransCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- The cylinder of a natural transformation is natural in the target. -/
theorem nerveNatTransCylinder_comp_nerveMap {F G : C ⥤ D} (α : F ⟶ G) (P : D ⥤ E) :
    nerveNatTransCylinder α ≫ nerveMap P = nerveNatTransCylinder (Functor.whiskerRight α P) := by
  have h : HigherToposTheory.natTransCylinderFunctor α ⋙ P =
      HigherToposTheory.natTransCylinderFunctor (Functor.whiskerRight α P) :=
    CategoryTheory.Functor.ext (fun ⟨_, ⟨j⟩⟩ ↦ by fin_cases j <;> rfl) fun ⟨_, ⟨j⟩⟩ ⟨_, ⟨k⟩⟩
        ⟨g, l⟩ ↦ by
      have hl : j ≤ k := l.down.down
      have h {x y : E} (t : x ⟶ y) : t = 𝟙 x ≫ t ≫ 𝟙 y := by simp
      fin_cases j <;> fin_cases k
      · exact ((P.map_comp (F.map g) (𝟙 _)).trans
          (congrArg (P.map (F.map g) ≫ ·) (P.map_id _))).trans (h _)
      · exact (P.map_comp _ _).trans (h _)
      · exact absurd hl (by decide)
      · exact ((P.map_comp (G.map g) (𝟙 _)).trans
          (congrArg (P.map (G.map g) ≫ ·) (P.map_id _))).trans (h _)
  rw [HigherToposTheory.nerveNatTransCylinder_eq, HigherToposTheory.nerveNatTransCylinder_eq,
    Category.assoc, Category.assoc, ← h]
  rfl

namespace StrictReflection

variable {i : D ⥤ C} (R : StrictReflection i)

private theorem functor_map_unit (x : C) :
    R.functor.map (R.unit x) = eqToHom (R.obj_obj (R.obj x)).symm :=
  R.hom_ext ((R.unit_lift _).trans (congrArg (R.unit x ≫ ·)
    ((R.unit_obj _).trans (eqToHom_map i (R.obj_obj (R.obj x)).symm).symm)))

/-- The homotopy of a strict reflection becomes constant after composition with the retraction. -/
theorem homotopy_comp_retraction :
    R.reflectionHomotopy.homotopy ≫ R.reflectionHomotopy.retraction =
      fst _ _ ≫ R.reflectionHomotopy.retraction := by
  have h : 𝟭 C ⋙ R.functor = (R.functor ⋙ i) ⋙ R.functor := by
    refine CategoryTheory.Functor.ext (fun x ↦ (R.obj_obj (R.obj x)).symm) fun x y f ↦ ?_
    have h := congrArg R.functor.map (R.unitNatTrans.naturality f)
    rw [Functor.map_comp, Functor.map_comp] at h
    change R.functor.map f ≫ R.functor.map (R.unit y) = R.functor.map (R.unit x) ≫ _ at h
    rw [functor_map_unit, functor_map_unit] at h
    rw [← Category.assoc]
    exact (comp_eqToHom_iff _ _ _).1 h
  have h' : Functor.whiskerRight R.unitNatTrans R.functor = eqToHom h := by
    ext x
    rw [eqToHom_app]
    exact functor_map_unit R x
  exact (nerveNatTransCylinder_comp_nerveMap _ _).trans
    ((congrArg nerveNatTransCylinder h').trans (nerveNatTransCylinder_eqToHom h))

end StrictReflection

end HigherAlgebra.Nerve
