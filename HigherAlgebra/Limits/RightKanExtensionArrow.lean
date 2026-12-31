module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Nerve.Cones

/-!
# Right Kan extensions along one arrow

Let `j : A ⥤ D` be a functor of ordinary categories, and let `d ⟶ j a` be an arrow through which all
arrows from `d` to the objects in the image of `j` factor uniquely. Then the right Kan extension
condition at `d` says that this arrow goes to an isomorphism in the homotopy category
(`isLimitDiagram_inducedRightCommaCone_iff_isIso`). This is the dual of
`isColimitDiagram_inducedCommaCone_iff_isIso`.

The arrow gives a functor from the category with one arrow to `D`. So the condition is a statement
on a cone over a point, and such a cone is a limit cone exactly when its arrow is an isomorphism.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {A D : Type u} [SmallCategory A] [SmallCategory D] {j : A ⥤ D} {d : D}
  {P : ObjectProperty (nerve D).HomotopyCategory} {C : SSet.{u}} [C.Quasicategory]

private abbrev Pt : Type u := Discrete PUnit.{u + 1}

private abbrev Arrow : Type u := ULift.{u} (Fin 2)

private abbrev target : Pt.{u} ⥤ Arrow.{u} := (Functor.const _).obj ⟨1⟩

private abbrev fromSource (x : Arrow.{u}) : (⟨0⟩ : Arrow.{u}) ⟶ x :=
  homOfLE (Fin.zero_le _)

private def arrowDown : Arrow.{u} ⥤ Fin 2 := Monotone.functor (f := ULift.down) fun _ _ h ↦ h

/-- A cone over a point is a limit cone if and only if its arrow is an isomorphism. -/
private theorem isLimitDiagram_iff_isIso
    {e : simplicialJoin Δ[0] (nerve Pt.{u}) ≅ nerve Arrow.{u}}
    (he : simplicialJoinInl _ _ ≫ e.hom = SSet.const (nerveVertex ⟨0⟩)) (F : nerve Arrow.{u} ⟶ C) :
    IsLimitDiagram (e.hom ≫ F) ↔
      IsIso ((homotopyCategoryFunctor F).map (fromSource (⟨1⟩ : Arrow.{u}))) := by
  have : C.op.Quasicategory := quasicategory_op
  let g : (Δ[1] : SSet.{u}) ≅ (nerve Arrow.{u}).op :=
    (stdSimplex.opIso ⦋1⦌).symm ≪≫ opFunctor.mapIso (stdSimplex.isoNerve 1)
  have hg : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g.hom =
      SimplicialSet.oppositeVertex (SSet.const (nerveVertex ⟨0⟩)) := by
    refine yonedaEquiv.injective (opObjEquiv.injective ?_)
    exact ComposableArrows.ext₀ rfl
  refine (isLimitDiagram_iff_isColimitConeAt_opposite he F).trans
    ((isColimitConeAt_iso_comp_iff g hg _).symm.trans
      ((isColimitConeAt_const_one_iff _).trans ?_))
  have h : g.hom ≫ opFunctor.map F = edgeOp ((stdSimplex.isoNerve 1).hom ≫ F) := by
    rw [edgeOp, Functor.map_comp]
    rfl
  rw [h, isEquivalenceEdge_op_iff]
  exact isIso_homMk_app_iff F _

/-- Let `X : d ⟶ j a` be an arrow such that every arrow from `d` to an object of `P` factors
uniquely through it. Then the right Kan extension condition at `d` says that `X` goes to an
isomorphism. -/
theorem isLimitDiagram_inducedRightCommaCone_iff_isIso (hj : ∀ a, objectsOf P (j.obj a))
    (X : StructuredArrow d j)
    (hX : ∀ x, objectsOf P x → ∀ f : d ⟶ x, ∃! g : j.obj X.right ⟶ x, X.hom ≫ g = f)
    (F : nerve D ⟶ C) :
    IsLimitDiagram (inducedRightCommaCone P F (nerveVertex d)) ↔
      IsIso ((homotopyCategoryFunctor F).map X.hom) := by
  let J : Arrow.{u} ⥤ D := arrowDown ⋙ ComposableArrows.mk₁ X.hom
  have : target.{u}.Full := ⟨fun _ ↦ ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  have : target.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have htarget (x : Arrow.{u}) : x ≠ ⟨0⟩ ↔ ∃ a, target.obj a = x := by
    refine ⟨fun h ↦ ⟨⟨⟨⟩⟩, ULift.ext ?_⟩, ?_⟩
    · have : ULift.down x ≠ 0 := fun h' ↦ h (ULift.ext h')
      change 1 = ULift.down x
      omega
    · rintro ⟨a, rfl⟩ h
      exact Fin.zero_ne_one (congrArg ULift.down h).symm
  obtain ⟨e, h₁, h₂⟩ := exists_leftConeIso_nerve target.{u} (fun _ _ _ ↦ Subsingleton.elim _ _)
    (⟨0⟩ : Arrow.{u}) htarget (fun x ↦ ⟨⟨⟨fromSource x⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩)
    fun x f ↦ ULift.ext (Fin.le_zero_iff.1 (ULift.down_le.2 (leOfHom f)))
  refine (isLimitDiagram_inducedRightCommaCone_iff J (w := (⟨0⟩ : Arrow.{u})) (i := target)
    (fun _ ↦ fromSource _) (fun _ ↦ hj _) (fun x f hx ↦ ?_) h₂ h₁ F).trans ?_
  · obtain ⟨g, hg, hu⟩ := hX x hx f
    exact ⟨⟨⟨⟩⟩, g, hg, fun _ g' hg' ↦
      ⟨eqToHom (Subsingleton.elim _ _), (Category.id_comp g).trans (hu g' hg').symm⟩⟩
  · exact (isLimitDiagram_iff_isIso h₂ (nerveMap J ≫ F)).trans
      (isIso_homotopyCategoryFunctor_nerveMap_comp_iff J F _)

end HigherAlgebra.Limits
