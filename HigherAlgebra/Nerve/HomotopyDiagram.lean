module

public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-!
# The functor to the homotopy category given by a diagram

A map `F` from the nerve of a category `D` to a simplicial set `C` gives a functor from `D` to the
homotopy category of `C`. It sends an arrow of `D` to the class of the image of the corresponding
edge. This file also states, in terms of this functor, when the edges in the image of a map to `C`
become isomorphisms in the homotopy category.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (mk homMk)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {T D : Type u} [SmallCategory T] [SmallCategory D] {C : SSet.{u}}

/-- An edge and the same edge with its own faces as end points give isomorphisms at the same
time. -/
theorem isIso_homMk_mk'_iff {x y : C _⦋0⦌} (e : Edge x y) :
    IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  obtain ⟨e, h, h'⟩ := e
  have h : C.δ 1 e = x := h
  have h' : C.δ 0 e = y := h'
  subst h h'
  exact Iff.rfl

variable [C.Quasicategory]

/-- The image of an edge of the nerve gives an isomorphism exactly when the functor to the homotopy
category sends the arrow of the edge to an isomorphism. -/
theorem isIso_homMk_app_iff (F : nerve D ⟶ C) (e : (nerve D) _⦋1⦌) :
    IsIso (homMk (Edge.mk' (F.app (op ⦋1⦌) e))) ↔
      IsIso ((homotopyCategoryFunctor F).map (ComposableArrows.hom e)) := by
  have h : F.app (op ⦋1⦌) e = ((nerve.edgeMk (ComposableArrows.hom e)).map F).edge :=
    congrArg (F.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  exact isIso_homMk_mk'_iff ((nerve.edgeMk (ComposableArrows.hom e)).map F)

/-- Restriction along a functor and the functor to the homotopy category. -/
theorem isIso_homotopyCategoryFunctor_nerveMap_comp_iff (Φ : T ⥤ D) (F : nerve D ⟶ C) {a b : T}
    (f : a ⟶ b) : IsIso ((homotopyCategoryFunctor (nerveMap Φ ≫ F)).map f) ↔
      IsIso ((homotopyCategoryFunctor F).map (Φ.map f)) := by
  change IsIso (homMk ((nerve.edgeMk f).map (nerveMap Φ ≫ F))) ↔
    IsIso (homMk ((nerve.edgeMk (Φ.map f)).map F))
  rw [← isIso_homMk_mk'_iff, ← isIso_homMk_mk'_iff ((nerve.edgeMk (Φ.map f)).map F)]
  have h : ((nerve.edgeMk f).map (nerveMap Φ ≫ F)).edge =
      ((nerve.edgeMk (Φ.map f)).map F).edge :=
    congrArg (F.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]

/-- All edges of a simplicial set isomorphic to the nerve of `T` give isomorphisms exactly when the
functor to the homotopy category sends all arrows of `T` to isomorphisms. -/
theorem forall_isIso_homMk_app_iff {K : SSet.{u}} (m : K ⟶ nerve T) [IsIso m] (F : nerve T ⟶ C) :
    (∀ e, IsIso (homMk (Edge.mk' ((m ≫ F).app (op ⦋1⦌) e)))) ↔
      ∀ (a b : T) (f : a ⟶ b), IsIso ((homotopyCategoryFunctor F).map f) := by
  refine ⟨fun h a b f ↦ ?_, fun h e ↦ (isIso_homMk_app_iff F (m.app _ e)).2 (h _ _ _)⟩
  have h₁ : m.app (op ⦋1⦌) ((inv m).app _ (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ f :=
    ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id m) (op ⦋1⦌)) _
  have h₂ := h ((inv m).app _ (ComposableArrows.mk₁ f))
  rw [show (m ≫ F).app (op ⦋1⦌) ((inv m).app _ (ComposableArrows.mk₁ f)) =
    F.app (op ⦋1⦌) (ComposableArrows.mk₁ f) from congrArg _ h₁] at h₂
  exact (isIso_homMk_app_iff F _).1 h₂

end HigherAlgebra.Nerve
