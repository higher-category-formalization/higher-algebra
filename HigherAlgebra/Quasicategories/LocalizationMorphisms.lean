module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.RelativeHomotopyReflection
import HigherToposTheory.Chapter6.RepresentedConeLocality

/-!
# Uniqueness and invariance of localization morphisms

Let `B` be a class of objects of a quasicategory. Two localizations `x ⟶ y` and `x ⟶ y'` of the same
object with respect to `B` differ by an isomorphism `y ≅ y'` in the homotopy category. Conversely, a
localization followed by an isomorphism is a localization. The property only depends on the homotopy
class of the arrow.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences (representedEdge)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

/-- A map from the interval is given by an edge between its end points. -/
theorem HigherAlgebra.Quasicategories.exists_edge_yonedaEquiv_symm {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) {a b : C _⦋0⦌}
    (ha : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = a)
    (hb : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = b) :
    ∃ e : Edge a b, SSet.yonedaEquiv.symm e.edge = f := by
  subst ha hb
  exact ⟨Edge.mk (SSet.yonedaEquiv f)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]), Equiv.symm_apply_apply _ _⟩

/-- The map from the interval given by the image of an edge. -/
theorem HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map {C D : SSet.{u}} {a b : C _⦋0⦌}
    (e : Edge a b) (F : C ⟶ D) :
    SSet.yonedaEquiv.symm (e.map F).edge = SSet.yonedaEquiv.symm e.edge ≫ F := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

namespace HigherToposTheory.IsLocalizationMorphism

variable {C : SSet.{u}} [C.Quasicategory] {B : ObjectProperty C.HomotopyCategory}
  {x x' y y' : C _⦋0⦌} {f : Edge x y} {f' : Edge x' y'}

/-- An arrow is a localization if its target is in the given class and the maps to the objects of
the class invert it. -/
theorem of_mem_arrowsInvertedBy (hy : B (mk y))
    (h : SSet.yonedaEquiv.symm f.edge ∈ arrowsInvertedBy B) :
    IsLocalizationMorphism B (SSet.yonedaEquiv.symm f.edge) := by
  refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy B _).2 ⟨?_, h⟩
  have e : edgeTarget (SSet.yonedaEquiv.symm f.edge) = y :=
    (edge_δ_zero _).symm.trans ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans f.tgt_eq)
  rwa [e]

/-- The target of a localization is in the given class. -/
theorem prop_target (h : IsLocalizationMorphism B (SSet.yonedaEquiv.symm f.edge)) : B (mk y) :=
  ((isLocalizationMorphism_iff_isIso_precompose_edge B f).1 h).1

/-- Two localizations of the same object differ by an isomorphism. -/
theorem exists_isIso_comp {g : Edge x y'}
    (h : IsLocalizationMorphism B (SSet.yonedaEquiv.symm f.edge))
    (h' : IsLocalizationMorphism B (SSet.yonedaEquiv.symm g.edge)) :
    ∃ m : Edge y y', IsIso (homMk m) ∧ homMk f ≫ homMk m = homMk g := by
  obtain ⟨i, hi⟩ := (h.bijective_homMk_comp h'.prop_target).2 (homMk g)
  obtain ⟨j, hj⟩ := (h'.bijective_homMk_comp h.prop_target).2 (homMk f)
  dsimp only at hi hj
  obtain ⟨m, rfl⟩ : ∃ m : Edge y y', homMk m = i := exists_edge_of_homotopyCategory_hom i
  refine ⟨m, ⟨j, (h.bijective_homMk_comp h.prop_target).1 ?_,
    (h'.bijective_homMk_comp h'.prop_target).1 ?_⟩, hi⟩ <;> dsimp only
  · rw [← Category.assoc, hi, hj, Category.comp_id]
  · rw [← Category.assoc, hj, hi, Category.comp_id]

/-- A localization followed by an isomorphism is a localization. -/
theorem of_comp_isIso (hB : B.IsClosedUnderIsomorphisms) {g : Edge x y'}
    (h : IsLocalizationMorphism B (SSet.yonedaEquiv.symm f.edge)) (m : Edge y y')
    [hm : IsIso (homMk m)] (hg : homMk f ≫ homMk m = homMk g) :
    IsLocalizationMorphism B (SSet.yonedaEquiv.symm g.edge) := by
  refine RelativeHomotopyBoundary.isLocalizationMorphism_of_bijective_precompose B f h g
    (hB.of_iso (asIso (homMk m)) h.prop_target) fun z hz ↦ ?_
  have : (fun k : mk y' ⟶ mk z ↦ homMk g ≫ k) =
      (fun k ↦ homMk f ≫ k) ∘ fun k ↦ homMk m ≫ k := by
    funext k
    simp only [Function.comp, ← hg, Category.assoc]
  rw [this]
  exact (h.bijective_homMk_comp hz).comp (asIso (homMk m)).homFromEquiv.symm.bijective

end HigherToposTheory.IsLocalizationMorphism
