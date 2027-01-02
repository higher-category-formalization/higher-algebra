module

public import HigherAlgebra.Quasicategories.LiftMappingSpaces

/-!
# Restriction of the source of a family of lifts

The space of maps between two lifts on `Y` depends only on the lifts on `Y`. So it does not matter
if the lifts are given on a larger simplicial set `X` or on a simplicial set between `Y` and `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C O X Y Y' Z : SSet.{u}} {q : C ⟶ O}

private theorem aux (a : Y' ⟶ Y) {h₁ h₂ k₁ k₂ : Y ⟶ C} {g₁ g₂ : Y ⟶ O} {h₁' h₂' k₁' k₂' : Y' ⟶ C}
    {g₁' g₂' : Y' ⟶ O} (eh : h₁ = h₂) (ek : k₁ = k₂) (eg : g₁ = g₂) (eh' : h₁' = h₂')
    (ek' : k₁' = k₂') (eg' : g₁' = g₂') (hh : h₁ ≫ q = g₁) (hk : k₁ ≫ q = g₁)
    (hh' : h₁' ≫ q = g₁') (hk' : k₁' ≫ q = g₁') (hg : a ≫ g₁ = g₁') (ah : a ≫ h₁ = h₁')
    (ak : a ≫ k₁ = k₁') :
    trivialKanFibrations (rightMappingSpaceMapOfEq (sectionSpaceRestrictTo q a hg)
      (sectionSpaceRestrictTo_sectionSpacePoint a hg hh hh' ah)
      (sectionSpaceRestrictTo_sectionSpacePoint a hg hk hk' ak)) ↔
    trivialKanFibrations (rightMappingSpaceMapOfEq
      (sectionSpaceRestrictTo q a (g := g₂) (g' := g₂') (by rw [← eg, ← eg', hg]))
      (sectionSpaceRestrictTo_sectionSpacePoint a _ (x := h₂) (x' := h₂') (by rw [← eh, hh, eg])
        (by rw [← eh', hh', eg']) (by rw [← eh, ← eh', ah]))
      (sectionSpaceRestrictTo_sectionSpacePoint a _ (x := k₂) (x' := k₂') (by rw [← ek, hk, eg])
        (by rw [← ek', hk', eg']) (by rw [← ek, ← ek', ak]))) := by
  subst eh ek eg eh' ek' eg'
  rfl

/-- The restriction along `a : Y' ⟶ Y` for lifts on `X` is a trivial Kan fibration if and only if
this is true for the restrictions of these lifts along a map `c : Z ⟶ X` over which `Y` lies. -/
theorem trivialKanFibrations_liftHomMap_iff_of_comp {h k : X ⟶ C} (w : h ≫ q = k ≫ q) (c : Z ⟶ X)
    {h' k' : Z ⟶ C} (w' : h' ≫ q = k' ≫ q) (hh : c ≫ h = h') (hk : c ≫ k = k') (a : Y' ⟶ Y)
    {y : Y ⟶ X} {y' : Y' ⟶ X} (ha : a ≫ y = y') {z : Y ⟶ Z} {z' : Y' ⟶ Z} (ha' : a ≫ z = z')
    (hz : z ≫ c = y) :
    trivialKanFibrations (liftHomMap w a ha) ↔ trivialKanFibrations (liftHomMap w' a ha') := by
  subst hh hk ha ha' hz
  exact aux a (Category.assoc _ _ _) (Category.assoc _ _ _) (by simp) (by simp) (by simp) (by simp)
    _ _ _ _ _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

end HigherAlgebra.Quasicategory
