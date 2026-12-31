module

public import HigherToposTheory.Chapter1.MappingSpaces
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
-- Identify the representing family in the Book with the shared section-space family.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import LeanFormalizations.Quasicategories.CofinalComposition
-- Reuse the private first-projection formula for base change on section families.
import all HigherAlgebra.Fibrations.SectionsOfInnerFibrations

/-!
# Restriction of maps over a base

For a map `i : A ⟶ S`, restrict both arguments of the mapping object over `S`
by pullback along `i`. Restriction factors as precomposition with the projection
to the original source followed by the base change isomorphism on sections.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory (overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  sectionSpaceRestrictTo sectionSpaceHomEquiv_restrictTo categoricalFibrations_sectionSpaceRestrictTo)
open LeanFormalizations.Quasicategories (sectionSpaceBaseChange sectionSpaceHomEquiv)
open HigherAlgebra.Fibrations (sectionSpaceHomEquiv_comp_baseChange_fst)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A S M N : SSet.{u}} (i : A ⟶ S) (p : M ⟶ S) (q : N ⟶ S)

local notation "Maps" a:arg b:arg => overMappingSpace (Over.mk a) (Over.mk b)

/-- The map of simplicial mapping objects obtained by pulling back along `i`. -/
@[expose] noncomputable def overMappingRestriction :
    Maps p q ⟶ Maps (pullback.snd p i) (pullback.snd q i) :=
  (overMappingSpaceHomEquiv (Over.mk (pullback.snd p i))
    (Over.mk (pullback.snd q i)) (Maps p q)).symm
    ⟨pullback.lift ((pullback.fst p i ▷ Maps p q) ≫
        (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (Maps p q) (𝟙 _)).val)
      (fst _ _ ≫ pullback.snd p i)
      (by
        have h := (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (Maps p q) (𝟙 _)).property
        dsimp only [Over.mk_left, Over.mk_hom] at h ⊢
        rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, pullback.condition, ← Category.assoc]),
      pullback.lift_snd _ _ _⟩

private theorem restriction_eq :
    overMappingRestriction i p q =
      sectionSpaceRestrictTo q (pullback.fst p i) pullback.condition ≫
        sectionSpaceBaseChange q i (pullback.snd p i) _ rfl := by
  apply (sectionSpaceHomEquiv (pullback.snd q i) (pullback.snd p i) _).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [sectionSpaceHomEquiv_comp_baseChange_fst q i, overMappingRestriction,
      overMappingSpaceHomEquiv]
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [Equiv.apply_symm_apply, pullback.lift_fst, ← Category.id_comp (sectionSpaceRestrictTo _ _ _),
      sectionSpaceHomEquiv_restrictTo]
    rfl
  · exact (sectionSpaceHomEquiv _ _ _ _).property.trans
      (sectionSpaceHomEquiv _ _ _ _).property.symm

/-- On vertices the map over the new base has the expected first projection. -/
theorem overMappingRestriction_vertex (x : (Maps p q) _⦋0⦌) :
    (overMappingSpaceVertexEquiv _ _ ((overMappingRestriction i p q).app (op ⦋0⦌) x)).left ≫
      pullback.fst q i = pullback.fst p i ≫ (overMappingSpaceVertexEquiv _ _ x).left := by
  have fam {B X Y : SSet.{u}} (a : X ⟶ B) (b : Y ⟶ B) (v : (Maps a b) _⦋0⦌) :
      (sectionSpaceHomEquiv b a Δ[0] (SSet.yonedaEquiv.symm v)).val =
        fst _ _ ≫ (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk b) v).left := by
    have h := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk b)
      (overMappingSpaceVertexEquiv _ _ v)
    rw [Equiv.symm_apply_apply] at h
    exact h
  let t := lift (𝟙 (pullback p i)) (stdSimplex.isTerminalObj₀.from (pullback p i))
  have h := fam (pullback.snd p i) (pullback.snd q i)
    ((overMappingRestriction i p q).app (op ⦋0⦌) x)
  have w := congrArg (· ≫ pullback.fst q i) h.symm
  rw [← SSet.yonedaEquiv_symm_comp, restriction_eq, ← Category.assoc
    (SSet.yonedaEquiv.symm x), sectionSpaceHomEquiv_comp_baseChange_fst q i,
    sectionSpaceHomEquiv_restrictTo] at w
  dsimp only [Over.mk_hom] at w
  rw [fam p q x,
    ← Category.assoc (pullback.fst p i ▷ _), CartesianMonoidalCategory.whiskerRight_fst] at w
  simpa only [t, Category.assoc, Over.mk_left, CartesianMonoidalCategory.lift_fst_assoc,
    Category.id_comp, restriction_eq] using congrArg (t ≫ ·) w

/-- Restricting along a monomorphism gives a categorical fibration when the target
is categorically fibrant over the base. -/
theorem categoricalFibrations_overMappingRestriction [Mono i] (hq : categoricalFibrations q) :
    categoricalFibrations (overMappingRestriction i p q) := by
  rw [restriction_eq, categoricalFibrations.cancel_right_of_respectsIso]
  exact categoricalFibrations_sectionSpaceRestrictTo hq _ _

end HigherAlgebra.Quasicategory
