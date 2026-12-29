module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherAlgebra.Quasicategory.SubcategoryLimits
import HigherAlgebra.Stable.HomotopyPullback
import HigherAlgebra.Stable.Product
import HigherAlgebra.Stable.UniverseLift

/-!
# The quasicategory of stable quasicategories

The stable quasicategories and the exact functors form a subcategory of the quasicategory of small
quasicategories. We show that it has small limits, and that a small cone in it is a limit cone
exactly when it is a limit cone of quasicategories.

This follows from a general criterion for subcategories. Products and homotopy pullbacks of stable
quasicategories are stable, and exactness of a functor to them is tested on the components. The
criterion also needs the subcategory in the next universe, and there stable quasicategories and
exact functors correspond to those in the given universe.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open HigherAlgebra.Quasicategory
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Stable quasicategories and exact functors, as a replete subcategory of the quasicategory of
quasicategories. -/
@[expose] def stableSubcategory : CatInfinitySubcategory.{u} where
  obj := IsStable
  hom := IsExact
  obj_of_categoricalEquivalence h := (isStable_iff_of_categoricalEquivalences h).1
  hom_id C _ _ := .id C
  hom_comp _ _ _ := .comp
  hom_of_areHomotopic _ _ h := (isExact_iff_of_areHomotopic h).1
  hom_of_categoricalEquivalence _ _ h := .of_categoricalEquivalences h

/-- The simplicial subset of `catInfinity` whose vertices are the stable quasicategories and whose
edges are the exact functors between them. -/
abbrev stableQuasicategories : catInfinity.{u}.Subcomplex :=
  catInfinitySubcategory (fun C => IsStable C.1) (fun _ _ F => IsExact F)

/-- Stable quasicategories and exact functors form a quasicategory. -/
theorem quasicategory_stableQuasicategories :
    (stableQuasicategories.{u} : SSet.{u + 1}).Quasicategory := by
  have h := stableSubcategory.{u}.quasicategory_subcomplex
  rwa [subcomplex_eq_catInfinitySubcategory] at h

private theorem products : SatisfiesSmallProductLimitCriterion.{u} stableSubcategory.{u + 1} :=
  fun _ _ _ _ h => ⟨.pi h, fun i =>
    (iff_of_eq (congrArg IsExact (Category.id_comp _))).1 ((isExact_pi_iff _).1 (.id _) i),
    fun _ _ _ F => isExact_pi_iff F⟩

private theorem homotopyPullbacks :
    stableSubcategory.{u}.SatisfiesHomotopyPullbackLimitCriterion :=
  fun sq hX hB hY hp hq =>
    have h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).1 sq
    ⟨isStable_of_isJoyalHomotopyPullback h hX hB hY hp hq,
      isExact_fst_of_isJoyalHomotopyPullback h hX hB hY hp hq,
      isExact_snd_of_isJoyalHomotopyPullback h hX hB hY hp hq,
      fun _ _ _ => isExact_iff_of_isJoyalHomotopyPullback h hX hB hY hp hq⟩

variable {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

/-- The quasicategory of stable quasicategories has small limits. -/
theorem exists_isLimitDiagram_stableQuasicategories
    (p : K ⟶ (stableQuasicategories.{u} : SSet.{u + 1})) :
    ∃ c : simplicialLeftCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1}),
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  obtain ⟨c, hp, hc, -⟩ := exists_isLimitDiagram_catInfinitySubcategory stableSubcategory.{u + 1}
    products homotopyPullbacks (fun X => have := X.2; isStable_ulift_iff)
    (fun X Y _ => have := X.2; have := Y.2; isExact_ulift_iff) p
  exact ⟨c, hp, hc⟩

/-- A small cone of stable quasicategories and exact functors is a limit cone exactly when it is a
limit cone of quasicategories. -/
theorem isLimitDiagram_iff_comp_ι_stableQuasicategories
    (c : simplicialLeftCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1})) :
    IsLimitDiagram c ↔ IsLimitDiagram (c ≫ stableQuasicategories.{u}.ι) :=
  isLimitDiagram_iff_comp_ι_catInfinitySubcategory stableSubcategory.{u + 1}
    products homotopyPullbacks (fun X => have := X.2; isStable_ulift_iff)
    (fun X Y _ => have := X.2; have := Y.2; isExact_ulift_iff) c

end HigherAlgebra.Stable
