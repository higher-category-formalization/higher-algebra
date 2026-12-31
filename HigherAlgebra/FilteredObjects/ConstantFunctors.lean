module

public import HigherAlgebra.FilteredObjects.SkeletalExtension
import HigherAlgebra.FilteredObjects.LastStage

/-!
# Simplicial objects as functors which are constant in the first direction

Consider the pairs `(n, [m])` with `0 ≤ m ≤ n` and the projection to the opposite of the simplex
category. Restriction along the projection identifies the simplicial objects of a quasicategory with
the functors on the pairs which are constant in the first direction
(`categoricalEquivalences_simplicialToConstant`).

In the proof we add the pairs `(∞, [m])`. Restriction from the functors on the larger category which
are constant in the first direction to the pairs `(∞, [m])` is a trivial Kan fibration, and so is
restriction to the pairs with finite `n`.
-/

public section

open CategoryTheory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- The projection from the pairs `(n, [m])` to the opposite of the simplex category. -/
abbrev toSimplex : nonemptyPairs.FullSubcategory ⥤ SimplexCategoryᵒᵖ :=
  nonemptyPairs.ι ⋙ CategoryTheory.Prod.snd _ _

variable {C : SSet.{u}} [C.Quasicategory]

/-- The composite of a simplicial object with the projection is constant in the first direction. -/
theorem isConstant_toSimplex (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    IsConstant (smallNerveMap toSimplex ≫ X) := fun k _ _ _ _ ↦
  (isIso_smallHom_smallNerveMap_comp_iff toSimplex X _).2 (isIso_smallHom X (𝟙 (op ⦋k⦌)))

variable (C) in
/-- Restriction along the projection from the pairs `(n, [m])` to the opposite of the simplex
category. -/
noncomputable def simplicialToConstant :
    (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶ (constantFunctors C : SSet.{u}) :=
  liftFunctors ((pre (smallNerveMap toSimplex)).app C) fun x ↦ by
    rw [functionSpaceVertexEquiv_symm_pre]
    exact isConstant_toSimplex _

/-- The map `simplicialToConstant` followed by the inclusion is the restriction. -/
@[reassoc (attr := simp)]
theorem simplicialToConstant_ι : simplicialToConstant C ≫ (constantFunctors C).ι =
    (pre (smallNerveMap.{u} toSimplex)).app C :=
  liftFunctors_ι _ _

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact categoricalEquivalence_of_rlp_monomorphisms hf

/-- Restriction along the projection is a categorical equivalence from the simplicial objects of a
quasicategory to the functors on the pairs `(n, [m])` which are constant in the first direction. -/
theorem categoricalEquivalences_simplicialToConstant :
    categoricalEquivalences (simplicialToConstant C) := by
  let s := liftFunctors (R := IsConstantTop) ((pre (smallNerveMap.{u} toSimplexTop)).app C)
    fun x ↦ by
      rw [functionSpaceVertexEquiv_symm_pre]
      exact isConstantTop_toSimplexTop _
  let r := restrictFunctors (E := C) (P := IsConstantTop) (Q := fun _ ↦ True)
    (smallNerveMap.{u} lastStage) (fun _ _ ↦ trivial) ≫ (functorSubcategory _ C _).ι
  have := isIso_functorSubcategory_ι (K := smallNerve.{u} SimplexCategoryᵒᵖ) (C := C)
    (R := fun _ ↦ True) fun _ ↦ trivial
  have hr : categoricalEquivalences r := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_of_trivialKanFibrations trivialKanFibrations_restrict_lastStage)
    (categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations.of_isIso _))
  have hsr : s ≫ r = 𝟙 _ := by
    dsimp only [s, r]
    rw [restrictFunctors_ι, liftFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun f ↦ NatTrans.app f C) (pre_id _)
  have hs : categoricalEquivalences s := categoricalEquivalences.of_postcomp s r hr (by
    rw [hsr]
    exact categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations.of_isIso _))
  have h : simplicialToConstant C = s ≫ restrictFunctors (E := C) (P := IsConstantTop)
      (Q := IsConstant) (smallNerveMap.{u} finitePairs)
        fun F hF ↦ ((isConstantTop_iff_left F).1 hF).2 := by
    rw [← cancel_mono (constantFunctors C).ι, simplicialToConstant_ι, Category.assoc,
      restrictFunctors_ι, liftFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    rfl
  rw [h]
  exact categoricalEquivalences.comp_mem _ _ hs
    (categoricalEquivalences_of_trivialKanFibrations trivialKanFibrations_restrict_finitePairs)

end HigherAlgebra.FilteredObjects
