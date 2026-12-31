module

public import HigherAlgebra.FilteredObjects.SkeletonColimits
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Nerve.SmallKanExtensions
import HigherAlgebra.Pointed.FiberPullbacks

/-!
# The filtered object of a simplicial object with an additional stage

Let `X` be a simplicial object of a stable quasicategory. The functors `F` on the pairs `(n, [m])`
with `-1 ≤ m ≤ n` which are associated to `X` describe the filtered object
`F(0, [-1]) ⟶ F(1, [-1]) ⟶ …` of `X`. For the computation of the layers it is better to begin with
a zero object. So we use the pairs `(n, [m])` with `-1 ≤ m < n`, and call a functor `F` on them
strictly associated to `X` (`IsStrictlyAssociated`) if `F(n, [m]) = X_m` for `0 ≤ m`, and if `F` is
a left Kan extension from these pairs.

* The functors which are associated to `X` are the restrictions of the strictly associated functors
  along `(n, [m]) ↦ (n + 1, [m])` (`isAssociated_iff_exists`).
* The value of a strictly associated functor at `(0, [-1])` is a zero object
  (`IsStrictlyAssociated.isZero`).
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsInitial IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### Objects without arrows from the subcategory -/

section Empty

private def isInitialNerve : Limits.IsInitial (nerve (Discrete PEmpty.{u + 1})) :=
  have (n : SimplexCategoryᵒᵖ) : IsEmpty ((nerve (Discrete PEmpty.{u + 1})).obj n) :=
    ⟨fun x : ComposableArrows _ _ ↦ (x.obj 0).as.elim⟩
  .ofUniqueHom (fun _ ↦
      { app _ := ↾isEmptyElim
        naturality _ _ _ := by ext x; exact isEmptyElim x })
    fun _ _ ↦ by ext _ x; exact isEmptyElim x

variable {A D : Type u} [SmallCategory A] [SmallCategory D] {j : A ⥤ D} {d : D}
  {P : ObjectProperty (nerve D).HomotopyCategory} {C : SSet.{u}} [C.Quasicategory]

private theorem hasInitialFactorizations_empty (h : ∀ y, objectsOf P y → IsEmpty (y ⟶ d)) :
    HasInitialFactorizations P (Functor.empty.{u} (CostructuredArrow j d)) :=
  fun y hy f ↦ ((h y hy).false f).elim

omit [C.Quasicategory] in
private theorem hasColimitAt_of_isEmpty (h : ∀ y, objectsOf P y → IsEmpty (y ⟶ d)) {z : C _⦋0⦌}
    (hz : IsInitial C z) (F : nerve A ⟶ C) : HasColimitAt j d P F :=
  ⟨_, _, _, hasInitialFactorizations_empty h, SSet.const z, isInitialNerve.hom_ext _ _, by
    rwa [isColimitDiagram_iff_isInitial_of_isInitial isInitialNerve, SSet.comp_const,
      SSet.yonedaEquiv_const]⟩

private theorem isInitial_of_isEmpty (h : ∀ y, objectsOf P y → IsEmpty (y ⟶ d)) {F : nerve D ⟶ C}
    (hF : IsPointwiseLeftKan P F) : IsInitial C (F.app _ (nerveVertex d)) := by
  have := (isColimitDiagram_inducedCommaCone_iff (j := (objectsOf P).ι) (fun a ↦ a.property)
    (hasInitialFactorizations_empty h) F).1 (hF _)
  rwa [isColimitDiagram_iff_isInitial_of_isInitial isInitialNerve, ← Category.assoc,
    inr_costructuredCone, SSet.const_comp, SSet.yonedaEquiv_const] at this

end Empty

/-! ### The pairs with `m < n` -/

/-- The pairs `(n, [m])` with `-1 ≤ m < n`. -/
abbrev strictPairs : ObjectProperty AugmentedPairs := fun a ↦ a.degree < a.1

/-- The pairs `(n, [m])` with `0 ≤ m < n`. -/
abbrev strictNonemptyPairs : ObjectProperty (ℕ × SimplexCategoryᵒᵖ) := fun a ↦ a.2.unop.len < a.1

/-- The inclusion of the pairs `(n, [m])` with `0 ≤ m < n` into the pairs with `-1 ≤ m < n`. -/
@[expose] def strictInclusion :
    strictNonemptyPairs.FullSubcategory ⥤ strictPairs.FullSubcategory :=
  strictPairs.lift (strictNonemptyPairs.ι ⋙ (𝟭 ℕ).prod simplexInclusion) fun a ↦
    Int.ofNat_lt.2 a.property

/-- The projection from the pairs `(n, [m])` with `0 ≤ m < n` to the opposite of the simplex
category. -/
abbrev strictToSimplex : strictNonemptyPairs.FullSubcategory ⥤ SimplexCategoryᵒᵖ :=
  strictNonemptyPairs.ι ⋙ CategoryTheory.Prod.snd _ _

/-- The functor `n ↦ n + 1`. -/
abbrev succFunctor : ℕ ⥤ ℕ :=
  Monotone.functor (f := (· + 1)) fun _ _ h ↦ Nat.succ_le_succ h

/-- The functor `(n, [m]) ↦ (n + 1, [m])`. -/
@[expose] def shiftPairs : skeletalPairs.FullSubcategory ⥤ strictPairs.FullSubcategory :=
  strictPairs.lift (skeletalPairs.ι ⋙ succFunctor.prod (𝟭 _)) fun a ↦
    Int.lt_add_one_of_le a.property

/-- The functor `n ↦ (n, [-1])`. -/
@[expose] def strictRow : ℕ ⥤ strictPairs.FullSubcategory :=
  strictPairs.lift (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj (op WithInitial.star)))
    fun n ↦ (by lia : (-1 : ℤ) < n)

/-- The functor `(n, [m]) ↦ (n + 1, [m])` on the pairs with `0 ≤ m`. -/
private abbrev shiftNonemptyPairs :
    nonemptyPairs.FullSubcategory ⥤ strictNonemptyPairs.FullSubcategory :=
  strictNonemptyPairs.lift (nonemptyPairs.ι ⋙ succFunctor.prod (𝟭 _)) fun a ↦
    Nat.lt_succ_of_le a.property

private instance : shiftPairs.Full := ⟨fun f ↦
  ⟨ObjectProperty.homMk (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.hom.1)), f.hom.2),
    pairs_hom_ext rfl⟩⟩

private instance : shiftPairs.Faithful := ⟨fun h ↦
  pairs_hom_ext (congrArg (fun z ↦ z.hom.2) h)⟩

private theorem isFullInclusion_shiftPairs : IsFullInclusion (smallFunctor.{u} shiftPairs)
    (smallProperty fun a : strictPairs.FullSubcategory ↦ 1 ≤ a.obj.1) := by
  refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · exact ObjectProperty.FullSubcategory.ext (_root_.Prod.ext
      (Nat.succ.inj (congrArg (fun z ↦ z.obj.1) e)) (congrArg (fun z ↦ z.obj.2) e))
  · obtain ⟨⟨_ | n, a⟩, h⟩ := x
    · exact absurd hx (Nat.not_succ_le_zero _)
    · exact ⟨⟨(n, a), Int.lt_add_one_iff.1 h⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact Nat.succ_le_succ (Nat.zero_le _)

private instance isIso_smallNerveMap_shiftNonemptyPairs :
    IsIso (smallNerveMap.{u} shiftNonemptyPairs) := by
  have : shiftNonemptyPairs.Full := ⟨fun f ↦
    ⟨ObjectProperty.homMk (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.hom.1)), f.hom.2),
      ObjectProperty.hom_ext _ (_root_.Prod.ext (Subsingleton.elim _ _) rfl)⟩⟩
  have : shiftNonemptyPairs.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (_root_.Prod.ext (Subsingleton.elim _ _) (congrArg (fun z ↦ z.hom.2) h))⟩
  have h : IsFullInclusion (smallFunctor.{u} shiftNonemptyPairs) (smallProperty fun _ ↦ True) := by
    refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    · exact ObjectProperty.FullSubcategory.ext (_root_.Prod.ext
        (Nat.succ.inj (congrArg (fun z ↦ z.obj.1) e)) (congrArg (fun z ↦ z.obj.2) e))
    · obtain ⟨⟨_ | n, a⟩, h⟩ := x
      · exact absurd h (Nat.not_lt_zero _)
      · exact ⟨⟨(n, a), Nat.lt_succ_iff.1 h⟩, rfl⟩
  have := h.full
  have := h.faithful
  exact isIso_nerveMap _ ⟨h.injective, fun x ↦ (h.property_iff x).1 trivial⟩

variable {C : SSet.{u}} [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}
  {F' : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}

/-- The functor `F` on the pairs `(n, [m])` with `-1 ≤ m < n` is strictly associated to the
simplicial object `X` if `F(n, [m]) = X_m` for `0 ≤ m`, and if `F` is a left Kan extension from
these pairs. -/
@[expose] def IsStrictlyAssociated (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C) : Prop :=
  smallNerveMap strictInclusion ≫ F = smallNerveMap strictToSimplex ≫ X ∧
    IsPointwiseLeftKan (smallProperty fun a : strictPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F

private theorem isLeftKanAt_shiftPairs_iff (F' : smallNerve.{u} strictPairs.FullSubcategory ⟶ C)
    (d : skeletalPairs.FullSubcategory) :
    IsLeftKanAt (fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree)
        (smallNerveMap shiftPairs ≫ F') d ↔
      IsLeftKanAt (fun a : strictPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F'
        (shiftPairs.obj d) := by
  refine isLeftKanAt_comp_iff_of_full (r := shiftPairs)
    (P' := fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree)
    (P := fun a : strictPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) (fun _ h ↦ h) (fun y hy _ ↦ ?_) F'
  obtain ⟨⟨_ | n, a⟩, h⟩ := y
  · have h₀ : (0 : ℤ) ≤ augmentedSimplexDegree a.unop := hy
    have h₁ : augmentedSimplexDegree a.unop < ((0 : ℕ) : ℤ) := h
    lia
  · exact ⟨⟨(n, a), Int.lt_add_one_iff.1 h⟩, hy, rfl⟩

/-- The restriction of a strictly associated functor along `(n, [m]) ↦ (n + 1, [m])` is
associated. -/
theorem IsStrictlyAssociated.isAssociated (h : IsStrictlyAssociated X F') :
    IsAssociated X (smallNerveMap shiftPairs ≫ F') :=
  ⟨congrArg (smallNerveMap shiftNonemptyPairs ≫ ·) h.1,
    isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ (isLeftKanAt_shiftPairs_iff F' d).2 (h.2 _)⟩

/-- A functor is associated to `X` if and only if it is the restriction of a strictly associated
functor. -/
theorem isAssociated_iff_exists (hC : IsPointed C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) :
    IsAssociated X F ↔ ∃ F', IsStrictlyAssociated X F' ∧ smallNerveMap shiftPairs ≫ F' = F := by
  refine ⟨fun h ↦ ?_, fun ⟨F', h, e⟩ ↦ e ▸ h.isAssociated⟩
  obtain ⟨z, hz⟩ := hC
  obtain ⟨F', rfl, hF'⟩ := isFullInclusion_shiftPairs.exists_isPointwiseLeftKan F fun d hd ↦
    hasColimitAt_of_isEmpty (fun y hy ↦ ⟨fun f ↦
      hd (le_trans (show 1 ≤ _ from hy) (leOfHom (ULift.down f).hom.1))⟩) hz.1 F
  refine ⟨F', ⟨(cancel_epi (smallNerveMap shiftNonemptyPairs)).1 h.1, ?_⟩, rfl⟩
  refine (isPointwiseLeftKan_smallProperty_iff_of_le (fun a ha ↦ ?_) fun d hd ↦ ?_).1 hF'
  · exact Int.ofNat_lt.1 (lt_of_le_of_lt ha a.property)
  · obtain ⟨⟨_ | n, a⟩, h'⟩ := d
    · exact absurd hd (Nat.not_succ_le_zero _)
    · exact (isLeftKanAt_shiftPairs_iff F' ⟨(n, a), Int.lt_add_one_iff.1 h'⟩).1 (h.2 _)

/-- The filtered object of a strictly associated functor begins with a zero object. -/
theorem IsStrictlyAssociated.isZero (hC : IsPointed C) (h : IsStrictlyAssociated X F') :
    LeanFormalizations.Quasicategories.IsZero C
      ((smallNerveMap strictRow ≫ F').app _ (nerveVertex (AsSmall.up.obj 0 : AsSmall.{u} ℕ))) := by
  refine Pointed.isZero_of_isInitial hC (isInitial_of_isEmpty
    (d := AsSmall.up.obj (strictRow.obj 0)) (fun y hy ↦ ⟨fun f ↦ ?_⟩) h.2)
  exact absurd (lt_of_le_of_lt hy (lt_of_lt_of_le (ULift.down y).property
    (Int.ofNat_le.2 (leOfHom (ULift.down f).hom.1)))) (lt_irrefl _)

end HigherAlgebra.FilteredObjects
