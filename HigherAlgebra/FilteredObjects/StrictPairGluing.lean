module

public import HigherAlgebra.FilteredObjects.ShiftedStages
public import HigherAlgebra.FilteredObjects.SkeletonColimits
-- The statement that `shiftPairs` is the inclusion of a full subcategory is not public.
import all HigherAlgebra.FilteredObjects.ShiftedStages
import HigherAlgebra.Nerve.SmallKanExtensions
import HigherAlgebra.Stable.ColimitsOfCofiberDiagrams
import HigherToposTheory.Chapter1.ReedyStage.Filtration
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Gluing diagrams on the pairs `(n, [m])` with `m < n`

The category of the pairs `(n, [m])` with `-1 ≤ m < n` has two full subcategories. One of them
consists of the pairs `(n + 1, [m])` with `m ≤ n`, and the other one of the pairs `(n, [-1])`. Their
intersection consists of the pairs `(n + 1, [-1])`. Every chain of pairs lies in one of the two
subcategories, because `(0, [-1])` is the only pair with first entry `0`, and because there are no
maps from `[-1]` to `[m]` in the opposite category for `m ≥ 0`. So the nerve is the pushout of the
two nerves.

Hence functors and homotopies on all pairs can be glued from the two parts
(`exists_homotopy_strictPairs`). We use this to extend a functor `F` associated to a simplicial
object by a sequence that begins with a zero object. The result is strictly associated to the
simplicial object (`IsAssociated.exists_isStrictlyAssociated`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsPointed IsZero simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

private instance : strictRow.Full := ⟨fun f ↦
  ⟨homOfLE (leOfHom f.hom.1), pairs_hom_ext
    (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))⟩⟩

private instance : strictRow.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩

private theorem strictRow_injective : Function.Injective strictRow.obj :=
  fun _ _ e ↦ congrArg (fun z ↦ z.obj.1) e

private theorem exists_strictRow_obj_eq {a b : strictPairs.FullSubcategory} (f : a ⟶ b)
    (h : ¬ 1 ≤ a.obj.1) : ∃ n, strictRow.obj n = b := by
  obtain ⟨⟨n, ⟨a⟩⟩, ha⟩ := a
  obtain ⟨⟨n', ⟨b⟩⟩, hb⟩ := b
  obtain rfl : n = 0 := by simpa using h
  rcases a with a | _
  · exact absurd ha (by simp [AugmentedPairs.degree, augmentedSimplexDegree])
  rcases b with b | _
  · exact (WithInitial.false_of_to_star f.hom.2.unop).elim
  · exact ⟨n', rfl⟩

private theorem exists_shiftPairs_or_strictRow {n : ℕ}
    (x : ComposableArrows (AsSmall.{u} strictPairs.FullSubcategory) n) :
    (∀ i, ∃ y, (smallFunctor.{u} shiftPairs).obj y = x.obj i) ∨
      ∀ i, ∃ y, (smallFunctor.{u} strictRow).obj y = x.obj i := by
  by_cases h : 1 ≤ (AsSmall.down.obj (x.obj 0)).obj.1
  · refine .inl fun i ↦ ?_
    have h₁ : 1 ≤ (AsSmall.down.obj (x.obj i)).obj.1 :=
      h.trans (leOfHom (AsSmall.down.map (x.map (homOfLE i.zero_le))).hom.1)
    generalize x.obj i = z at h₁ ⊢
    obtain ⟨⟨⟨_ | n, a⟩, h'⟩⟩ := z
    · exact absurd h₁ (Nat.not_succ_le_zero _)
    · exact ⟨AsSmall.up.obj ⟨(n, a), Int.lt_add_one_iff.1 h'⟩, rfl⟩
  · refine .inr fun i ↦ ?_
    obtain ⟨m, hm⟩ := exists_strictRow_obj_eq (AsSmall.down.map (x.map (homOfLE i.zero_le))) h
    exact ⟨AsSmall.up.obj m, congrArg AsSmall.up.obj hm⟩

/-- The nerve of the pairs `(n, [m])` with `m < n` is the pushout of the nerve of the pairs
`(n, [-1])` and the nerve of the shifted pairs. -/
private theorem isPushout_strictRow_shiftPairs :
    IsPushout (smallNerveMap.{u} succFunctor) (smallNerveMap row) (smallNerveMap strictRow)
      (smallNerveMap shiftPairs) := by
  have h₁ : IsFullInclusion (smallFunctor.{u} strictRow) (smallProperty fun a ↦ ∃ n, _ = a) :=
    isFullInclusion_smallFunctor strictRow_injective fun _ ↦ Iff.rfl
  have h₂ := isFullInclusion_shiftPairs.{u}
  have := h₁.full; have := h₁.faithful; have := h₂.full; have := h₂.faithful
  have m₁ := ReedyStage.mono_nerveMap_of_obj_injective _ h₁.injective
  have m₂ := ReedyStage.mono_nerveMap_of_obj_injective _ h₂.injective
  have hw : smallNerveMap.{u} succFunctor ≫ smallNerveMap strictRow =
      smallNerveMap row ≫ smallNerveMap shiftPairs := rfl
  refine .of_forall_isPushout_app fun n ↦ ?_
  refine Types.isPushout_of_isPullback_of_mono'
    ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩) ?_ ?_
  · rw [← NatTrans.comp_app, hw, NatTrans.comp_app]
  · have : (smallFunctor.{u} succFunctor).Faithful := ⟨fun _ ↦ ULift.ext (Subsingleton.elim _ _)⟩
    have := ReedyStage.mono_nerveMap_of_obj_injective (smallFunctor.{u} succFunctor)
      fun x y e ↦ ULift.ext (Nat.succ.inj (congrArg ULift.down e))
    exact fun x y h ↦ (mono_iff_injective ((smallNerveMap succFunctor).app n)).1 inferInstance h.1
  · intro (x : ComposableArrows _ _) (y : ComposableArrows _ _) h
    let z : ComposableArrows (AsSmall.{u} ℕ) n.unop.len :=
      y ⋙ AsSmall.down ⋙ skeletalPairs.ι ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up
    have hx : (smallNerveMap succFunctor).app n z = x := by
      have h' : (x ⋙ smallFunctor strictRow) ⋙ AsSmall.down ⋙ strictPairs.ι ⋙
          CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up =
        (y ⋙ smallFunctor shiftPairs) ⋙ AsSmall.down ⋙ strictPairs.ι ⋙
          CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up :=
        congrArg (fun z : ComposableArrows _ _ ↦ z ⋙ AsSmall.down ⋙ strictPairs.ι ⋙
          CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up) h
      exact h'.symm
    refine ⟨z, hx, (mono_iff_injective ((smallNerveMap shiftPairs).app n)).1 inferInstance ?_⟩
    exact (ConcreteCategory.congr_hom (congr_app hw n) z).symm.trans
      ((congrArg ((smallNerveMap strictRow).app n) hx).trans h)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain h | h := exists_shiftPairs_or_strictRow (n := n.unop.len) x
    · let z := ReedyStage.liftChainOfFull (smallFunctor.{u} shiftPairs) x _
        fun i ↦ (h i).choose_spec
      exact .inr ⟨z.1, z.2⟩
    · let z := ReedyStage.liftChainOfFull (smallFunctor.{u} strictRow) x _
        fun i ↦ (h i).choose_spec
      exact .inl ⟨z.1, z.2⟩
  · exact fun x y _ _ h ↦ (mono_iff_injective ((smallNerveMap shiftPairs).app n)).1 inferInstance h

variable {C : SSet.{u}} {F' F'' : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}

/-- Homotopies on the shifted pairs and on the pairs `(n, [-1])` which agree on the intersection
give a homotopy on all pairs. -/
theorem exists_homotopy_strictPairs
    (α : SSet.Homotopy (smallNerveMap shiftPairs ≫ F') (smallNerveMap shiftPairs ≫ F''))
    (γ : SSet.Homotopy (smallNerveMap strictRow ≫ F') (smallNerveMap strictRow ≫ F''))
    (h : smallNerveMap succFunctor ▷ Δ[1] ≫ γ.h = smallNerveMap row ▷ Δ[1] ≫ α.h) :
    ∃ β : SSet.Homotopy F' F'', smallNerveMap shiftPairs ▷ Δ[1] ≫ β.h = α.h ∧
      smallNerveMap strictRow ▷ Δ[1] ≫ β.h = γ.h := by
  have po := isPushout_strictRow_shiftPairs.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  have h₁ := po.inl_desc γ.h α.h h
  have h₂ := po.inr_desc γ.h α.h h
  have h₃ : SSet.ι₀ ≫ po.desc γ.h α.h h = F' := isPushout_strictRow_shiftPairs.hom_ext
    ((congrArg (SSet.ι₀ ≫ ·) h₁).trans γ.h₀) ((congrArg (SSet.ι₀ ≫ ·) h₂).trans α.h₀)
  have h₄ : SSet.ι₁ ≫ po.desc γ.h α.h h = F'' := isPushout_strictRow_shiftPairs.hom_ext
    ((congrArg (SSet.ι₁ ≫ ·) h₁).trans γ.h₁) ((congrArg (SSet.ι₁ ≫ ·) h₂).trans α.h₁)
  exact ⟨simplicialHomotopyOfCylinder _ h₃ h₄, h₂, h₁⟩

variable [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}

/-- A functor whose restriction to the shifted pairs is associated to `X` is strictly associated to
`X` if its value at `(0, [-1])` is a zero object. -/
private theorem IsAssociated.isStrictlyAssociated
    (h : IsAssociated X (smallNerveMap shiftPairs ≫ F'))
    (h₀ : IsZero C (F'.app _ (nerveVertex (AsSmall.up.obj (strictRow.obj 0))))) :
    IsStrictlyAssociated X F' := by
  obtain ⟨F'', h', e⟩ := (isAssociated_iff_exists ⟨_, h₀⟩ _).1 h
  refine ⟨Eq.trans ?_ h'.1, isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ ?_⟩
  · ext n x
    have hx (i) : ∃ y, (smallFunctor.{u} shiftPairs).obj y =
        (x ⋙ smallFunctor strictInclusion : ComposableArrows _ n.unop.len).obj i := by
      change ∃ y, _ = (smallFunctor strictInclusion).obj (x.obj i)
      generalize x.obj i = z
      obtain ⟨⟨⟨_ | n, a⟩, h⟩⟩ := z
      · exact absurd h (Nat.not_lt_zero _)
      · exact ⟨AsSmall.up.obj ⟨(n, simplexInclusion.obj a),
          Int.ofNat_le.2 (Nat.le_of_lt_succ h)⟩, rfl⟩
    have := isFullInclusion_shiftPairs.{u}.full
    let z := ReedyStage.liftChainOfFull (smallFunctor.{u} shiftPairs)
      (x ⋙ smallFunctor strictInclusion) _ fun i ↦ (hx i).choose_spec
    have hz : (smallNerveMap shiftPairs).app n z.1 = (smallNerveMap strictInclusion).app n x := z.2
    refine (congrArg (F'.app n) hz).symm.trans (Eq.trans ?_ (congrArg (F''.app n) hz))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e n) z.1).symm
  · obtain ⟨⟨_ | n, a⟩, hd⟩ := d
    · let E : ObjectProperty strictPairs.FullSubcategory := fun a ↦ a.obj.1 = 0
      refine (isLeftKanAt_comp_iff_of_full (r := E.ι) (e := ⟨⟨(0, a), hd⟩, rfl⟩)
        (P' := fun a ↦ 0 ≤ a.obj.obj.degree) (fun _ h ↦ h) (fun y hy f ↦ ?_) F').1
          (isLeftKanAt_of_isZero fun a ↦ ?_)
      · exact ⟨⟨y, Nat.le_zero.1 (leOfHom f.hom.1)⟩, hy, rfl⟩
      · obtain ⟨⟨⟨n, a⟩, hd⟩, hn⟩ := a
        obtain rfl : n = 0 := hn
        obtain ⟨m, hm⟩ := exists_strictRow_obj_eq (𝟙 ⟨(0, a), hd⟩) (by simp)
        obtain rfl : m = 0 := congrArg (fun z ↦ z.obj.1) hm
        exact (congrArg (fun z ↦ IsZero C (F'.app _ (nerveVertex (AsSmall.up.obj z)))) hm).mp h₀
    · refine (isLeftKanAt_comp_iff_of_full (r := shiftPairs)
        (e := ⟨(n, a), Int.lt_add_one_iff.1 hd⟩)
        (P' := fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) (fun _ h ↦ h)
          (fun y hy _ ↦ ?_) F').1 (isPointwiseLeftKan_iff_isLeftKanAt.1 h.2 _)
      obtain ⟨⟨_ | n, a⟩, h'⟩ := y
      · exact absurd (lt_of_le_of_lt hy h') (lt_irrefl _)
      · exact ⟨⟨(n, a), Int.lt_add_one_iff.1 h'⟩, hy, rfl⟩

/-- Let `F` be associated to `X`, and let `E` be a sequence which begins with a zero object and
whose later terms are the values `F(n, [-1])`. Then `F` is the restriction of a strictly associated
functor whose value at `(n, [-1])` is `E n`. -/
theorem IsAssociated.exists_isStrictlyAssociated
    {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C} (hF : IsAssociated X F)
    {E : smallNerve.{u} ℕ ⟶ C} (hE : smallNerveMap succFunctor ≫ E = smallNerveMap row ≫ F)
    (h₀ : IsZero C (E.app _ (nerveVertex (AsSmall.up.obj 0)))) : ∃ F', IsStrictlyAssociated X F' ∧
      smallNerveMap shiftPairs ≫ F' = F ∧ smallNerveMap strictRow ≫ F' = E := by
  have po := isPushout_strictRow_shiftPairs.{u}
  have h₁ := po.inl_desc _ _ hE
  have h₂ := po.inr_desc _ _ hE
  refine ⟨po.desc _ _ hE, IsAssociated.isStrictlyAssociated (h₂.symm ▸ hF) ?_, h₂, h₁⟩
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj 0))
  refine (congrArg (IsZero C) (Eq.trans ?_ h₃)).mpr h₀
  exact congrArg ((po.desc _ _ hE).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end HigherAlgebra.FilteredObjects
