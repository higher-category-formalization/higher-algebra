module

public import HigherAlgebra.FilteredObjects.LastStage
public import HigherAlgebra.FilteredObjects.SkeletonColimits
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Nerve.ConeExtension
import HigherAlgebra.Nerve.SmallKanExtensions

/-!
# The geometric realization and the colimit of the filtered object

Let `F` be the functor on the pairs `(n, [m])` with `-1 ≤ m ≤ n` which is associated to a simplicial
object `X`. We show that `X` has a geometric realization if and only if its filtered object
`n ↦ F(n, [-1])` has a colimit, and that both are given by the same object.

We add the pairs `(∞, [m])` with `-1 ≤ m`. A cone `V` on `X` and a cone `d` on the filtered object
are compatible (`IsCompatible`) if there is a functor `E` on the larger category which extends `F`,
which is given by `X` on the pairs with `0 ≤ m`, and which has the restrictions `V` to the pairs
`(∞, [m])` and `d` to the pairs `(n, [-1])`.

* `IsAssociated.exists_isCompatible_of_augmented` and
  `IsAssociated.exists_isCompatible_of_sequence`: every cone of one kind has a compatible cone of
  the other kind.
* `IsCompatible.isRealization_iff`: for compatible cones, `V` is a colimit cone if and only if `d`
  is a colimit cone.
* `IsAssociated.exists_isRealization_iff`: one colimit exists if and only if the other exists.

To find `E` we first extend the two given functors to the union of their domains with one cone
point, and then we glue left Kan extensions. For the comparison, both conditions say that the value
of `E` at `(∞, [-1])` is the colimit over all other pairs.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### The pairs with a last stage -/

/-- The pairs `(n, [m])` with `-1 ≤ m ≤ n`, where `n` is a natural number or `∞`. -/
abbrev skeletalPairsTop : ObjectProperty (WithTop ℕ × AugmentedSimplexCategoryᵒᵖ) := fun a ↦
  ∀ n : ℕ, a.1 = n → augmentedSimplexDegree a.2.unop ≤ n

/-- The inclusion of the pairs with finite `n`. -/
@[expose] def finiteSkeletalPairs :
    skeletalPairs.FullSubcategory ⥤ skeletalPairsTop.FullSubcategory :=
  skeletalPairsTop.lift (skeletalPairs.ι ⋙ natToTop.prod (𝟭 _)) fun a _ h ↦
    (show a.obj.degree ≤ a.obj.1 from a.property).trans_eq
      (congrArg Nat.cast (WithTop.coe_injective h))

/-- The inclusion of the pairs `(n, [m])` with `0 ≤ m`. -/
@[expose] def nonemptyInclusionTop :
    nonemptyPairsTop.FullSubcategory ⥤ skeletalPairsTop.FullSubcategory :=
  skeletalPairsTop.lift (nonemptyPairsTop.ι ⋙ (𝟭 (WithTop ℕ)).prod simplexInclusion) fun a n h ↦
    Int.ofNat_le.2 (a.property n h)

/-- The inclusion of the pairs `(n, [-1])`. -/
@[expose] def emptyRowTop : WithTop ℕ ⥤ skeletalPairsTop.FullSubcategory :=
  skeletalPairsTop.lift (Functor.prod' (𝟭 _) ((Functor.const _).obj (op WithInitial.star)))
    fun _ n _ ↦ (by lia : (-1 : ℤ) ≤ n)

/-- The inclusion of the pairs `(∞, [m])`. -/
@[expose] def lastSkeletalStage :
    AugmentedSimplexCategoryᵒᵖ ⥤ skeletalPairsTop.FullSubcategory :=
  skeletalPairsTop.lift (Functor.prod' ((Functor.const _).obj ⊤) (𝟭 _)) fun _ _ h ↦
    (WithTop.top_ne_coe h).elim

variable {C : SSet.{u}}

/-- The cone `V` on the simplicial object `X` and the cone `d` on the filtered object
`n ↦ F(n, [-1])` are compatible if they are restrictions of one functor on the pairs `(n, [m])` with
`n ≤ ∞` which extends `F` and is given by `X` on the pairs with `0 ≤ m`. -/
@[expose] def IsCompatible (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C)
    (V : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C) (d : smallNerve.{u} (WithTop ℕ) ⟶ C) :
    Prop :=
  ∃ E : smallNerve.{u} skeletalPairsTop.FullSubcategory ⟶ C,
    smallNerveMap finiteSkeletalPairs ≫ E = F ∧
      smallNerveMap nonemptyInclusionTop ≫ E = smallNerveMap toSimplexTop ≫ X ∧
        smallNerveMap lastSkeletalStage ≫ E = V ∧ smallNerveMap emptyRowTop ≫ E = d

private theorem hom_ext {x y : skeletalPairsTop.FullSubcategory} {f g : x ⟶ y}
    (h : f.hom.2 = g.hom.2) : f = g :=
  ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) h)

private theorem star_hom_ext {a : AugmentedSimplexCategoryᵒᵖ} (f g : a ⟶ op WithInitial.star) :
    f = g :=
  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)

private abbrev toStar (a : AugmentedSimplexCategoryᵒᵖ) : a ⟶ op WithInitial.star :=
  (WithInitial.starInitial.to a.unop).op

private theorem top_mem (a : AugmentedSimplexCategoryᵒᵖ) : skeletalPairsTop (⊤, a) := fun _ h ↦
  (WithTop.top_ne_coe h).elim

/-- The pair `(∞, [-1])`. -/
private abbrev conePoint : skeletalPairsTop.FullSubcategory := ⟨(⊤, op WithInitial.star), top_mem _⟩

private theorem eq_star {a : AugmentedSimplexCategoryᵒᵖ} (h : ¬ 0 ≤ augmentedSimplexDegree a.unop) :
    a = op WithInitial.star :=
  Opposite.unop_injective (eq_star_of_degree_neg h)

private theorem eq_star_of_hom {a : AugmentedSimplexCategoryᵒᵖ} (f : op WithInitial.star ⟶ a) :
    a = op WithInitial.star := by
  obtain ⟨a⟩ := a
  cases a with
  | star => rfl
  | of a => exact PEmpty.elim f.unop

/-! ### Properties of pairs -/

/-- The pairs with finite `n`. -/
private abbrev IsFinite : ObjectProperty skeletalPairsTop.FullSubcategory := fun a ↦ a.obj.1 ≠ ⊤

/-- The pairs with `0 ≤ m`. -/
private abbrev IsNonempty : ObjectProperty skeletalPairsTop.FullSubcategory := fun a ↦
  0 ≤ augmentedSimplexDegree a.obj.2.unop

private instance : finiteSkeletalPairs.Full := ⟨fun f ↦
  ⟨ObjectProperty.homMk (homOfLE (WithTop.coe_le_coe.1 (leOfHom f.hom.1)), f.hom.2), hom_ext rfl⟩⟩

private instance : finiteSkeletalPairs.Faithful := ⟨fun h ↦
  pairs_hom_ext (congrArg (fun z ↦ z.hom.2) h)⟩

private theorem isFullInclusion_finiteSkeletalPairs :
    IsFullInclusion (smallFunctor.{u} finiteSkeletalPairs) (smallProperty IsFinite) := by
  refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨n, a⟩, h⟩ := x
    obtain ⟨⟨m, b⟩, h'⟩ := y
    obtain rfl : n = m := WithTop.coe_injective (congrArg (fun z ↦ z.obj.1) e)
    obtain rfl : a = b := congrArg (fun z ↦ z.obj.2) e
    rfl
  · obtain ⟨⟨n, a⟩, h⟩ := x
    cases n with
    | top => exact absurd rfl hx
    | coe n => exact ⟨⟨(n, a), h n rfl⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact WithTop.coe_ne_top

private instance : nonemptyInclusionTop.Full := ⟨fun f ↦
  ⟨ObjectProperty.homMk (f.hom.1, simplexInclusion.preimage f.hom.2), hom_ext
    (simplexInclusion.map_preimage f.hom.2)⟩⟩

private instance : nonemptyInclusionTop.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
  (Prod.ext (Subsingleton.elim _ _)
    (simplexInclusion.map_injective (congrArg (fun z ↦ z.hom.2) h)))⟩

private theorem isFullInclusion_nonemptyInclusionTop :
    IsFullInclusion (smallFunctor.{u} nonemptyInclusionTop) (smallProperty IsNonempty) := by
  refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨n, ⟨a⟩⟩, h⟩ := x
    obtain ⟨⟨m, ⟨b⟩⟩, h'⟩ := y
    obtain rfl : n = m := congrArg (fun z ↦ z.obj.1) e
    obtain rfl : a = b := WithInitial.of.inj (congrArg (fun z ↦ z.obj.2.unop) e)
    rfl
  · obtain ⟨⟨n, a⟩, h⟩ := x
    obtain ⟨a, rfl⟩ := exists_simplexInclusion_obj_eq hx
    exact ⟨⟨(n, a), fun k hk ↦ Int.ofNat_le.1 (h k hk)⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Int.natCast_nonneg _

private theorem injective_and_iff {A D : Type} [SmallCategory A] [SmallCategory D] {j : A ⥤ D}
    {P : ObjectProperty D} (h : IsFullInclusion (smallFunctor.{0} j) (smallProperty P)) :
    Function.Injective j.obj ∧ ∀ d, P d ↔ ∃ a, j.obj a = d :=
  ⟨fun _ _ e ↦ congrArg ULift.down (h.injective (ULift.ext e)), fun d ↦
    (h.property_iff (AsSmall.up.obj d)).trans ⟨fun ⟨a, ha⟩ ↦ ⟨ULift.down a, congrArg ULift.down ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨AsSmall.up.obj a, ULift.ext ha⟩⟩⟩

/-! ### Extension of the cones -/

/-- The pairs with `0 ≤ m` and the pairs with `n = ∞`. -/
private abbrev P₁ : ObjectProperty skeletalPairsTop.FullSubcategory := fun a ↦
  a.obj.1 = ⊤ ∨ 0 ≤ augmentedSimplexDegree a.obj.2.unop

/-- The pairs with finite `n` and the pair `(∞, [-1])`. -/
private abbrev P₂ : ObjectProperty skeletalPairsTop.FullSubcategory := fun a ↦
  a.obj.1 ≠ ⊤ ∨ ¬ 0 ≤ augmentedSimplexDegree a.obj.2.unop

private theorem isConeInclusion_simplexInclusion :
    IsConeInclusion simplexInclusion (op WithInitial.star) where
  full := inferInstance
  faithful := inferInstance
  injective _ _ h := Opposite.unop_injective (WithInitial.of.inj (congrArg Opposite.unop h))
  ne_iff d := by
    refine ⟨fun h ↦ exists_simplexInclusion_obj_eq (by_contra fun h' ↦ h (eq_star h')), ?_⟩
    rintro ⟨a, rfl⟩ h
    exact absurd (congrArg (fun z : AugmentedSimplexCategoryᵒᵖ ↦ augmentedSimplexDegree z.unop) h)
      (Int.natCast_nonneg a.unop.len |>.trans_lt' (by decide)).ne'
  unique d := ⟨⟨⟨toStar d⟩, fun _ ↦ star_hom_ext _ _⟩⟩
  eq_of_hom _ f := eq_star_of_hom f

private theorem isConeInclusion_natToTop : IsConeInclusion natToTop ⊤ where
  full := ⟨fun f ↦ ⟨homOfLE (WithTop.coe_le_coe.1 (leOfHom f)), Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  injective := WithTop.coe_injective
  ne_iff _ := WithTop.ne_top_iff_exists
  unique _ := ⟨⟨⟨homOfLE le_top⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  eq_of_hom _ f := top_le_iff.1 (leOfHom f)

/-- A full subcategory of the pairs which contains `(∞, [-1])` is the cone on the other objects. -/
private theorem isConeInclusion_lift {P : ObjectProperty skeletalPairsTop.FullSubcategory}
    {A : Type} [SmallCategory A] {j : A ⥤ skeletalPairsTop.FullSubcategory} [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) (hP : ∀ a, P (j.obj a)) (h : P conePoint)
    (hne : ∀ d, P d → (d ≠ conePoint ↔ ∃ a, j.obj a = d)) :
    IsConeInclusion (P.lift j hP) ⟨conePoint, h⟩ where
  full := inferInstance
  faithful := inferInstance
  injective _ _ e := hj (congrArg (fun z ↦ z.obj) e)
  ne_iff d := by
    obtain ⟨d, hd⟩ := d
    refine Iff.trans (not_congr ⟨fun e ↦ ?_, fun e ↦ ?_⟩) ((hne d hd).trans (exists_congr fun a ↦
      ⟨fun e ↦ ObjectProperty.FullSubcategory.ext e, fun e ↦ ?_⟩))
    · exact congrArg (fun z : P.FullSubcategory ↦ z.obj) e
    · exact ObjectProperty.FullSubcategory.ext e
    · exact congrArg (fun z : P.FullSubcategory ↦ z.obj) e
  unique d := ⟨⟨⟨ObjectProperty.homMk (ObjectProperty.homMk (homOfLE le_top, toStar _))⟩, fun _ ↦
    ObjectProperty.hom_ext _ (hom_ext (star_hom_ext _ _))⟩⟩
  eq_of_hom d f := ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
    (Prod.ext (top_le_iff.1 (leOfHom f.hom.hom.1)) (eq_star_of_hom f.hom.hom.2)))

variable [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}
  {V : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C} {d : smallNerve.{u} (WithTop ℕ) ⟶ C}

/-- Every cone on `X` has a compatible cone on the filtered object of `X`. -/
theorem IsAssociated.exists_isCompatible_of_augmented (hF : IsAssociated X F)
    (hV : smallNerveMap simplexInclusion ≫ V = X) : ∃ d, IsCompatible X F V d := by
  have hj : IsConeInclusion (P₁.lift nonemptyInclusionTop fun _ ↦ .inr (Int.natCast_nonneg _))
      ((P₁.lift lastSkeletalStage fun _ ↦ .inl rfl).obj (op WithInitial.star)) := by
    have h := injective_and_iff isFullInclusion_nonemptyInclusionTop
    refine isConeInclusion_lift h.1 _ _ fun d hd ↦ Iff.trans ⟨fun hne ↦ ?_, ?_⟩ (h.2 d)
    · refine by_contra fun h₀ ↦ hne ?_
      exact ObjectProperty.FullSubcategory.ext (Prod.ext (hd.resolve_right h₀) (eq_star h₀))
    · rintro h₀ rfl
      exact absurd h₀ (show ¬ (0 : ℤ) ≤ -1 by decide)
  have : lastStage.Faithful := ⟨fun h ↦ congrArg (fun z ↦ z.hom.2) h⟩
  obtain ⟨W, hW, hW'⟩ := exists_extension_of_isConeInclusion (f := lastStage)
    isConeInclusion_simplexInclusion hj rfl (fun _ _ h ↦ congrArg (fun z ↦ z.obj.2) h)
    (fun x ↦ ⟨x.obj.2, ObjectProperty.homMk (homOfLE le_top, 𝟙 _), fun b η ↦ ⟨η.hom.2,
      ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)), fun k hk ↦
        (Category.id_comp k).symm.trans (congrArg (fun z ↦ z.hom.2) hk)⟩⟩)
    (smallNerveMap toSimplexTop ≫ X) V (by rw [hV]; rfl)
  obtain ⟨E, hE, hE'⟩ := isFullInclusion_finiteSkeletalPairs.exists_extension
    (e := smallFunctor (P₁.lift (finitePairs ⋙ nonemptyInclusionTop) fun _ ↦
      .inr (Int.natCast_nonneg _)))
    (isFullInclusion_ι P₁) isFullInclusion_nonemptyInclusion
    (fun x ↦ ⟨fun h ↦ .inr h, fun h ↦ h.resolve_left WithTop.coe_ne_top⟩) rfl
    (fun x ↦ (em ((ULift.down x).obj.1 = ⊤)).symm.imp_right .inl)
    (fun x y _ _ f h ↦ WithTop.coe_ne_top (top_le_iff.1 (h.symm.trans_le
      (leOfHom (ULift.down f).hom.1))))
    (hF.1.trans (congrArg (smallNerveMap finitePairs ≫ ·) hW).symm) hF.2
  refine ⟨_, E, hE, ?_, ?_, rfl⟩
  · rw [← hW, ← hE']; rfl
  · rw [← hW', ← hE']; rfl

/-- Every cone on the filtered object of `X` has a compatible cone on `X`. -/
theorem IsAssociated.exists_isCompatible_of_sequence (hF : IsAssociated X F)
    (hd : smallNerveMap natToTop ≫ d = smallNerveMap row ≫ F) : ∃ V, IsCompatible X F V d := by
  have hj : IsConeInclusion (P₂.lift finiteSkeletalPairs fun _ ↦ .inl WithTop.coe_ne_top)
      ((P₂.lift emptyRowTop fun _ ↦
      .inr (show ¬ (0 : ℤ) ≤ -1 by decide)).obj ⊤) := by
    have h := injective_and_iff isFullInclusion_finiteSkeletalPairs
    refine isConeInclusion_lift h.1 _ _ fun d hd ↦ Iff.trans ⟨fun hne ↦ ?_, ?_⟩ (h.2 d)
    · refine fun h₀ ↦ hne ?_
      exact ObjectProperty.FullSubcategory.ext
        (Prod.ext h₀ (eq_star (hd.resolve_left (not_not.2 h₀))))
    · rintro h₀ rfl
      exact h₀ rfl
  obtain ⟨W, hW, hW'⟩ := exists_extension_of_isConeInclusion (f := row)
    isConeInclusion_natToTop hj rfl (fun _ _ h ↦ congrArg (fun z ↦ z.obj.1) h)
    (fun x ↦ ⟨x.obj.1, ObjectProperty.homMk (𝟙 _, toStar _), fun b η ↦ ⟨η.hom.1,
      pairs_hom_ext (star_hom_ext _ _), fun _ _ ↦ Subsingleton.elim _ _⟩⟩)
    F d hd.symm
  obtain ⟨E, hE, hE'⟩ := isFullInclusion_nonemptyInclusionTop.exists_extension
    (e := smallFunctor (P₂.lift (nonemptyInclusion ⋙ finiteSkeletalPairs) fun _ ↦
      .inl WithTop.coe_ne_top))
    (isFullInclusion_ι P₂) isFullInclusion_finitePairs
    (fun x ↦ ⟨fun h ↦ .inl h, fun h ↦ h.resolve_right (not_not.2 (Int.natCast_nonneg _))⟩) rfl
    (fun x ↦ (em (0 ≤ augmentedSimplexDegree (ULift.down x).obj.2.unop)).imp_right .inr)
    (fun x y _ _ f ↦ by_contra fun h ↦ by
      obtain ⟨⟨⟨n, a⟩, q⟩⟩ := y
      obtain rfl := eq_star h
      exact PEmpty.elim (ULift.down f).hom.2.unop)
    (hF.1.symm.trans (congrArg (smallNerveMap nonemptyInclusion ≫ ·) hW).symm)
    ((isConstantTop_iff_left _).1 (isConstantTop_toSimplexTop X)).1
  refine ⟨_, E, ?_, hE, rfl, ?_⟩
  · rw [← hW, ← hE']; rfl
  · rw [← hW', ← hE']; rfl

/-! ### Comparison of the colimits -/

variable {E : smallNerve.{u} skeletalPairsTop.FullSubcategory ⟶ C}

/-- The value of `E` at `(∞, [-1])` is a colimit over the pairs with `0 ≤ m` if and only if it is a
colimit over the pairs with finite `n`. -/
private theorem isLeftKanAt_conePoint_iff
    (h₁ : IsPointwiseLeftKan (smallProperty fun a : skeletalPairs.FullSubcategory ↦
      0 ≤ a.obj.degree) (smallNerveMap finiteSkeletalPairs ≫ E))
    (h₂ : IsPointwiseLeftKan (smallProperty finiteStages)
      (smallNerveMap nonemptyInclusionTop ≫ E)) :
    IsLeftKanAt IsNonempty E conePoint ↔ IsLeftKanAt IsFinite E conePoint := by
  let Q : ObjectProperty skeletalPairsTop.FullSubcategory := fun a ↦ IsNonempty a ∨ IsFinite a
  have k₁ (a) (ha : IsFinite a) : IsLeftKanAt IsNonempty E a := by
    obtain ⟨a, rfl⟩ := ((injective_and_iff isFullInclusion_finiteSkeletalPairs).2 a).1 ha
    refine (isLeftKanAt_comp_iff_of_full (fun _ hz ↦ hz) (fun y hy f ↦ ?_) E).1 (h₁ _)
    obtain ⟨y, rfl⟩ := ((injective_and_iff isFullInclusion_finiteSkeletalPairs).2 y).1 fun h ↦
      WithTop.coe_ne_top (top_le_iff.1 (h.symm.trans_le (leOfHom f.hom.1)))
    exact ⟨y, hy, rfl⟩
  have k₂ (a) (ha : IsNonempty a) : IsLeftKanAt IsFinite E a := by
    obtain ⟨a, rfl⟩ := ((injective_and_iff isFullInclusion_nonemptyInclusionTop).2 a).1 ha
    refine (isLeftKanAt_comp_iff_of_full (P' := finiteStages) (fun _ hz ↦ hz)
      (fun y hy f ↦ ?_) E).1 (h₂ _)
    obtain ⟨y, rfl⟩ := ((injective_and_iff isFullInclusion_nonemptyInclusionTop).2 y).1 <|
      by_contra fun h ↦ by
        obtain ⟨⟨n, b⟩, q⟩ := y
        obtain rfl := eq_star h
        exact PEmpty.elim f.hom.2.unop
    exact ⟨y, hy, rfl⟩
  have e (P : ObjectProperty skeletalPairsTop.FullSubcategory) (hP : P ≤ Q)
      (hk : ∀ a, Q a → IsLeftKanAt P E a) :
      IsLeftKanAt P E conePoint ↔ IsPointwiseLeftKan (smallProperty Q) E := by
    rw [isPointwiseLeftKan_smallProperty_iff_of_le hP hk, isPointwiseLeftKan_iff_isLeftKanAt]
    refine ⟨fun h a ↦ ?_, fun h ↦ h _⟩
    by_cases ha : Q a
    · exact hk a ha
    · obtain ⟨⟨n, b⟩, q⟩ := a
      obtain rfl : n = ⊤ := not_not.1 (not_or.1 ha).2
      obtain rfl := eq_star (not_or.1 ha).1
      exact h
  exact (e _ (fun _ ↦ .inl) fun a ha ↦ ha.elim (isLeftKanAt_of_property E) (k₁ a)).trans
    (e _ (fun _ ↦ .inr) fun a ha ↦ ha.elim (k₂ a) (isLeftKanAt_of_property E)).symm

/-- **The realization is the colimit of the filtered object.** Let the cones `V` on `X` and `d` on
the filtered object of `X` be compatible. Then `V` is a colimit cone if and only if `d` is a colimit
cone. -/
theorem IsCompatible.isRealization_iff (h : IsCompatible X F V d) (hF : IsAssociated X F) :
    IsRealization V X ↔ smallNerveMap natToTop ≫ d = smallNerveMap row ≫ F ∧
      IsPointwiseLeftKan (smallProperty (· ≠ ⊤)) d := by
  obtain ⟨E, hE, hX, rfl, rfl⟩ := h
  have hV : smallNerveMap simplexInclusion ≫ smallNerveMap lastSkeletalStage ≫ E = X :=
    congrArg (smallNerveMap lastStage ≫ ·) hX
  have hd : smallNerveMap natToTop ≫ smallNerveMap emptyRowTop ≫ E = smallNerveMap row ≫ F :=
    congrArg (smallNerveMap row ≫ ·) hE
  have e₁ : IsPointwiseLeftKan (smallProperty nonemptyOrdinals)
      (smallNerveMap lastSkeletalStage ≫ E) ↔ IsLeftKanAt IsNonempty E conePoint := by
    refine Iff.trans ?_ (isLeftKanAt_comp_iff (r := lastSkeletalStage) (P' := nonemptyOrdinals)
      (e := op WithInitial.star) (fun _ hz ↦ hz) (fun y hy f ↦ ?_) E)
    · rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
      refine ⟨fun h ↦ h _ (by decide), fun h a ha ↦ ?_⟩
      obtain rfl := eq_star ha
      exact h
    · exact ⟨y.obj.2, hy, ObjectProperty.homMk (homOfLE le_top, 𝟙 _), toStar _,
        hom_ext (star_hom_ext _ _), fun z _ g _ _ ↦ ⟨g.hom.2, ⟨hom_ext (Category.id_comp _),
          star_hom_ext _ _⟩, fun l hl ↦ (Category.id_comp l).symm.trans
            (congrArg (fun z ↦ z.hom.2) hl.1)⟩⟩
  have e₂ : IsPointwiseLeftKan (smallProperty (· ≠ ⊤)) (smallNerveMap emptyRowTop ≫ E) ↔
      IsLeftKanAt IsFinite E conePoint := by
    refine Iff.trans ?_ (isLeftKanAt_comp_iff (r := emptyRowTop) (P' := (· ≠ ⊤))
      (e := ⊤) (fun _ hz ↦ hz) (fun y hy f ↦ ?_) E)
    · rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
      exact ⟨fun h ↦ h _ (not_not.2 rfl), fun h a ha ↦ not_not.1 ha ▸ h⟩
    · exact ⟨y.obj.1, hy, ObjectProperty.homMk (𝟙 _, toStar _), homOfLE le_top,
        hom_ext (star_hom_ext _ _), fun z _ g _ _ ↦ ⟨g.hom.1, ⟨hom_ext (star_hom_ext _ _),
          Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  refine (and_iff_right hV).trans (e₁.trans (Iff.trans ?_ (e₂.symm.trans (and_iff_right hd).symm)))
  exact isLeftKanAt_conePoint_iff (hE ▸ hF.2)
    (hX ▸ ((isConstantTop_iff_left _).1 (isConstantTop_toSimplexTop X)).1)

/-- The simplicial object `X` has a geometric realization if and only if its filtered object has a
colimit. -/
theorem IsAssociated.exists_isRealization_iff (hF : IsAssociated X F) :
    (∃ V, IsRealization V X) ↔ ∃ d, smallNerveMap natToTop ≫ d = smallNerveMap row ≫ F ∧
      IsPointwiseLeftKan (smallProperty (· ≠ ⊤)) d := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · obtain ⟨d, h⟩ := hF.exists_isCompatible_of_augmented hV.1
    exact ⟨d, (h.isRealization_iff hF).1 hV⟩
  · obtain ⟨V, h⟩ := hF.exists_isCompatible_of_sequence hd.1
    exact ⟨V, (h.isRealization_iff hF).2 hd⟩

end HigherAlgebra.FilteredObjects
