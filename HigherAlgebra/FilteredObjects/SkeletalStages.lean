module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherAlgebra.SimplexCategory.KanExtensionOnFaces

/-!
# Stages of filtered augmented simplicial objects

Consider the pairs `(n, [m])` of a natural number `n` and a finite ordinal `[m]` with `-1 ≤ m ≤ n`.
A functor on these pairs is a sequence of truncated augmented simplicial objects: the pairs with a
fixed `n` form the slice `n`, which is the opposite of the category of the ordinals `[m]` with
`-1 ≤ m ≤ n`. We say that a functor `F` is skeletal if

* the maps `F(n, [m]) ⟶ F(n + 1, [m])` are isomorphisms in the homotopy category for `0 ≤ m`, and
* `F(n, [-1])` is the colimit of the rest of the slice `n`.

The category of pairs is a union of full subcategories. The stage `k` contains all pairs
`(n, [-1])`, and the pairs `(n, [m])` with `0 ≤ m` and `n < k`. The half stage `k` contains in
addition the pairs `(k, [m])` with `m < k`. We define the skeletal functors on every full
subcategory of pairs, and prove what the condition means for the step from the stage `k` to the half
stage `k`.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherAlgebra.SimplexCategory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- Pairs of a natural number and a finite ordinal, which may be empty. -/
abbrev AugmentedPairs : Type := ℕ × AugmentedSimplexCategoryᵒᵖ

/-- The number `m` of a pair `(n, [m])`. -/
abbrev AugmentedPairs.degree (a : AugmentedPairs) : ℤ := augmentedSimplexDegree a.2.unop

/-- The pairs `(n, [m])` with `m ≤ n`. -/
abbrev skeletalPairs : ObjectProperty AugmentedPairs := fun a ↦ a.degree ≤ a.1

/-- The pairs `(n, [m])` with `m ≤ n`, and with `n < k` if `0 ≤ m`. -/
abbrev stage (k : ℕ) : ObjectProperty AugmentedPairs := fun a ↦
  a.degree ≤ a.1 ∧ (0 ≤ a.degree → a.1 < k)

/-- The stage `k` together with the pairs `(k, [m])` for `m < k`. -/
abbrev halfStage (k : ℕ) : ObjectProperty AugmentedPairs := fun a ↦
  a.degree ≤ a.1 ∧ (0 ≤ a.degree → a.1 < k ∨ (a.1 = k ∧ a.degree < k))

/-- The stage `k` is contained in the half stage `k`. -/
theorem stage_le_halfStage (k : ℕ) : stage k ≤ halfStage k := fun _ h ↦
  ⟨h.1, fun h₀ ↦ .inl (h.2 h₀)⟩

/-- The half stage `k` is contained in the stage `k + 1`. -/
theorem halfStage_le_stage (k : ℕ) : halfStage k ≤ stage (k + 1) := fun _ h ↦
  ⟨h.1, fun h₀ ↦ by rcases h.2 h₀ with h | h <;> omega⟩

/-- All stages consist of pairs `(n, [m])` with `m ≤ n`. -/
theorem stage_le_skeletalPairs (k : ℕ) : stage k ≤ skeletalPairs := fun _ h ↦ h.1

variable {Q Q' : ObjectProperty AugmentedPairs}

/-- Two maps between pairs are equal if their second components are equal. -/
theorem pairs_hom_ext {x y : Q.FullSubcategory} {f g : x ⟶ y} (h : f.hom.2 = g.hom.2) : f = g :=
  ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) h)

/-- An object of negative degree is the empty ordinal. -/
theorem eq_star_of_degree_neg {a : AugmentedSimplexCategory}
    (h : ¬ 0 ≤ augmentedSimplexDegree a) : a = WithInitial.star := by
  cases a with
  | star => rfl
  | of a => exact absurd (Int.natCast_nonneg _) h

/-- An object of degree `k` is the ordinal `[k]`. -/
theorem eq_of_degree_eq {k : ℕ} {a : AugmentedSimplexCategory}
    (h : augmentedSimplexDegree a = k) : a = WithInitial.of ⦋k⦌ := by
  cases a with
  | star => exact absurd (show (-1 : ℤ) = k from h) (by omega)
  | of a =>
    have h : a.len = k := by exact_mod_cast (show ((a.len : ℕ) : ℤ) = k from h)
    exact congrArg WithInitial.of (SimplexCategory.ext h)

/-! ### Slices -/

variable (Q) in
/-- The property `Q` contains all pairs `(n, [m])` with `m ≤ n`, for a fixed number `n`. -/
abbrev HasSlice (n : ℕ) : Prop :=
  ∀ a : AugmentedSimplexCategory, augmentedSimplexDegree a ≤ n → Q (n, op a)

/-- The inclusion of the slice `n`. -/
@[expose] def slice {n : ℕ} (h : HasSlice Q n) :
    AugmentedTruncatedOp.{u} n ⥤ AsSmall.{u} Q.FullSubcategory where
  obj x := ⟨⟨(n, op (ULift.down x.unop).obj), h _ (ULift.down x.unop).property⟩⟩
  map f := ⟨ObjectProperty.homMk (𝟙 n, (ULift.down f.unop).hom.op)⟩
  map_id _ := rfl
  map_comp _ _ := ULift.ext (pairs_hom_ext rfl)

/-! ### Skeletal functors -/

/-- The arrow `(n, a) ⟶ (n + 1, a)`. -/
abbrev succArrow {n : ℕ} {a : AugmentedSimplexCategoryᵒᵖ} (h : Q (n, a)) (h' : Q (n + 1, a)) :
    (⟨(n, a), h⟩ : Q.FullSubcategory) ⟶ ⟨(n + 1, a), h'⟩ :=
  ObjectProperty.homMk (homOfLE n.le_succ, 𝟙 a)

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor on a full subcategory of the pairs is skeletal if the maps from `(n, [m])` to
`(n + 1, [m])` with `0 ≤ m` go to isomorphisms in the homotopy category, and if every slice is a
left Kan extension from the ordinals `[m]` with `0 ≤ m`. -/
structure IsSkeletal (F : smallNerve.{u} Q.FullSubcategory ⟶ C) : Prop where
  isIso_succ : ∀ (n : ℕ) (a : AugmentedSimplexCategoryᵒᵖ) (h : Q (n, a)) (h' : Q (n + 1, a)),
    0 ≤ augmentedSimplexDegree a.unop → IsIso (smallHom F (succArrow h h'))
  isPointwiseLeftKan : ∀ (n : ℕ) (h : HasSlice Q n),
    IsPointwiseLeftKan (fun x ↦ 0 ≤ truncatedDegree x) (nerveMap (slice h) ≫ F)

/-- The inclusion of nerves for an inclusion of properties of pairs. -/
abbrev pairsInclusion (h : Q ≤ Q') :
    smallNerve.{u} Q.FullSubcategory ⟶ smallNerve.{u} Q'.FullSubcategory :=
  smallNerveMap (ObjectProperty.ιOfLE h)

/-- The restriction of a skeletal functor is skeletal. -/
theorem IsSkeletal.restrict (h : Q ≤ Q') {F : smallNerve.{u} Q'.FullSubcategory ⟶ C}
    (hF : IsSkeletal F) : IsSkeletal (pairsInclusion h ≫ F) where
  isIso_succ n a hn hn' h₀ :=
    (isIso_smallHom_smallNerveMap_comp_iff (ObjectProperty.ιOfLE h) F (succArrow hn hn')).2
      (hF.isIso_succ n a (h _ hn) (h _ hn') h₀)
  isPointwiseLeftKan n hn := hF.isPointwiseLeftKan n fun a ha ↦ h _ (hn a ha)

/-! ### From a stage to the half stage -/

/-- All arrows from the stage `k + 1` to `(k + 1, a)` factor uniquely through `(k, a)`, if `a` has
degree between `0` and `k`. -/
private theorem existsUnique_succArrow {k : ℕ} {a : AugmentedSimplexCategoryᵒᵖ}
    (h₀ : 0 ≤ augmentedSimplexDegree a.unop) (h : stage (k + 1) (k, a))
    (h' : halfStage (k + 1) (k + 1, a)) (x : (halfStage (k + 1)).FullSubcategory)
    (hx : stage (k + 1) x.obj) (f : x ⟶ ⟨(k + 1, a), h'⟩) :
    ∃! g : x ⟶ ⟨(k, a), stage_le_halfStage _ _ h⟩, g ≫ succArrow _ h' = f := by
  obtain ⟨⟨m, ⟨b⟩⟩, hm⟩ := x
  have hb : 0 ≤ augmentedSimplexDegree b := by
    by_contra hb
    obtain rfl := eq_star_of_degree_neg hb
    obtain ⟨a⟩ := a
    cases a with
    | star => exact absurd (show (0 : ℤ) ≤ -1 from h₀) (by omega)
    | of a => exact PEmpty.elim f.hom.2.unop
  refine ⟨ObjectProperty.homMk (homOfLE (Nat.lt_succ_iff.1 (hx.2 hb)), f.hom.2),
    pairs_hom_ext (Category.comp_id _), fun g hg ↦ pairs_hom_ext ?_⟩
  exact (Category.comp_id _).symm.trans (congrArg (fun z ↦ z.hom.2) hg)

/-- The objects of the half stage outside the stage. -/
private theorem exists_eq_succ {k : ℕ} (d : (halfStage k).FullSubcategory)
    (hd : ¬ stage k d.obj) :
    ∃ (l : ℕ) (h' : halfStage k (l + 1, d.obj.2)),
      k = l + 1 ∧ stage k (l, d.obj.2) ∧ 0 ≤ d.obj.degree ∧ d = ⟨(l + 1, d.obj.2), h'⟩ := by
  obtain ⟨⟨n, a⟩, h₁, h₂⟩ := d
  have h₃ : 0 ≤ augmentedSimplexDegree a.unop ∧ ¬ n < k := by
    by_contra h
    exact hd ⟨h₁, fun h₀ ↦ by_contra fun h' ↦ h ⟨h₀, h'⟩⟩
  obtain ⟨h₀, h₃⟩ := h₃
  obtain ⟨rfl, h₄⟩ := (h₂ h₀).resolve_left h₃
  have h₄ : augmentedSimplexDegree a.unop < n := h₄
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  exact ⟨l, ⟨h₁, h₂⟩, rfl, ⟨by change augmentedSimplexDegree a.unop ≤ l; omega,
    fun _ ↦ l.lt_succ_self⟩, h₀, rfl⟩

/-- The arrow `(k, a) ⟶ (k + 1, a)` as an arrow from an object of the stage. -/
private abbrev succArrowOver {k : ℕ} {a : AugmentedSimplexCategoryᵒᵖ} (h : stage (k + 1) (k, a))
    (h' : halfStage (k + 1) (k + 1, a)) :
    CostructuredArrow (smallFunctor.{u} (ObjectProperty.ιOfLE (stage_le_halfStage (k + 1))))
      (AsSmall.up.obj ⟨(k + 1, a), h'⟩) :=
  .mk (Y := AsSmall.up.obj (⟨(k, a), h⟩ : (stage (k + 1)).FullSubcategory))
    (AsSmall.up.map (succArrow (stage_le_halfStage _ _ h) h'))

private theorem existsUnique_succArrowOver {k : ℕ} {a : AugmentedSimplexCategoryᵒᵖ}
    (h₀ : 0 ≤ augmentedSimplexDegree a.unop) (h : stage (k + 1) (k, a))
    (h' : halfStage (k + 1) (k + 1, a)) (x : AsSmall.{u} (halfStage (k + 1)).FullSubcategory)
    (hx : objectsOf (smallProperty fun a ↦ stage (k + 1) a.obj) x)
    (f : x ⟶ AsSmall.up.obj ⟨(k + 1, a), h'⟩) :
    ∃! g : x ⟶ (smallFunctor _).obj (succArrowOver h h').left, g ≫ (succArrowOver h h').hom = f :=
  existsUnique_smallFunctor (j := ObjectProperty.ιOfLE (stage_le_halfStage (k + 1)))
    (P := fun a ↦ stage (k + 1) a.obj)
    (.mk (Y := (⟨(k, a), h⟩ : (stage (k + 1)).FullSubcategory))
      (succArrow (stage_le_halfStage _ _ h) h'))
    (existsUnique_succArrow h₀ h h') x hx f

/-- In the half stage, the left Kan extension condition at `(k + 1, a)` says that the map from
`(k, a)` goes to an isomorphism. -/
private theorem isColimitDiagram_iff_isIso_succArrow {k : ℕ} {a : AugmentedSimplexCategoryᵒᵖ}
    (h₀ : 0 ≤ augmentedSimplexDegree a.unop) (h : stage (k + 1) (k, a))
    (h' : halfStage (k + 1) (k + 1, a))
    (F : smallNerve.{u} (halfStage (k + 1)).FullSubcategory ⟶ C) :
    IsColimitDiagram (PointwiseKanExtension.inducedCommaCone
      (smallProperty fun a ↦ stage (k + 1) a.obj) F
        (nerveVertex (AsSmall.up.obj ⟨(k + 1, a), h'⟩))) ↔
      IsIso (smallHom F (succArrow (stage_le_halfStage _ _ h) h')) :=
  isColimitDiagram_inducedCommaCone_iff_isIso
    (isFullInclusion_ιOfLE (stage_le_halfStage _)).property (succArrowOver h h')
    (existsUnique_succArrowOver h₀ h h') F

private theorem lt_of_hasSlice {k n : ℕ} (h : HasSlice (halfStage k) n) : n < k := by
  have h := (h (WithInitial.of ⦋n⦌) (le_refl (n : ℤ))).2 (Int.natCast_nonneg n)
  rcases h with h | ⟨h, h'⟩
  · exact h
  · have h : n = k := h
    have h' : (n : ℤ) < k := h'
    omega

/-- A functor on the half stage is skeletal if and only if it is a left Kan extension of its
restriction to the stage and this restriction is skeletal. -/
theorem isSkeletal_halfStage_iff (k : ℕ) (F : smallNerve.{u} (halfStage k).FullSubcategory ⟶ C) :
    IsSkeletal F ↔ IsPointwiseLeftKan (smallProperty fun a ↦ stage k a.obj) F ∧
      IsSkeletal (pairsInclusion (stage_le_halfStage k) ≫ F) := by
  refine ⟨fun hF ↦ ⟨(isPointwiseLeftKan_iff_forall F).2 fun d hd ↦ ?_, hF.restrict _⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun n a h h' h₀ ↦ ?_, fun n h ↦ h₂.isPointwiseLeftKan n fun a ha ↦
      ⟨ha, fun _ ↦ lt_of_hasSlice h⟩⟩⟩
  · obtain ⟨d⟩ := d
    obtain ⟨l, h', rfl, h, h₀, hd⟩ := exists_eq_succ d hd
    rw [hd]
    exact (isColimitDiagram_iff_isIso_succArrow h₀ h h' F).2 (hF.isIso_succ _ _ _ _ h₀)
  · rcases h'.2 h₀ with hk | ⟨rfl, _⟩
    · have hk : n + 1 < k := hk
      exact (isIso_smallHom_smallNerveMap_comp_iff _ F (succArrow _ _)).1
        (h₂.isIso_succ n a ⟨h.1, fun _ ↦ n.lt_succ_self.trans hk⟩ ⟨h'.1, fun _ ↦ hk⟩ h₀)
    · exact (isColimitDiagram_iff_isIso_succArrow h₀ ⟨h.1, fun _ ↦ n.lt_succ_self⟩ h' F).1
        (h₁ _)

/-- The skeletal functors on a full subcategory of the pairs. -/
abbrev skeletalFunctors (Q : ObjectProperty AugmentedPairs) (C : SSet.{u}) [C.Quasicategory] :
    ((ihom (smallNerve.{u} Q.FullSubcategory)).obj C).Subcomplex :=
  functorSubcategory _ C IsSkeletal

/-- Restriction of skeletal functors. -/
noncomputable abbrev restrictSkeletal (C : SSet.{u}) [C.Quasicategory] (h : Q ≤ Q') :
    (skeletalFunctors Q' C : SSet.{u}) ⟶ (skeletalFunctors Q C : SSet.{u}) :=
  restrictFunctors (pairsInclusion h) fun _ hF ↦ hF.restrict h

/-- Restriction of skeletal functors from the half stage to the stage is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictSkeletal_halfStage (k : ℕ) :
    trivialKanFibrations (restrictSkeletal C (stage_le_halfStage k)) := by
  refine (isFullInclusion_ιOfLE (stage_le_halfStage k)).trivialKanFibrations_restrictFunctors
    (isSkeletal_halfStage_iff k) fun F _ d hd ↦ ?_
  obtain ⟨d⟩ := d
  obtain ⟨l, h', rfl, h, h₀, hd⟩ := exists_eq_succ d hd
  rw [hd]
  exact .of_arrow (succArrowOver h h') (existsUnique_succArrowOver h₀ h h') F

end HigherAlgebra.FilteredObjects
