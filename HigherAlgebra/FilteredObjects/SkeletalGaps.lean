module

public import HigherAlgebra.FilteredObjects.SkeletalCells
public import HigherAlgebra.GappedObjects.Families
import HigherAlgebra.FilteredObjects.Skeleta
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ColimitsOfCofiberDiagrams
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.ReedyStage.Words

/-!
# The gapped objects of a simplicial object

Let `X` be a simplicial object of a stable quasicategory `C`, and let `F` be a diagram that is
strictly associated to `X`. The value `F(k, [m])` for `m < k` is the value at `[m]` of the left Kan
extension of the restriction of `X` to the simplices of dimension less than `k`. Let `G` be a gapped
object whose first row is `k ↦ F(k, [-1])`.

This file constructs one diagram `M` on the pairs `([m], (i, j))` with `-1 ≤ m` and `i ≤ j`
(`exists_isSkeletalGap`). It has these properties (`IsSkeletalGap`): every `M([m], -)` is a gapped
object, the gapped object at `[-1]` is `G`, and the values at `(0, k)` are the skeleta of `X`.

The restriction of `M` to the pairs `(0, n)`, `(0, n + 1)`, `(n, n)` and `(n, n + 1)` is a skeletal
cell (`IsSkeletalGap.isSkeletalCell`). So the diagram `M` contains the cells of all dimensions, and
it also contains the maps between them. The value at `([m], (k, k + 1))` is zero for `0 ≤ m < k`,
and the value at `([m], (n, n + 2))` is zero for `0 ≤ m < n`. For `m ≤ n` the values at
`([m], (n, n + 1))` and `([m], (n, n + 2))` are isomorphic.

The proof of existence first extends `F` to all pairs `(k, [m])` with `1 ≤ k` by left Kan extension.
This is a family of diagrams on the numbers `k ≥ 1`, and the theorem on families of gapped objects
gives `M`. The diagrams `M` and `F` agree because every simplex of the pairs `m < k` lies in the
part `1 ≤ k` or in the part `m = -1`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- The functor `(k, [m]) ↦ ([m], (0, k))`. -/
abbrev rowInclusion : AugmentedPairs ⥤ AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ :=
  Functor.prod' (CategoryTheory.Prod.snd _ _) (CategoryTheory.Prod.fst _ _ ⋙ firstRow)

/-- The functor from the ordinals `[m]` with `m ≤ n` and the square to the pairs
`([m], (i, j))` that is given by the pairs `(0, n)`, `(0, n + 1)`, `(n, n)` and `(n, n + 1)`. -/
abbrev cellInclusion (n : ℕ) : (ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2) ⥤
    AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ :=
  (ordinalsLE n).ι.prod (gapCorners n.zero_le n.le_succ)

variable {C : SSet.{u}} [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}
  {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C}
  {M : smallNerve.{u} (AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ) ⟶ C}

/-- A diagram `M` on the pairs `([m], (i, j))` is a skeletal gap of `F` and `G` if every `M([m], -)`
is a gapped object, if the gapped object at `[-1]` is `G`, if the value at `([m], (0, k))` is
`F(k, [m])` for `m < k`, and if the diagram of the values at `([m], (0, k))` is a left Kan extension
of its restriction to the pairs with `m < k`. -/
structure IsSkeletalGap (F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C)
    (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C)
    (M : smallNerve.{u} (AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ) ⟶ C) : Prop where
  /-- The restriction to each ordinal is a gapped object. -/
  isGappedSequence (a : AugmentedSimplexCategoryᵒᵖ) :
    IsGappedSequence (smallNerveMap (pairsAt a) ≫ M)
  /-- The gapped object at the empty ordinal is `G`. -/
  empty : smallNerveMap (pairsAt (op WithInitial.star)) ≫ M = G
  /-- The values at `([m], (0, k))` for `m < k` are the values of `F`. -/
  row : smallNerveMap (strictPairs.ι ⋙ rowInclusion) ≫ M = F
  /-- The values at all `([m], (0, k))` are a left Kan extension of those with `m < k`. -/
  isPointwiseLeftKan :
    IsPointwiseLeftKan (smallProperty strictPairs) (smallNerveMap rowInclusion ≫ M)

/-! ### Existence -/

/-- The empty ordinal has arrows in the opposite category only to itself. -/
private theorem eq_star_of_hom {a b : AugmentedSimplexCategoryᵒᵖ} (f : a ⟶ b)
    (ha : a = op WithInitial.star) : b = op WithInitial.star := by
  subst ha
  obtain ⟨b⟩ := b
  cases b with
  | star => rfl
  | of b => exact (WithInitial.false_of_to_star f.unop).elim

/-- There is only one arrow to the empty ordinal. -/
private theorem subsingleton_hom {a b : AugmentedSimplexCategoryᵒᵖ}
    (hb : b = op WithInitial.star) : Subsingleton (a ⟶ b) := by
  subst hb
  exact ⟨fun f g ↦ Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)⟩

/-- An ordinal `[m]` with `m < 0` is empty. -/
private theorem eq_star_of_strict {a : AugmentedPairs} (ha : strictPairs a) (h : a.1 = 0) :
    a.2 = op WithInitial.star := by
  refine congrArg op (eq_star_of_degree_neg (a := a.2.unop) fun h' ↦ ?_)
  have : a.degree < ((0 : ℕ) : ℤ) := h ▸ ha
  exact absurd (lt_of_le_of_lt h' this) (lt_irrefl _)

/-- A simplex of the pairs `(k, [m])` with `m < k` is determined by its two projections. -/
private theorem simplex_ext {n : SimplexCategoryᵒᵖ}
    {x y : (smallNerve.{u} strictPairs.FullSubcategory).obj n}
    (h₁ : (smallNerveMap (strictPairs.ι ⋙ CategoryTheory.Prod.fst _ _)).app n x =
      (smallNerveMap (strictPairs.ι ⋙ CategoryTheory.Prod.fst _ _)).app n y)
    (h₂ : (smallNerveMap (strictPairs.ι ⋙ CategoryTheory.Prod.snd _ _)).app n x =
      (smallNerveMap (strictPairs.ι ⋙ CategoryTheory.Prod.snd _ _)).app n y) : x = y := by
  have := (isFullInclusion_ι.{u} strictPairs).faithful
  have : Mono (smallNerveMap.{u} strictPairs.ι) :=
    ReedyStage.mono_nerveMap_of_obj_injective _ (isFullInclusion_ι.{u} strictPairs).injective
  have h : Mono ((smallNerveMap.{u} strictPairs.ι).app n) := inferInstance
  refine (CategoryTheory.mono_iff_injective _).1 h ?_
  exact congrArg₂ (fun a b ↦ (smallNerveProdIso ℕ AugmentedSimplexCategoryᵒᵖ).hom.app n (a, b))
    h₁ h₂

/-- The functor `(k, [m]) ↦ (k - 1, [m])`. It sends `(0, [-1])` to itself. -/
private abbrev unshiftPairs : strictPairs.FullSubcategory ⥤ skeletalPairs.FullSubcategory :=
  skeletalPairs.lift (strictPairs.ι ⋙ (Monotone.functor (f := fun k : ℕ ↦ k - 1)
    fun _ _ h ↦ Nat.sub_le_sub_right h 1).prod (𝟭 _)) fun a ↦ by
      have : a.obj.degree < a.obj.1 := a.property
      change a.obj.degree ≤ ((a.obj.1 - 1 : ℕ) : ℤ)
      lia

omit [C.Quasicategory] in
/-- Two diagrams on the pairs `(k, [m])` with `m < k` are equal if they agree on the pairs with
`1 ≤ k` and on the pairs `(k, [-1])`. -/
private theorem hom_ext_strictPairs {f g : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}
    (h : smallNerveMap shiftPairs ≫ f = smallNerveMap shiftPairs ≫ g)
    (h' : smallNerveMap strictRow ≫ f = smallNerveMap strictRow ≫ g) : f = g := by
  ext ⟨⟨n⟩⟩ x
  let x' : ComposableArrows (AsSmall.{u} strictPairs.FullSubcategory) n := x
  let o (i : Fin (n + 1)) : strictPairs.FullSubcategory := ULift.down (x'.obj i)
  have ho (i : Fin (n + 1)) : o 0 ⟶ o i :=
    ULift.down (x'.map (homOfLE (Fin.zero_le i)))
  by_cases h₀ : (o 0).obj.1 = 0
  · have hx : (smallNerveMap strictRow).app _
        ((smallNerveMap (strictPairs.ι ⋙ CategoryTheory.Prod.fst _ _)).app _ x) = x := by
      have hs (i : Fin (n + 1)) : (o i).obj.2 = op WithInitial.star :=
        eq_star_of_hom (ho i).hom.2 (eq_star_of_strict (o 0).property h₀)
      refine simplex_ext rfl ?_
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j _ ↦ ?_
      · exact congrArg AsSmall.up.obj (hs i).symm
      · exact ULift.ext ((subsingleton_hom (a := op WithInitial.star)
          (b := op WithInitial.star) rfl).elim _ _)
    rw [← hx]
    exact ConcreteCategory.congr_hom (congr_app h' _) _
  · have hx : (smallNerveMap shiftPairs).app _ ((smallNerveMap unshiftPairs).app _ x) = x := by
      refine simplex_ext (CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ ?_) rfl
      · have : (o 0).obj.1 ≤ (o i).obj.1 := leOfHom (ho i).hom.1
        exact congrArg AsSmall.up.obj (Nat.sub_add_cancel (by lia : 1 ≤ (o i).obj.1))
      · exact ULift.ext (Subsingleton.elim _ _)
    rw [← hx]
    exact ConcreteCategory.congr_hom (congr_app h _) _

/-- The functor `(k, [m]) ↦ (k + 1, [m])`. -/
private abbrev shift : AugmentedPairs ⥤ AugmentedPairs := succFunctor.prod (𝟭 _)

private instance : shift.Full := ⟨fun f ↦
  ⟨(homOfLE (Nat.le_of_succ_le_succ (leOfHom f.1)), f.2),
    _root_.Prod.ext (Subsingleton.elim _ _) rfl⟩⟩

private instance : shift.Faithful := ⟨fun h ↦
  _root_.Prod.ext (Subsingleton.elim _ _) (congrArg (fun z ↦ z.2) h)⟩

/-- Let `C` be stable, let `F` be strictly associated to `X`, and let `G` be a gapped object whose
first row is `k ↦ F(k, [-1])`. Then there is a skeletal gap of `F` and `G`. -/
theorem exists_isSkeletalGap (hC : IsStable C) (hF : IsStrictlyAssociated X F)
    (hG : IsGappedSequence G) (h : smallNerveMap firstRow ≫ G = smallNerveMap strictRow ≫ F) :
    ∃ M, IsSkeletalGap F G M := by
  obtain ⟨E, hE, hE'⟩ := exists_extension_of_trivialKanFibrations
    (trivialKanFibrations_restrictSkeletalFiltration hC.admitsFiniteColimits)
    (smallNerveMap shiftPairs ≫ F) hF.isAssociated.isSkeletal
  obtain ⟨M, hM, hM', hME⟩ := exists_family_isGappedSequence hC
    (smallNerveMap (Functor.prod' (CategoryTheory.Prod.snd _ _) (CategoryTheory.Prod.fst _ _)) ≫ E)
    (op WithInitial.star) hG
    ((congrArg (smallNerveMap succFunctor ≫ ·) h).trans
      (congrArg (smallNerveMap row ≫ ·) hE').symm)
  have hshift : smallNerveMap (shift ⋙ rowInclusion) ≫ M = E :=
    congrArg (smallNerveMap (Functor.prod' (CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.fst _ _)) ≫ ·) hME
  refine ⟨M, hM, hM', hom_ext_strictPairs ?_ ?_, isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 ?_⟩
  · exact (congrArg (smallNerveMap skeletalPairs.ι ≫ ·) hshift).trans hE'
  · exact (congrArg (smallNerveMap firstRow ≫ ·) hM').trans h
  · rintro ⟨k, a⟩ hd
    have ha (f : (op WithInitial.star : AugmentedSimplexCategoryᵒᵖ) ⟶ a) : False :=
      hd (eq_star_of_hom f rfl ▸ (by lia : (-1 : ℤ) < k))
    cases k with
    | zero =>
      have := isLeftKanAt_comp_iff (r := (pairsRow 0)) (e := a)
        (P' := fun b ↦ b = op WithInitial.star) (P := strictPairs) (fun b hb ↦ ?_)
          (fun y hy f ↦ ?_) (smallNerveMap rowInclusion ≫ M)
      · refine this.1 (isLeftKanAt_of_isZero fun b ↦ ?_)
        exact (hM b).1 0
      · subst hb
        exact (by lia : (-1 : ℤ) < 0)
      · obtain ⟨l, b⟩ := y
        obtain rfl : l = 0 := Nat.le_zero.1 (leOfHom f.1)
        obtain rfl : b = _ := eq_star_of_strict hy rfl
        exact (ha f.2).elim
    | succ k =>
      refine (isLeftKanAt_comp_iff_of_full (r := shift) (e := ((k, a) :
        AugmentedPairs)) (P' := skeletalPairs) (P := strictPairs)
          (fun _ hz ↦ Int.lt_add_one_of_le hz) (fun y hy f ↦ ?_)
            (smallNerveMap rowInclusion ≫ M)).1 ?_
      · obtain ⟨_ | l, b⟩ := y
        · obtain rfl : b = _ := eq_star_of_strict hy rfl
          exact (ha f.2).elim
        · exact ⟨(l, b), Int.lt_add_one_iff.1 hy, rfl⟩
      · have h₁ := isPointwiseLeftKan_iff_isLeftKanAt.1
          ((isSkeletalFiltration_iff E).1 hE).1 (k, a)
        rw [← hshift] at h₁
        exact h₁

/-! ### Cells and values -/

namespace IsSkeletalGap

/-- The functor `([m], e) ↦ (n + e, [m])`. -/
private abbrev stagePairs (n : ℕ) : (ordinalsLE n).FullSubcategory × Fin 2 ⥤ AugmentedPairs :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ addFunctor n)
    (CategoryTheory.Prod.fst _ _ ⋙ (ordinalsLE n).ι)

/-- The upper edge of the square of a cell is in the first row. -/
private theorem topInclusion_cellInclusion (n : ℕ) :
    topInclusion _ ⋙ cellInclusion n = stagePairs n ⋙ rowInclusion := by
  refine congrArg (Functor.prod' (CategoryTheory.Prod.fst _ _ ⋙ (ordinalsLE n).ι))
    (CategoryTheory.Functor.ext (F := CategoryTheory.Prod.snd _ _ ⋙ Functor.prod' (𝟭 _)
      ((Functor.const _).obj 0) ⋙ gapCorners n.zero_le n.le_succ)
        (G := CategoryTheory.Prod.snd _ _ ⋙ addFunctor n ⋙ firstRow) ?_
          fun _ _ _ ↦ Subsingleton.elim _ _)
  rintro ⟨a, e⟩
  fin_cases e <;> rfl

/-- The condition for a left Kan extension at the upper edge of a cell. -/
private theorem isLeftKanAt_stagePairs {E : smallNerve.{u} AugmentedPairs ⟶ C} {n : ℕ}
    (hE : IsPointwiseLeftKan (smallProperty strictPairs) E)
    (d : (ordinalsLE n).FullSubcategory × Fin 2) (hd : ¬ lowerPairs n d) :
    IsLeftKanAt (lowerPairs n) (smallNerveMap (stagePairs n) ≫ E) d := by
  refine (isLeftKanAt_comp_iff (r := stagePairs n) (P := strictPairs) (fun _ hz ↦ hz)
    (fun y hy f ↦ ?_) E).2 (hE _)
  obtain ⟨a, e⟩ := d
  obtain ⟨k, b⟩ := y
  have hk : k ≤ n + e.val := leOfHom f.1
  have hb : augmentedSimplexDegree b.unop < (k : ℤ) := hy
  have ha : augmentedSimplexDegree a.obj.unop ≤ (n : ℤ) := a.property
  have he : e = 0 := by
    by_contra he
    have h₁ : e.val = 1 := by omega
    refine hd (show augmentedSimplexDegree a.obj.unop < ((n + e.val : ℕ) : ℤ) from ?_)
    rw [h₁]
    push_cast
    lia
  subst he
  have hb' : augmentedSimplexDegree b.unop < ((n + (0 : Fin 2).val : ℕ) : ℤ) := by push_cast; lia
  refine ⟨(⟨b, by change augmentedSimplexDegree b.unop ≤ (n : ℤ); lia⟩, 0), hb', (homOfLE hk, 𝟙 b),
    (ObjectProperty.homMk f.2, 𝟙 _), ?_, ?_⟩
  · exact _root_.Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)
  · rintro ⟨b', e'⟩ hP g' k' h'
    refine ⟨(ObjectProperty.homMk g'.2, homOfLE (Fin.zero_le _)),
      ⟨_root_.Prod.ext (Subsingleton.elim _ _) (Category.id_comp _), ?_⟩, ?_⟩
    · refine _root_.Prod.ext (ObjectProperty.hom_ext _ ?_) (Subsingleton.elim _ _)
      exact congrArg (fun z ↦ z.2) h'
    · rintro m ⟨hm, -⟩
      refine _root_.Prod.ext (ObjectProperty.hom_ext _ ?_) (Subsingleton.elim _ _)
      exact (Category.id_comp _).symm.trans (congrArg (fun z ↦ z.2) hm)

/-- The restriction of a skeletal gap to the ordinals `[m]` with `m ≤ n` and to the pairs `(0, n)`,
`(0, n + 1)`, `(n, n)` and `(n, n + 1)` is a skeletal cell. -/
theorem isSkeletalCell (h : IsSkeletalGap F G M) (n : ℕ) :
    IsSkeletalCell F n (gapSquare G n.zero_le n.le_succ) (smallNerveMap (cellInclusion n) ≫ M) := by
  have e : smallNerveMap (topInclusion _) ≫ smallNerveMap (cellInclusion n) ≫ M =
      smallNerveMap (stagePairs n) ≫ smallNerveMap rowInclusion ≫ M :=
    congrArg (smallNerveMap · ≫ M) (topInclusion_cellInclusion n)
  refine ⟨?_, ?_, fun a ↦ ?_, ?_⟩
  · refine (congrArg (smallNerveMap (lowerPairs n).ι ≫ ·) e).trans ?_
    exact congrArg (smallNerveMap (lowerPairsToStrict n) ≫ ·) h.row
  · rw [e]
    exact isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 (isLeftKanAt_stagePairs h.isPointwiseLeftKan)
  · exact (h.isGappedSequence a.obj).isCofiberSequence n.zero_le n.le_succ
  · exact congrArg (fun z ↦ gapSquare z n.zero_le n.le_succ) h.empty

/-- For `0 ≤ m < k` the value at `([m], (k, k + 1))` is a zero object. -/
theorem isZero (h : IsSkeletalGap F G M) (hF : IsStrictlyAssociated X F) {m k : ℕ} (hm : m < k) :
    IsZero C (M.app _ (nerveEquiv.symm
      (AsSmall.up.obj (simplexInclusion.obj (op ⦋m⦌), ⟨(k, k + 1), k.le_succ⟩)))) :=
  (h.isSkeletalCell k).isZero hF ⟨op ⦋m⦌, hm.le⟩ hm

/-- Let `m ≤ n`. The arrow from the value at `([m], (n, n + 1))` to the value at `([m], (n, n + 2))`
is an isomorphism in the homotopy category. -/
theorem isIso_smallHom (h : IsSkeletalGap F G M) (hC : IsStable C) (hF : IsStrictlyAssociated X F)
    {m n : ℕ} (hm : m ≤ n) :
    IsIso (smallHom M ((pairsAt (simplexInclusion.obj (op ⦋m⦌))).map
      (show (⟨(n, n + 1), n.le_succ⟩ : OrderedPairs ℕ) ⟶ ⟨(n, n + 2), Nat.le_add_right _ _⟩ from
        homOfLE ⟨le_rfl, Nat.le_succ _⟩))) :=
  (isIso_smallHom_smallNerveMap_comp_iff _ M _).1
    ((h.isGappedSequence _).isIso_smallHom hC n.le_succ (n + 1).le_succ
      (h.isZero hF (Nat.lt_succ_of_le hm)))

/-- For `0 ≤ m < n` the value at `([m], (n, n + 2))` is a zero object. -/
theorem isZero_add_two (h : IsSkeletalGap F G M) (hC : IsStable C) (hF : IsStrictlyAssociated X F)
    {m n : ℕ} (hm : m < n) : IsZero C (M.app _ (nerveEquiv.symm
      (AsSmall.up.obj (simplexInclusion.obj (op ⦋m⦌), ⟨(n, n + 2), Nat.le_add_right _ _⟩)))) :=
  isZero_of_nonempty_iso (h.isZero hF hm) ⟨@asIso _ _ _ _ _ (h.isIso_smallHom hC hF hm.le)⟩

end IsSkeletalGap

end HigherAlgebra.FilteredObjects
