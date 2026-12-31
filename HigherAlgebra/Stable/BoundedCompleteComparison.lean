module

public import HigherAlgebra.Stable.TExactFunctorCategory
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherAlgebra.Stable.LeftCompletionIdempotent
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Left bounded and left complete t-structures

Let `C` and `D` be stable quasicategories with t-structures. We compare the t-exact functors from
`C` to `D` with those between the left bounded objects and with those between the left completions.

* If the t-structures are left complete, then the restriction to the left bounded objects is an
  equivalence.
* If the t-structures are left bounded, then the passage to the left completions is an equivalence.

The proof uses conjugation. Let `E` and `E'` be t-exact equivalences from `A` to `C` and from `B` to
`D`. If two functors from `T` to the t-exact functors `A ⟶ B` and `C ⟶ D` correspond to each other
under `E` and `E'`, then one is an equivalence exactly when the other one is. The left completion of
the subcategory `C⁺` of left bounded objects is that of `C`, and the canonical functor from `C` to
its left completion is an equivalence on left bounded objects. Hence completion after restriction is
conjugate to completion, and restriction after completion is conjugate to restriction. Completion is
an equivalence for left complete t-structures and restriction is one for left bounded t-structures.
The two statements follow from this and the two-out-of-six property.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι)
open HigherToposTheory.PresheafToposCotensors (categoricalEquivalences_iff_of_areHomotopic')
open HigherAlgebra.Nerve
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- If `f ≫ g` and `g ≫ k` are equivalences, then `f` is an equivalence. -/
theorem categoricalEquivalences_of_comp_comp {W X Y Z : SSet.{u}} [W.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] {f : W ⟶ X} {g : X ⟶ Y} {k : Y ⟶ Z}
    (h₁ : SSet.categoricalEquivalences (f ≫ g)) (h₂ : SSet.categoricalEquivalences (g ≫ k)) :
    SSet.categoricalEquivalences f := by
  obtain ⟨a, a₁, a₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 h₁
  obtain ⟨b, b₁, b₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 h₂
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at a₁ a₂ b₁ b₂
  have e : AreHomotopic (k ≫ b) (a ≫ f) := by
    have x₁ := (a₂.comp_right (k ≫ b)).symm
    have x₂ := b₁.comp_left (a ≫ f)
    rw [Category.id_comp] at x₁
    rw [Category.comp_id] at x₂
    simp only [Category.assoc] at x₁ x₂
    exact x₁.trans x₂
  refine SSet.categoricalEquivalences.of_postcomp f g
    ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨k ≫ b, ?_, ?_⟩) h₁ <;>
      rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
  · rw [← Category.assoc]
    exact b₁
  · refine (e.comp_right g).trans ?_
    rw [Category.assoc]
    exact a₂

section Conjugation

variable {A B C D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
  [D.Quasicategory] {P Q : ObjectProperty A.HomotopyCategory}
  {P' Q' : ObjectProperty B.HomotopyCategory} {R S : ObjectProperty C.HomotopyCategory}
  {R' S' : ObjectProperty D.HomotopyCategory}

omit [A.Quasicategory] [C.Quasicategory] in
/-- T-exact functors `J : C ⟶ A` and `E : B ⟶ D` give a functor from the t-exact functors `A ⟶ B` to
those from `C` to `D`. -/
private theorem exists_conjugation {J : C ⟶ A} {E : B ⟶ D} (hJ : IsTExact R S P Q J)
    (hE : IsTExact P' Q' R' S' E) :
    ∃ m : (tExactFunctors P Q P' Q' : SSet.{u}) ⟶ tExactFunctors R S R' S',
      uncurry (m ≫ (tExactFunctors R S R' S').ι) = (J ▷ _) ≫ tExactEval P Q P' Q' ≫ E :=
  exists_uncurry_comp_ι_eq _ fun k ↦ (hJ.comp (isTExact_tExactEval k)).comp hE

omit [C.Quasicategory] [D.Quasicategory] in
/-- Conjugation with inverse equivalences is inverse to conjugation. -/
private theorem areHomotopic_conjugation {E : A ⟶ C} {J : C ⟶ A} {E' : B ⟶ D} {J' : D ⟶ B}
    (hE : AreHomotopic (E ≫ J) (𝟙 A)) (hE' : AreHomotopic (E' ≫ J') (𝟙 B))
    {m : (tExactFunctors P Q P' Q' : SSet.{u}) ⟶ tExactFunctors R S R' S'}
    (hm : uncurry (m ≫ (tExactFunctors R S R' S').ι) = (J ▷ _) ≫ tExactEval P Q P' Q' ≫ E')
    {m' : (tExactFunctors R S R' S' : SSet.{u}) ⟶ tExactFunctors P Q P' Q'}
    (hm' : uncurry (m' ≫ (tExactFunctors P Q P' Q').ι) = (E ▷ _) ≫ tExactEval R S R' S' ≫ J') :
    AreHomotopic (m ≫ m') (𝟙 _) := by
  refine areHomotopic_of_uncurry ?_
  have e : uncurry ((m ≫ m') ≫ (tExactFunctors P Q P' Q').ι) =
      ((E ≫ J) ▷ _) ≫ tExactEval P Q P' Q' ≫ E' ≫ J' := by
    rw [Category.assoc, uncurry_natural_left, hm', whisker_exchange_assoc, tExactEval,
      ← Category.assoc (C ◁ m), ← uncurry_natural_left, hm, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
  rw [e, Category.id_comp]
  refine (hE.whiskerRight_comp _).trans ?_
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  have := hE'.comp_left (tExactEval P Q P' Q')
  rwa [Category.comp_id] at this

/-- **Conjugation of functors to t-exact functors.** Let `E : A ⟶ C` and `E' : B ⟶ D` be t-exact
equivalences. Let `k` and `l` be functors from `T` to the t-exact functors `A ⟶ B` and `C ⟶ D` such
that `l t` after `E` is equivalent to `E'` after `k t`, naturally in `t`. Then `k` is an equivalence
exactly when `l` is one. -/
theorem categoricalEquivalences_iff_of_conjugate (hA : IsStable A) (hB : IsStable B)
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (h₁ : IsTStructure R S) (h₁' : IsTStructure R' S') {E : A ⟶ C} {E' : B ⟶ D}
    (hE : IsTExact P Q R S E) (hE' : IsTExact P' Q' R' S' E') (e : SSet.categoricalEquivalences E)
    (e' : SSet.categoricalEquivalences E') {T : SSet.{u}} [T.Quasicategory]
    {k : T ⟶ tExactFunctors P Q P' Q'} {l : T ⟶ tExactFunctors R S R' S'}
    (hkl : AreHomotopic ((E ▷ T) ≫ uncurry (l ≫ (tExactFunctors R S R' S').ι))
      (uncurry (k ≫ (tExactFunctors P Q P' Q').ι) ≫ E')) :
    SSet.categoricalEquivalences k ↔ SSet.categoricalEquivalences l := by
  have : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (tExactFunctors P Q P' Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (tExactFunctors R S R' S' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨J, hJ, hEJ, hJE⟩ := hE.exists_inverse e hA hC h h₁
  obtain ⟨J', hJ', hEJ', hJE'⟩ := hE'.exists_inverse e' hB hD h' h₁'
  obtain ⟨m, hm⟩ := exists_conjugation (P := P) (Q := Q) (P' := P') (Q' := Q') hJ hE'
  obtain ⟨m', hm'⟩ := exists_conjugation (P := R) (Q := S) (P' := R') (Q' := S') hE hJ'
  have hm₁ : SSet.categoricalEquivalences m :=
    (SSet.categoricalEquivalences_iff_exists_inverse m).2 ⟨m',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_conjugation hEJ hEJ' hm hm'),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_conjugation hJE hJE' hm' hm)⟩
  have hl : AreHomotopic (k ≫ m) l := by
    refine areHomotopic_of_uncurry ?_
    have h₂ : uncurry ((k ≫ m) ≫ (tExactFunctors R S R' S').ι) =
        (J ▷ T) ≫ uncurry (k ≫ (tExactFunctors P Q P' Q').ι) ≫ E' := by
      rw [Category.assoc, uncurry_natural_left, hm, whisker_exchange_assoc, tExactEval,
        ← Category.assoc (A ◁ k), ← uncurry_natural_left]
    rw [h₂]
    refine (hkl.symm.comp_left (J ▷ T)).trans ?_
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    refine (hJE.whiskerRight_comp _).trans ?_
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact AreHomotopic.refl _
  rw [← categoricalEquivalences_iff_of_areHomotopic' hl]
  exact ⟨fun hk ↦ SSet.categoricalEquivalences.comp_mem _ _ hk hm₁,
    fun hkm ↦ SSet.categoricalEquivalences.of_postcomp k m hm₁ hkm⟩

end Conjugation

section Quasicategories

variable {C D : SSet.{u}}

/-- The left completion of a quasicategory is a quasicategory. -/
theorem quasicategory_leftCompletion [C.Quasicategory] (Q : ObjectProperty C.HomotopyCategory) :
    (leftCompletion Q : SSet.{u}).Quasicategory := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fullSubcategory_quasicategory _

/-- The t-exact functors between two quasicategories form a quasicategory. -/
theorem quasicategory_tExactFunctors [D.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory) :
    (tExactFunctors P Q P' Q' : SSet.{u}).Quasicategory := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fullSubcategory_quasicategory _

/-- The inclusion of a full subcategory that contains all objects is an isomorphism. -/
private theorem isIso_ι_of_forall [C.Quasicategory] {R : ObjectProperty C.HomotopyCategory}
    (hR : ∀ X, R X) : IsIso (fullSubcategory C R).ι := by
  obtain rfl : R = ⊤ := top_unique fun X _ ↦ hR X
  exact isIso_fullSubcategory_top_inclusion C

end Quasicategories

attribute [local instance] fullSubcategory_quasicategory quasicategory_leftCompletion
  quasicategory_tExactFunctors

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}

/-- If all objects are left bounded, then the restriction to the left bounded objects is an
equivalence. -/
theorem IsBoundedRestriction.categoricalEquivalences_of_bounded (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hb : ∀ X, bounded Q X)
    (hb' : ∀ X, bounded Q' X) {r} (hr : IsBoundedRestriction P Q P' Q' r) :
    SSet.categoricalEquivalences r := by
  have hR := h.isClosedUnderFiberSequences_bounded_right hC
  have hR' := h'.isClosedUnderFiberSequences_bounded_right hD
  have := isIso_ι_of_forall hb
  have := isIso_ι_of_forall hb'
  refine (categoricalEquivalences_iff_of_conjugate (hR.isStable_fullSubcategory hC)
    (hR'.isStable_fullSubcategory hD) hC hD (h.isTStructure_bounded_right hC)
    (h'.isTStructure_bounded_right hD) h h' (IsTExact.ι hC hR) (IsTExact.ι hD hR')
    (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
    (l := 𝟙 _) ?_).2 (SSet.categoricalEquivalences.of_isIso _)
  rw [isBoundedRestriction_iff.1 hr, Category.id_comp]
  exact AreHomotopic.refl _

/-- For left complete t-structures the passage to the left completions is an equivalence. -/
theorem IsCompletionFunctor.categoricalEquivalences_of_isLeftComplete (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hc : IsLeftComplete Q)
    (hc' : IsLeftComplete Q') {c} (hc₁ : IsCompletionFunctor P Q P' Q' c) :
    SSet.categoricalEquivalences c := by
  obtain ⟨θ, hθ, e⟩ := hc
  obtain ⟨θ', hθ', e'⟩ := hc'
  refine (categoricalEquivalences_iff_of_conjugate hC hD (h.isStable_leftCompletion hC)
    (h'.isStable_leftCompletion hD) h h' (h.isTStructure_leftCompletion hC)
    (h'.isTStructure_leftCompletion hD) (hθ.isTExact hC h) (hθ'.isTExact hD h') e e'
    (k := 𝟙 _) ?_).1 (SSet.categoricalEquivalences.of_isIso _)
  rw [Category.id_comp]
  exact hc₁.areHomotopic hC hD h h' hθ hθ'

/-- Completion after restriction is an equivalence exactly when completion is one. -/
private theorem categoricalEquivalences_restriction_comp_iff (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') {r c c₁}
    (hr : IsBoundedRestriction P Q P' Q' r) (hc : IsCompletionFunctor P Q P' Q' c)
    (hc₁ : IsCompletionFunctor (restrictClass (bounded Q) P) (restrictClass (bounded Q) Q)
      (restrictClass (bounded Q') P') (restrictClass (bounded Q') Q') c₁) :
    SSet.categoricalEquivalences (r ≫ c₁) ↔ SSet.categoricalEquivalences c := by
  have hR := h.isClosedUnderFiberSequences_bounded_right hC
  have hR' := h'.isClosedUnderFiberSequences_bounded_right hD
  have hC₁ := hR.isStable_fullSubcategory hC
  have hD₁ := hR'.isStable_fullSubcategory hD
  have h₁ := h.isTStructure_bounded_right hC
  have h₁' := h'.isTStructure_bounded_right hD
  have hι := IsTExact.ι (P := P) (Q := Q) hC hR
  have hι' := IsTExact.ι (P := P') (Q := Q') hD hR'
  obtain ⟨i, hi⟩ := hι.exists_leftCompletion hC₁ hC h₁ h
  obtain ⟨i', hi'⟩ := hι'.exists_leftCompletion hD₁ hD h₁' h'
  have := h.isIso_leftCompletion_bounded hC hi
  have := h'.isIso_leftCompletion_bounded hD hi'
  refine categoricalEquivalences_iff_of_conjugate (h₁.isStable_leftCompletion hC₁)
    (h₁'.isStable_leftCompletion hD₁) (h.isStable_leftCompletion hC)
    (h'.isStable_leftCompletion hD) (h₁.isTStructure_leftCompletion hC₁)
    (h₁'.isTStructure_leftCompletion hD₁) (h.isTStructure_leftCompletion hC)
    (h'.isTStructure_leftCompletion hD) (hι.isTExact_leftCompletion hC₁ hC h₁ h hi)
    (hι'.isTExact_leftCompletion hD₁ hD h₁' h' hi')
    (SSet.categoricalEquivalences.of_isIso i) (SSet.categoricalEquivalences.of_isIso i') ?_
  have key : (i ▷ (tExactFunctors P Q P' Q' : SSet.{u})) ≫
      uncurry (c ≫ (tExactFunctors (leftCompletionClass Q P) (leftCompletionClass Q Q)
        (leftCompletionClass Q' P') (leftCompletionClass Q' Q')).ι) =
      uncurry ((r ≫ c₁) ≫ (tExactFunctors _ _ _ _).ι) ≫ i' := by
    rw [← cancel_mono (leftCompletion Q').ι]
    apply uncurry_injective
    have e₁ : (intNerve.{u} ◁ i) ≫ uncurry (leftCompletion Q).ι =
        uncurry (leftCompletion (restrictClass (bounded Q) Q)).ι ≫
          (fullSubcategory C (bounded Q)).ι := by
      rw [← uncurry_natural_left, hi, uncurry_natural_right]
    have e₂ : uncurry ((uncurry ((r ≫ c₁) ≫ (tExactFunctors _ _ _ _).ι) ≫ i') ≫
        (leftCompletion Q').ι) = uncurry ((_ ◁ r ≫ uncurry (c₁ ≫ (tExactFunctors _ _ _ _).ι)) ≫
          (leftCompletion (restrictClass (bounded Q') Q')).ι) ≫
            (fullSubcategory D (bounded Q')).ι := by
      rw [Category.assoc, hi', Category.assoc r, uncurry_natural_left r,
        ← Category.assoc _ (leftCompletion _).ι, uncurry_natural_right]
    rw [e₂, Category.assoc (_ ◁ r), uncurry_natural_left (_ ◁ r), isCompletionFunctor_iff.1 hc₁,
      Category.assoc, uncurry_natural_left (i ▷ _), isCompletionFunctor_iff.1 hc,
      associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, e₁,
      MonoidalCategory.comp_whiskerRight_assoc, ← hr]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rw [key]
  exact AreHomotopic.refl _

/-- Restriction after completion is an equivalence exactly when restriction is one. -/
private theorem categoricalEquivalences_completion_comp_iff (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') {r c r₁}
    (hr : IsBoundedRestriction P Q P' Q' r) (hc : IsCompletionFunctor P Q P' Q' c)
    (hr₁ : IsBoundedRestriction (leftCompletionClass Q P) (leftCompletionClass Q Q)
      (leftCompletionClass Q' P') (leftCompletionClass Q' Q') r₁) :
    SSet.categoricalEquivalences (c ≫ r₁) ↔ SSet.categoricalEquivalences r := by
  have hC₂ := h.isStable_leftCompletion hC
  have hD₂ := h'.isStable_leftCompletion hD
  have h₂ := h.isTStructure_leftCompletion hC
  have h₂' := h'.isTStructure_leftCompletion hD
  have hR := h.isClosedUnderFiberSequences_bounded_right hC
  have hR' := h'.isClosedUnderFiberSequences_bounded_right hD
  have hS := h₂.isClosedUnderFiberSequences_bounded_right hC₂
  have hS' := h₂'.isClosedUnderFiberSequences_bounded_right hD₂
  obtain ⟨θ, hθ⟩ := h.exists_isLeftCompletionFunctor hC
  obtain ⟨θ', hθ'⟩ := h'.exists_isLeftCompletionFunctor hD
  obtain ⟨θ₁, e, hθ₁⟩ := hθ.exists_categoricalEquivalences_bounded hC h
  obtain ⟨θ₁', e', hθ₁'⟩ := hθ'.exists_categoricalEquivalences_bounded hD h'
  refine (categoricalEquivalences_iff_of_conjugate (hR.isStable_fullSubcategory hC)
    (hR'.isStable_fullSubcategory hD) (hS.isStable_fullSubcategory hC₂)
    (hS'.isStable_fullSubcategory hD₂) (h.isTStructure_bounded_right hC)
    (h'.isTStructure_bounded_right hD) (h₂.isTStructure_bounded_right hC₂)
    (h₂'.isTStructure_bounded_right hD₂) (E := θ₁) (E' := θ₁')
    (IsTExact.of_comp_ι (e ▸ (IsTExact.ι hC hR).comp (hθ.isTExact hC h)))
    (IsTExact.of_comp_ι (e' ▸ (IsTExact.ι hD hR').comp (hθ'.isTExact hD h'))) hθ₁ hθ₁' ?_).symm
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  have key := (hc.areHomotopic hC hD h h' hθ hθ').comp_left
    ((fullSubcategory C (bounded Q)).ι ▷ (tExactFunctors P Q P' Q' : SSet.{u}))
  have e₁ : ((θ₁ ▷ (tExactFunctors P Q P' Q' : SSet.{u})) ≫
      uncurry ((c ≫ r₁) ≫ (tExactFunctors _ _ _ _).ι)) ≫
        (fullSubcategory (leftCompletion Q' : SSet.{u}) (bounded (leftCompletionClass Q' Q'))).ι =
      ((fullSubcategory C (bounded Q)).ι ▷ _) ≫ (θ ▷ _) ≫
        uncurry (c ≫ (tExactFunctors _ _ _ _).ι) := by
    rw [Category.assoc, Category.assoc c, uncurry_natural_left c, Category.assoc,
      isBoundedRestriction_iff.1 hr₁, whisker_exchange_assoc, uncurry_natural_left c,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, e]
    rfl
  have e₂ : (uncurry (r ≫ (tExactFunctors _ _ _ _).ι) ≫ θ₁') ≫
      (fullSubcategory (leftCompletion Q' : SSet.{u}) (bounded (leftCompletionClass Q' Q'))).ι =
      ((fullSubcategory C (bounded Q)).ι ▷ _) ≫ tExactEval P Q P' Q' ≫ θ' := by
    rw [Category.assoc, e', ← Category.assoc, isBoundedRestriction_iff.1 hr, Category.assoc]
  exact (congrArg₂ AreHomotopic e₁ e₂).mpr key

/-- **Left complete t-structures and left bounded objects.** If the t-structures are left complete,
then the restriction of t-exact functors to the left bounded objects is an equivalence. -/
theorem IsBoundedRestriction.categoricalEquivalences_of_isLeftComplete (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hc : IsLeftComplete Q)
    (hc' : IsLeftComplete Q') {r} (hr : IsBoundedRestriction P Q P' Q' r) :
    SSet.categoricalEquivalences r := by
  have hR := h.isClosedUnderFiberSequences_bounded_right hC
  have hR' := h'.isClosedUnderFiberSequences_bounded_right hD
  have hC₁ := hR.isStable_fullSubcategory hC
  have hD₁ := hR'.isStable_fullSubcategory hD
  have h₁ := h.isTStructure_bounded_right hC
  have h₁' := h'.isTStructure_bounded_right hD
  obtain ⟨c, hc₀, -⟩ := existsUnique_isCompletionFunctor hC hD h h'
  obtain ⟨c₁, hc₁, -⟩ := existsUnique_isCompletionFunctor hC₁ hD₁ h₁ h₁'
  obtain ⟨r₁, hr₁, -⟩ := existsUnique_isBoundedRestriction hC₁ hD₁ h₁ h₁'
  obtain ⟨r₂, hr₂, -⟩ := existsUnique_isBoundedRestriction (h₁.isStable_leftCompletion hC₁)
    (h₁'.isStable_leftCompletion hD₁) (h₁.isTStructure_leftCompletion hC₁)
    (h₁'.isTStructure_leftCompletion hD₁)
  exact categoricalEquivalences_of_comp_comp
    ((categoricalEquivalences_restriction_comp_iff hC hD h h' hr hc₀ hc₁).2
      (hc₀.categoricalEquivalences_of_isLeftComplete hC hD h h' hc hc'))
    ((categoricalEquivalences_completion_comp_iff hC₁ hD₁ h₁ h₁' hr₁ hc₁ hr₂).2
      (hr₁.categoricalEquivalences_of_bounded hC₁ hD₁ h₁ h₁'
        (hR.bounded_inverseImage hC h.2.1 le_rfl) (hR'.bounded_inverseImage hD h'.2.1 le_rfl)))

/-- **Left bounded t-structures and left completions.** If the t-structures are left bounded, then
the functor that sends a t-exact functor to the induced functor between the left completions is an
equivalence. -/
theorem IsCompletionFunctor.categoricalEquivalences_of_bounded (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hb : ∀ X, bounded Q X)
    (hb' : ∀ X, bounded Q' X) {c} (hc : IsCompletionFunctor P Q P' Q' c) :
    SSet.categoricalEquivalences c := by
  have hC₂ := h.isStable_leftCompletion hC
  have hD₂ := h'.isStable_leftCompletion hD
  have h₂ := h.isTStructure_leftCompletion hC
  have h₂' := h'.isTStructure_leftCompletion hD
  obtain ⟨r, hr, -⟩ := existsUnique_isBoundedRestriction hC hD h h'
  obtain ⟨r₂, hr₂, -⟩ := existsUnique_isBoundedRestriction hC₂ hD₂ h₂ h₂'
  obtain ⟨c₂, hc₂, -⟩ := existsUnique_isCompletionFunctor hC₂ hD₂ h₂ h₂'
  obtain ⟨c₃, hc₃, -⟩ := existsUnique_isCompletionFunctor
    ((h₂.isClosedUnderFiberSequences_bounded_right hC₂).isStable_fullSubcategory hC₂)
    ((h₂'.isClosedUnderFiberSequences_bounded_right hD₂).isStable_fullSubcategory hD₂)
    (h₂.isTStructure_bounded_right hC₂) (h₂'.isTStructure_bounded_right hD₂)
  exact categoricalEquivalences_of_comp_comp
    ((categoricalEquivalences_completion_comp_iff hC hD h h' hr hc hr₂).2
      (hr.categoricalEquivalences_of_bounded hC hD h h' hb hb'))
    ((categoricalEquivalences_restriction_comp_iff hC₂ hD₂ h₂ h₂' hr₂ hc₂ hc₃).2
      (hc₂.categoricalEquivalences_of_isLeftComplete hC₂ hD₂ h₂ h₂'
        (h.isLeftComplete_leftCompletion hC) (h'.isLeftComplete_leftCompletion hD)))

end HigherAlgebra.Stable
