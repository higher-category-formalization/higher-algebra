module

public import HigherAlgebra.FilteredObjects.SkeletalExtension
import HigherAlgebra.Limits.RightKanExtensionArrow

/-!
# Constant functors on the pairs with a last stage

We add pairs `(∞, [m])` for all `m ≥ 0` to the pairs `(n, [m])` with `0 ≤ m ≤ n`, and we study the
functors on the larger category which are constant in the first direction (`IsConstantTop`).

* Such a functor is a right Kan extension of its restriction to the pairs `(∞, [m])`, because every
  arrow from `(n, [k])` to such a pair factors uniquely through `(∞, [k])`
  (`isConstantTop_iff_right`).
* It is also a left Kan extension of its restriction to the pairs with finite `n`
  (`isConstantTop_iff_left`). The value at `(∞, [m])` is a colimit over the numbers `n ≥ m`, and
  this ordered set has a least element.

So both restrictions are trivial Kan fibrations.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (restrictFunctors)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### The pairs -/

/-- The pairs `(n, [m])` with `0 ≤ m ≤ n`, where `n` is a natural number or `∞`. -/
abbrev nonemptyPairsTop : ObjectProperty (WithTop ℕ × SimplexCategoryᵒᵖ) :=
  fun a ↦ ∀ n : ℕ, a.1 = n → a.2.unop.len ≤ n

private abbrev E : Type := nonemptyPairsTop.FullSubcategory

/-- The inclusion of the natural numbers into the natural numbers with `∞`. -/
abbrev natToTop : ℕ ⥤ WithTop ℕ := Monotone.functor (f := WithTop.some) WithTop.coe_mono

/-- The inclusion of the pairs with finite `n`. -/
@[expose] def finitePairs :
    nonemptyPairs.FullSubcategory ⥤ nonemptyPairsTop.FullSubcategory :=
  nonemptyPairsTop.lift (nonemptyPairs.ι ⋙ natToTop.prod (𝟭 _)) fun a _ h ↦
    (show a.obj.2.unop.len ≤ a.obj.1 from a.property).trans_eq (WithTop.coe_injective h)

/-- The inclusion of the pairs `(∞, [m])`. -/
@[expose] def lastStage : SimplexCategoryᵒᵖ ⥤ nonemptyPairsTop.FullSubcategory :=
  nonemptyPairsTop.lift (Functor.prod' ((Functor.const _).obj ⊤) (𝟭 _)) fun _ _ h ↦
    (WithTop.top_ne_coe h).elim

/-- The pairs `(n, [m])` with finite `n`. -/
abbrev finiteStages : ObjectProperty nonemptyPairsTop.FullSubcategory := fun a ↦ a.obj.1 ≠ ⊤

/-- The pairs `(∞, [m])`. -/
abbrev infiniteStage : ObjectProperty nonemptyPairsTop.FullSubcategory := fun a ↦ a.obj.1 = ⊤

/-- The projection `(n, [m]) ↦ [m]`. -/
abbrev toSimplexTop : nonemptyPairsTop.FullSubcategory ⥤ SimplexCategoryᵒᵖ :=
  nonemptyPairsTop.ι ⋙ CategoryTheory.Prod.snd _ _

private theorem top_mem (a : SimplexCategoryᵒᵖ) : nonemptyPairsTop (⊤, a) := fun _ h ↦
  (WithTop.top_ne_coe h).elim

private theorem coe_mem {n : ℕ} {a : SimplexCategoryᵒᵖ} (h : a.unop.len ≤ n) :
    nonemptyPairsTop (n, a) := fun _ h' ↦ h.trans_eq (WithTop.coe_injective h')

private theorem hom_ext {x y : E} {f g : x ⟶ y} (h : f.hom.2 = g.hom.2) : f = g :=
  ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) h)

/-- The pairs with finite `n` form a full subcategory. -/
theorem isFullInclusion_finitePairs :
    IsFullInclusion (smallFunctor.{u} finitePairs) (smallProperty finiteStages) := by
  have : finitePairs.Full := ⟨fun f ↦ ⟨ObjectProperty.homMk
    (homOfLE (WithTop.coe_le_coe.1 (leOfHom f.hom.1)), f.hom.2), hom_ext rfl⟩⟩
  have : finitePairs.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun z ↦ z.hom.2) h))⟩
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

/-- The pairs `(∞, [m])` form a full subcategory. -/
theorem isFullInclusion_lastStage :
    IsFullInclusion (smallFunctor.{u} lastStage) (smallProperty infiniteStage) := by
  have : lastStage.Full := ⟨fun f ↦ ⟨f.hom.2, hom_ext rfl⟩⟩
  have : lastStage.Faithful := ⟨fun h ↦ congrArg (fun z ↦ z.hom.2) h⟩
  refine isFullInclusion_smallFunctor (fun x y e ↦ congrArg (fun z ↦ z.obj.2) e) fun x ↦
    ⟨fun hx ↦ ?_, by rintro ⟨a, rfl⟩; rfl⟩
  obtain ⟨⟨n, a⟩, h⟩ := x
  obtain rfl : n = ⊤ := hx
  exact ⟨a, rfl⟩

/-- The arrow in the first direction. -/
private abbrev arrow {n n' : WithTop ℕ} {a : SimplexCategoryᵒᵖ} (h : n ≤ n')
    (q : nonemptyPairsTop (n, a)) (q' : nonemptyPairsTop (n', a)) :
    (⟨(n, a), q⟩ : E) ⟶ ⟨(n', a), q'⟩ :=
  ObjectProperty.homMk (homOfLE h, 𝟙 a)

private theorem arrow_refl {n : WithTop ℕ} {a : SimplexCategoryᵒᵖ} (h : n ≤ n) (q) :
    arrow (a := a) h q q = 𝟙 _ := hom_ext rfl

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor `F` on the pairs `(n, [m])` with `n ≤ ∞` is constant in the first direction if all
maps from `F(n, [m])` to `F(n', [m])` are isomorphisms in the homotopy category. -/
@[expose] def IsConstantTop (F : smallNerve.{u} nonemptyPairsTop.FullSubcategory ⟶ C) : Prop :=
  ∀ (n n' : WithTop ℕ) (a : SimplexCategoryᵒᵖ) (h : n ≤ n') (q) (q'),
    IsIso (smallHom F (ObjectProperty.homMk (homOfLE h, 𝟙 a) :
      (⟨(n, a), q⟩ : nonemptyPairsTop.FullSubcategory) ⟶ ⟨(n', a), q'⟩))

/-! ### The restriction to the infinite pairs -/

/-- The arrow from `(n, a)` to `(∞, a)`. -/
private abbrev arrowToTop (x : E) :
    StructuredArrow (AsSmall.up.obj x) (smallFunctor.{u} lastStage) :=
  .mk (Y := AsSmall.up.obj x.obj.2) (AsSmall.up.map (arrow le_top x.property (top_mem _)))

private theorem existsUnique_toTop (x : E) (y : AsSmall.{u} E)
    (hy : objectsOf (smallProperty infiniteStage) y) (f : AsSmall.up.obj x ⟶ y) :
    ∃! g : (smallFunctor lastStage).obj (arrowToTop x).right ⟶ y,
      (arrowToTop x).hom ≫ g = f := by
  obtain ⟨⟨⟨n, a⟩, h⟩⟩ := y
  obtain rfl : n = ⊤ := hy
  refine ⟨⟨ObjectProperty.homMk (𝟙 _, f.down.hom.2)⟩, ULift.ext (hom_ext (Category.id_comp _)),
    fun g hg ↦ ULift.ext (hom_ext ?_)⟩
  exact (Category.id_comp _).symm.trans (congrArg (fun z ↦ (ULift.down z).hom.2) hg)

/-- A functor is constant in the first direction if and only if it is a right Kan extension of its
restriction to the pairs `(∞, [m])`. -/
theorem isConstantTop_iff_right (F : smallNerve.{u} nonemptyPairsTop.FullSubcategory ⟶ C) :
    IsConstantTop F ↔ IsPointwiseRightKan (smallProperty infiniteStage) F := by
  have key (x : E) := isLimitDiagram_inducedRightCommaCone_iff_isIso
    isFullInclusion_lastStage.property (arrowToTop x) (existsUnique_toTop x) F
  rw [isPointwiseRightKan_iff_forall]
  refine ⟨fun h ⟨x⟩ _ ↦ (key x).2 (h _ _ _ _ _ _), fun h n n' a hn q q' ↦ ?_⟩
  have h' (n q) : IsIso (smallHom F (arrow (a := a) (n := n) (n' := ⊤) le_top q (top_mem a))) := by
    by_cases hn : n = ⊤
    · subst hn
      rw [arrow_refl]
      exact isIso_smallHom F _
    · exact (key ⟨(n, a), q⟩).1 (h _ hn)
  have h₁ := h' n q
  have h₂ := h' n' q'
  rw [show arrow (a := a) le_top q (top_mem a) = arrow hn q q' ≫ arrow le_top q' (top_mem a) from
    hom_ext (Category.id_comp _).symm, smallHom_comp] at h₁
  exact IsIso.of_isIso_comp_right _ (smallHom F (arrow (a := a) (n' := ⊤) le_top q' (top_mem a)))

/-! ### The restriction to the finite pairs -/

/-- The arrows from `(n, a)` to `(∞, a)` for the numbers `n` which are large enough. -/
private abbrev toTopArrows (a : SimplexCategoryᵒᵖ) : AsSmall.{u} {n : ℕ // a.unop.len ≤ n} ⥤
    CostructuredArrow (smallFunctor.{u} finitePairs)
      (AsSmall.up.obj (⟨(⊤, a), top_mem a⟩ : E)) where
  obj n := .mk (Y := AsSmall.up.obj (⟨((ULift.down n).1, a), (ULift.down n).2⟩ :
      nonemptyPairs.FullSubcategory))
    (AsSmall.up.map (arrow le_top (coe_mem (ULift.down n).2) (top_mem a)))
  map f := CostructuredArrow.homMk
    ⟨ObjectProperty.homMk (homOfLE (leOfHom (ULift.down f)), 𝟙 a)⟩
    (ULift.ext (hom_ext (Category.id_comp _)))
  map_id _ := rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ULift.ext (ObjectProperty.hom_ext _
    (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _).symm)))

private theorem hasInitialFactorizations_toTopArrows (a : SimplexCategoryᵒᵖ) :
    HasInitialFactorizations (smallProperty finiteStages) (toTopArrows.{u} a) := by
  rintro ⟨⟨⟨n, b⟩, h⟩⟩ hn f
  cases n with
  | top => exact absurd rfl hn
  | coe n =>
    refine ⟨⟨⟨max n a.unop.len, le_max_right _ _⟩⟩,
      ⟨ObjectProperty.homMk (homOfLE (WithTop.coe_le_coe.2 (le_max_left _ _)), f.down.hom.2)⟩,
      ULift.ext (hom_ext (Category.comp_id _)), fun t g hg ↦ ⟨⟨homOfLE (max_le
        (WithTop.coe_le_coe.1 (leOfHom g.down.hom.1)) (ULift.down t).2)⟩,
        ULift.ext (hom_ext ((Category.comp_id _).trans ?_)),
        fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩⟩
    exact (congrArg (fun z ↦ (ULift.down z).hom.2) hg).symm.trans (Category.comp_id _)

private theorem isWeaklyContractible_ge (a : ℕ) :
    IsWeaklyContractible (nerve (AsSmall.{u} {n : ℕ // a ≤ n})) :=
  isWeaklyContractible_nerve_of_isInitial (c := ⟨⟨a, le_rfl⟩⟩)
    (IsInitial.ofUniqueHom (fun t ↦ ⟨homOfLE (ULift.down t).2⟩) fun _ _ ↦
      ULift.ext (Subsingleton.elim _ _))

private theorem isIso_toTopArrows {F : smallNerve.{u} nonemptyPairs.FullSubcategory ⟶ C}
    (hF : IsConstant F) (a : SimplexCategoryᵒᵖ) {s t : AsSmall.{u} {n : ℕ // a.unop.len ≤ n}}
    (f : s ⟶ t) : IsIso ((homotopyCategoryFunctor F).map ((toTopArrows a).map f).left) := by
  obtain ⟨⟨a⟩⟩ := a
  exact hF a (ULift.down s).1 (ULift.down t).1 (ULift.down s).2 (leOfHom (ULift.down f))

/-- A functor is constant in the first direction if and only if its restriction to the pairs with
finite `n` is constant and it is a left Kan extension of this restriction. -/
theorem isConstantTop_iff_left (F : smallNerve.{u} nonemptyPairsTop.FullSubcategory ⟶ C) :
    IsConstantTop F ↔ IsPointwiseLeftKan (smallProperty finiteStages) F ∧
      IsConstant (smallNerveMap finitePairs ≫ F) := by
  have key (h : IsConstant (smallNerveMap finitePairs ≫ F)) (a) :
      IsColimitDiagram (inducedCommaCone (smallProperty finiteStages) F
        (nerveVertex (AsSmall.up.obj ⟨(⊤, a), top_mem a⟩))) ↔
      ∀ (n : ℕ) (hn : a.unop.len ≤ n), IsIso (smallHom F
        (arrow (a := a) (n := n) (n' := ⊤) le_top (coe_mem hn) (top_mem a))) := by
    rw [isColimitDiagram_inducedCommaCone_iff isFullInclusion_finitePairs.property
      (hasInitialFactorizations_toTopArrows a), isColimitDiagram_costructuredCone_comp_iff
        (isWeaklyContractible_ge _) _ F fun s t f ↦
          (isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ F _).1 (isIso_toTopArrows h a f)]
    exact ⟨fun h n hn ↦ h ⟨⟨n, hn⟩⟩, fun h t ↦ h (ULift.down t).1 (ULift.down t).2⟩
  rw [isPointwiseLeftKan_iff_forall]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ n n' a hn q q' ↦ ?_⟩
  · have h' : IsConstant (smallNerveMap finitePairs ≫ F) := fun k m n hkm hmn ↦
      (isIso_smallHom_smallNerveMap_comp_iff _ F _).2 (h _ _ _ (WithTop.coe_le_coe.2 hmn) _ _)
    refine ⟨?_, h'⟩
    rintro ⟨⟨⟨n, a⟩, q⟩⟩ hd
    obtain rfl : n = ⊤ := not_not.1 hd
    exact (key h' a).2 fun n hn ↦ h _ _ _ _ _ _
  · cases n' with
    | top =>
      cases n with
      | top =>
        change IsIso (smallHom F (arrow hn q q'))
        rw [arrow_refl]
        exact isIso_smallHom F _
      | coe n => exact (key h₂ a).1 (h₁ _ (not_not.2 rfl)) n (q n rfl)
    | coe n' =>
      cases n with
      | top => exact absurd hn (by simp)
      | coe n =>
        obtain ⟨⟨a⟩⟩ := a
        exact (isIso_smallHom_smallNerveMap_comp_iff finitePairs F _).1
          (h₂ a n n' (q n rfl) (WithTop.coe_le_coe.1 hn))

/-! ### The restrictions of constant functors -/

/-- Restriction from the functors which are constant in the first direction to the pairs `(∞, [m])`
is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrict_lastStage :
    trivialKanFibrations (restrictFunctors (E := C) (P := IsConstantTop) (Q := fun _ ↦ True)
      (smallNerveMap.{u} lastStage) fun _ _ ↦ trivial) :=
  isFullInclusion_lastStage.trivialKanFibrations_restrictFunctors_right
    (fun F ↦ (isConstantTop_iff_right F).trans (and_iff_left trivial).symm)
    fun F _ ⟨x⟩ _ ↦ .of_arrow (arrowToTop x) (existsUnique_toTop x) F

/-- Restriction from the functors which are constant in the first direction to the pairs with
finite `n` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrict_finitePairs :
    trivialKanFibrations (restrictFunctors (E := C) (P := IsConstantTop) (Q := IsConstant)
      (smallNerveMap.{u} finitePairs) fun F hF ↦ ((isConstantTop_iff_left F).1 hF).2) :=
  isFullInclusion_finitePairs.trivialKanFibrations_restrictFunctors isConstantTop_iff_left
    fun F hF d hd ↦ by
      obtain ⟨⟨⟨n, a⟩, q⟩⟩ := d
      obtain rfl : n = ⊤ := not_not.1 hd
      exact .of_isWeaklyContractible (isWeaklyContractible_ge _)
        (hasInitialFactorizations_toTopArrows a) fun _ _ ↦ isIso_toTopArrows hF a

/-- The composite of a simplicial object with the projection is constant in the first direction. -/
theorem isConstantTop_toSimplexTop (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    IsConstantTop (smallNerveMap toSimplexTop ≫ X) := fun _ _ a _ _ _ ↦
  (isIso_smallHom_smallNerveMap_comp_iff toSimplexTop X _).2 (isIso_smallHom X (𝟙 a))

end HigherAlgebra.FilteredObjects
