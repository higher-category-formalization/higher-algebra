module

public import HigherAlgebra.GappedObjects.Basic
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherAlgebra.GappedObjects.Restriction
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.WellOrderedDiagrams
-- The definition of `natTransWhiskerLeft` is not exposed. The public lemmas compute it only on
-- classes of transformations, and no public lemma describes when two such classes are equal. We use
-- the definition only in `natTransWhiskerLeft_eq` below.
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# Gapped objects that extend a functor

Let `I` be a partially ordered set and let `X` be a functor from `I` to a stable quasicategory `C`.
We add a new least element `⊥` to `I`. An extension of `X` is a gapped object `Y` over `WithBot I`
with `Y (⊥, i) = X i`. Then `Y (i, j)` is the cofiber of `X i ⟶ X j`. If `I` is the set of integers,
then `X` is a filtered object.

Every functor has an extension. Two extensions `Y` and `Y'` of `X` are isomorphic: there is exactly
one morphism from `Y` to `Y'` in the homotopy category of functors that restricts to the identity of
`X`, and it is an isomorphism. The reason is that the restriction of gapped objects to the pairs
`(⊥, i)` is a trivial Kan fibration. So the space of extensions of `X` is contractible.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherAlgebra.Stable (IsStable)
open SSet (functionSpaceVertexEquiv mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}}

variable (I) in
/-- The map `i ↦ (⊥, i)` from `I` to the pairs in `I` with a new least element. -/
@[expose] def pairsFromBot : nerve I ⟶ nerve (OrderedPairs (WithBot I)) :=
  nerveMap (Monotone.functor (f := fun i : I ↦ (⟨(⊥, (i : WithBot I)), bot_le⟩ :
    OrderedPairs (WithBot I))) fun _ _ h ↦ ⟨le_rfl, WithBot.coe_le_coe.2 h⟩)

/-- A gapped object `Y` over `WithBot I` extends the functor `X` from `I` if `Y (⊥, i) = X i`. -/
@[expose] def IsExtension (X : nerve I ⟶ C) (Y : nerve (OrderedPairs (WithBot I)) ⟶ C) : Prop :=
  IsGapped Y ∧ pairsFromBot I ≫ Y = X

/-- The first arrow of the cofiber sequence of `⊥ ≤ i ≤ j` in an extension of `X` is the arrow
`X i ⟶ X j`. -/
theorem IsExtension.squareTopEdge_cornerSquare {X : nerve I ⟶ C}
    {Y : nerve (OrderedPairs (WithBot I)) ⟶ C} (hY : IsExtension X Y) {i j : I} (h : i ≤ j) :
    squareTopEdge (cornerSquare Y (bot_le : ⊥ ≤ (i : WithBot I)) (WithBot.coe_le_coe.2 h)) =
      SSet.yonedaEquiv.symm ((nerve.edgeMk (homOfLE h)).map X).edge := by
  obtain ⟨-, rfl⟩ := hY
  have e : SSet.yonedaEquiv.symm ((nerve.edgeMk (homOfLE h)).map (pairsFromBot I ≫ Y)).edge =
      (SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge ≫ pairsFromBot I) ≫ Y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [e, squareTopEdge, cornerSquare_eq, ← Category.assoc]
  congr 1
  refine nerve_hom_ext_of_vertices fun x ↦ ?_
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases a <;> rfl

variable [C.Quasicategory]

omit [C.Quasicategory] in
/-- Restriction along an order-preserving map is a functor between the quasicategories of gapped
objects. -/
theorem exists_gapped_restriction {J : Type u} [PartialOrder J] (f : J →o I) (C : SSet.{u}) :
    ∃ r : (gapped I C : SSet.{u}) ⟶ gapped J C,
      r ≫ (gapped J C).ι = (gapped I C).ι ≫ (pre (OrderedPairs.map f)).app C := by
  refine ⟨SSet.Subcomplex.lift ((gapped I C).ι ≫ (pre (OrderedPairs.map f)).app C)
    ((range_le_gapped_iff _).2 fun x ↦ ?_), rfl⟩
  have h : IsGapped ((functionSpaceVertexEquiv _ C).symm x.1) :=
    (mem_gapped_iff _).1 ((Equiv.apply_symm_apply _ _).symm ▸ x.2)
  exact h.map f

/-- **Restriction to the added row.** For a stable quasicategory the restriction of the gapped
objects over `WithBot I` to the pairs `(⊥, i)` is a trivial Kan fibration to the functors on `I`. -/
theorem trivialKanFibrations_pairsFromBot (hC : IsStable C) :
    trivialKanFibrations
      ((gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C) := by
  let f : nerve I ⟶ nerve {i : WithBot I // i ≠ ⊥} :=
    nerveMap (Monotone.functor (f := fun i : I ↦ (⟨i, WithBot.coe_ne_bot⟩ :
      {i : WithBot I // i ≠ ⊥})) fun _ _ h ↦ WithBot.coe_le_coe.2 h)
  let g : nerve {i : WithBot I // i ≠ ⊥} ⟶ nerve I :=
    nerveMap (Monotone.functor (f := fun i : {i : WithBot I // i ≠ ⊥} ↦ i.1.unbot i.2) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ (h : a ≤ b)
      rwa [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]))
  let e : nerve {i : WithBot I // i ≠ ⊥} ⟶ nerve (OrderedPairs (WithBot I)) :=
    nerveMap (Monotone.functor (f := fun i : {i : WithBot I // i ≠ ⊥} ↦ (⟨(⊥, i.1), bot_le⟩ :
      OrderedPairs (WithBot I))) fun _ _ h ↦ ⟨le_rfl, h⟩)
  have hfg : f ≫ g = 𝟙 _ := nerve_hom_ext_of_vertices fun _ ↦ rfl
  have hgf : g ≫ f = 𝟙 _ := nerve_hom_ext_of_vertices fun _ ↦ Subtype.ext (WithBot.coe_unbot _ _)
  have he : pairsFromBot I = f ≫ e := nerve_hom_ext_of_vertices fun _ ↦ rfl
  have pre_comp {K L M : SSet.{u}} (a : K ⟶ L) (b : L ⟶ M) :
      (pre (a ≫ b)).app C = (pre b).app C ≫ (pre a).app C := by
    rw [MonoidalClosed.pre_map]; rfl
  have : IsIso ((pre f).app C) := by
    refine ⟨(pre g).app C, ?_, ?_⟩ <;> rw [← pre_comp] <;> simp [hfg, hgf]
  rw [he, pre_comp, ← Category.assoc]
  exact MorphismProperty.comp_mem _ _ _ (trivialKanFibrations_restriction hC.1
    (Stable.isStable_iff_isStableQuasicategory.1 hC).hasPushouts fun _ ↦ rfl)
    (MorphismProperty.of_isIso _ _)

/-- Every lifting problem for the restriction of gapped objects to the pairs `(⊥, i)` against a
monomorphism has a solution. For the inclusion of the boundary of a simplex and a constant map this
says that the space of extensions of a functor is contractible. -/
theorem exists_lift_pairsFromBot (hC : IsStable C) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (f : A ⟶ (gapped (WithBot I) C : SSet.{u})) (g : B ⟶ (ihom (nerve I)).obj C)
    (w : f ≫ (gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C = i ≫ g) :
    ∃ k : B ⟶ (gapped (WithBot I) C : SSet.{u}), i ≫ k = f ∧
      k ≫ (gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C = g := by
  have h := trivialKanFibrations_pairsFromBot (I := I) hC
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h i (.infer_property _)
  have sq : CommSq f i ((gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C) g := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

omit [C.Quasicategory] in
private theorem pre_pairsFromBot_app (Y : nerve (OrderedPairs (WithBot I)) ⟶ C) :
    ((pre (pairsFromBot I)).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C Y) =
      functionSpaceVertexEquiv _ C (pairsFromBot I ≫ Y) := by
  apply (functionSpaceVertexEquiv _ C).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every functor from `I` to a stable quasicategory has an extension to a gapped object. -/
theorem exists_isExtension (hC : IsStable C) (X : nerve I ⟶ C) : ∃ Y, IsExtension X Y := by
  have hi : Limits.IsInitial ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.isInitialBot
  obtain ⟨k, -, h⟩ := exists_lift_pairsFromBot hC (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (hi.to _)
    (SSet.const (functionSpaceVertexEquiv _ C X)) (hi.hom_ext _ _)
  obtain ⟨Y, hY⟩ := (functionSpaceVertexEquiv _ C).surjective (SSet.yonedaEquiv k).1
  refine ⟨Y, (mem_gapped_iff Y).1 (hY ▸ (SSet.yonedaEquiv k).2),
    (functionSpaceVertexEquiv _ C).injective ?_⟩
  rw [← pre_pairsFromBot_app, hY]
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
  exact (SSet.yonedaEquiv_comp k ((gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C)).symm

/-! ### Comparison of two extensions -/

variable {X : nerve I ⟶ C} {Y Y' Y'' : nerve (OrderedPairs (WithBot I)) ⟶ C}

omit [PartialOrder I] [C.Quasicategory] in
/-- Restriction along `k` is the action of the functor given by restriction of functors, up to the
identifications of the end points. -/
private theorem natTransWhiskerLeft_eq {K L : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ C} {f' g' : L ⟶ C}
    (hf : k ≫ f = f') (hg : k ≫ g = g') : ∃ p q, natTransWhiskerLeft k hf hg =
      fun φ ↦ eqToHom p ≫ (mapHomotopyCategory ((pre k).app C)).map φ ≫ eqToHom q :=
  ⟨_, _, rfl⟩

/-- For two extensions of functors, restriction to the pairs `(⊥, i)` is a bijection on morphisms in
the homotopy categories of functors. -/
theorem IsExtension.bijective_natTransWhiskerLeft (hC : IsStable C) {X' : nerve I ⟶ C}
    (hY : IsExtension X Y) (hY' : IsExtension X' Y') :
    Function.Bijective (natTransWhiskerLeft (pairsFromBot I) hY.2 hY'.2) := by
  let J := mapHomotopyCategory (gapped (WithBot I) C).ι
  let K := mapHomotopyCategory ((pre (pairsFromBot I)).app C)
  have h₁ : (mapHomotopyCategory
      ((gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms (by
        simpa only [trivialKanFibrations_eq_rlp_monomorphisms] using
          trivialKanFibrations_pairsFromBot (I := I) hC))
  rw [show mapHomotopyCategory ((gapped (WithBot I) C).ι ≫ (pre (pairsFromBot I)).app C) = J ⋙ K
    from congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)] at h₁
  obtain ⟨ff⟩ : Nonempty J.FullyFaithful := (isFullyFaithful_fullSubcategory_ι _).ordinary
  have := ff.full
  have key : Function.Bijective fun φ : functorHomotopyObj Y ⟶ functorHomotopyObj Y' ↦
      K.map φ := by
    let y : (gapped (WithBot I) C : SSet.{u}).HomotopyCategory :=
      mk ⟨functionSpaceVertexEquiv _ C Y, (mem_gapped_iff Y).2 hY.1⟩
    let y' : (gapped (WithBot I) C : SSet.{u}).HomotopyCategory :=
      mk ⟨functionSpaceVertexEquiv _ C Y', (mem_gapped_iff Y').2 hY'.1⟩
    constructor
    · intro φ ψ h
      obtain ⟨φ, rfl⟩ := J.map_surjective (X := y) (Y := y') φ
      obtain ⟨ψ, rfl⟩ := J.map_surjective (X := y) (Y := y') ψ
      exact congrArg J.map ((J ⋙ K).map_injective h)
    · intro ψ
      obtain ⟨φ, h⟩ := (J ⋙ K).map_surjective (X := y) (Y := y') ψ
      exact ⟨J.map φ, h⟩
  have sandwich {D : Type u} [Category.{u} D] {a b c d : D} (p : a = b) (q : c = d) :
      Function.Bijective fun φ : b ⟶ c ↦ eqToHom p ≫ φ ≫ eqToHom q := by
    subst p q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Function.bijective_id
  obtain ⟨p, q, h⟩ := natTransWhiskerLeft_eq (pairsFromBot I) hY.2 hY'.2
  rw [h]
  exact (sandwich p q).comp key

/-- A morphism between two extensions of `X` in the homotopy category of functors is a comparison if
it restricts to the identity of `X`. -/
abbrev IsExtension.IsComparison (hY : IsExtension X Y) (hY' : IsExtension X Y')
    (θ : functorHomotopyObj Y ⟶ functorHomotopyObj Y') : Prop :=
  natTransWhiskerLeft (pairsFromBot I) hY.2 hY'.2 θ = 𝟙 (functorHomotopyObj X)

/-- There is exactly one comparison between two extensions of a functor. -/
theorem IsExtension.existsUnique_isComparison (hC : IsStable C) (hY : IsExtension X Y)
    (hY' : IsExtension X Y') : ∃! θ, hY.IsComparison hY' θ :=
  (hY.bijective_natTransWhiskerLeft hC hY').existsUnique _

omit [C.Quasicategory] in
/-- The identity is a comparison. -/
theorem IsExtension.isComparison_id (hY : IsExtension X Y) : hY.IsComparison hY (𝟙 _) :=
  natTransWhiskerLeft_id _ _

omit [C.Quasicategory] in
/-- Composites of comparisons are comparisons. -/
theorem IsExtension.IsComparison.comp {hY : IsExtension X Y} {hY' : IsExtension X Y'}
    {hY'' : IsExtension X Y''} {θ : functorHomotopyObj Y ⟶ functorHomotopyObj Y'}
    {θ' : functorHomotopyObj Y' ⟶ functorHomotopyObj Y''} (h : hY.IsComparison hY' θ)
    (h' : hY'.IsComparison hY'' θ') : hY.IsComparison hY'' (θ ≫ θ') := by
  rw [IsExtension.IsComparison, natTransWhiskerLeft_comp _ hY.2 hY'.2 hY''.2, h, h',
    Category.comp_id]

/-- A comparison has an inverse, and the inverse is a comparison. -/
theorem IsExtension.IsComparison.exists_inverse (hC : IsStable C) {hY : IsExtension X Y}
    {hY' : IsExtension X Y'} {θ : functorHomotopyObj Y ⟶ functorHomotopyObj Y'}
    (h : hY.IsComparison hY' θ) :
    ∃ θ', hY'.IsComparison hY θ' ∧ θ ≫ θ' = 𝟙 _ ∧ θ' ≫ θ = 𝟙 _ := by
  obtain ⟨θ', h', -⟩ := hY'.existsUnique_isComparison hC hY
  exact ⟨θ', h', (hY.existsUnique_isComparison hC hY).unique (h.comp h') hY.isComparison_id,
    (hY'.existsUnique_isComparison hC hY').unique (h'.comp h) hY'.isComparison_id⟩

/-- A comparison is an isomorphism. -/
theorem IsExtension.IsComparison.isIso (hC : IsStable C) {hY : IsExtension X Y}
    {hY' : IsExtension X Y'} {θ : functorHomotopyObj Y ⟶ functorHomotopyObj Y'}
    (h : hY.IsComparison hY' θ) : IsIso θ := by
  obtain ⟨θ', -, h₁, h₂⟩ := h.exists_inverse hC
  exact ⟨θ', h₁, h₂⟩

end HigherAlgebra.GappedObjects
