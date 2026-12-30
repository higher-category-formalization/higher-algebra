module

public import HigherAlgebra.FilteredObjects.ConstantFunctors
public import HigherAlgebra.FilteredObjects.SkeletalRow
import HigherAlgebra.FilteredObjects.Skeleta
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Nerve.SmallKanExtensions

/-!
# Colimits of the skeleta of a simplicial object

Let `X` be a simplicial object of a quasicategory `C` with finite colimits. A functor `F` on the
pairs `(n, [m])` with `-1 ≤ m ≤ n` is associated to `X` (`IsAssociated`) if it is given by `X` on
the pairs with `0 ≤ m` and is a left Kan extension from these pairs. The filtered object of `X` is
`n ↦ F(n, [-1])`. We show that `F(k, [-1])` is the colimit of the `k`-skeleton of `X`.

* `IsAssociated.isPointwiseLeftKan_truncatedRow`: the row `F(k, -)` is a colimit cone on the
  restriction of `X` to the ordinals `[m]` with `m ≤ k`.
* `exists_isSkeletonOf`: the skeleta exist.
* `IsAssociated.exists_isRealization`: the row `F(k, -)` extends to a colimit cone on the
  `k`-skeleton.
* `IsRealization.exists_homotopy` and `IsAssociated.exists_edge`: the map
  `F(k, [-1]) ⟶ F(k + 1, [-1])` is the map of colimits which is given by the map of skeleta.

For the first two statements we extend `F` to all pairs `(n, [m])` such that every row is a left Kan
extension from the ordinals `[m]` with `0 ≤ m ≤ n`. For the third one we glue the skeleton and the
row along their common part. The last one holds because a transformation from a left Kan extension
is determined by its restriction.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (fst)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### Definitions -/

/-- The inclusion of the opposite of the simplex category into the opposite of the augmented simplex
category. -/
abbrev simplexInclusion : SimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategoryᵒᵖ :=
  AugmentedSimplexCategory.inclusion.op

/-- The ordinals `[m]` with `0 ≤ m`. -/
abbrev nonemptyOrdinals : ObjectProperty AugmentedSimplexCategoryᵒᵖ := fun a ↦
  0 ≤ augmentedSimplexDegree a.unop

/-- The nonempty ordinals come from the simplex category. -/
theorem exists_simplexInclusion_obj_eq {a : AugmentedSimplexCategoryᵒᵖ}
    (h : 0 ≤ augmentedSimplexDegree a.unop) : ∃ b, simplexInclusion.obj b = a := by
  obtain ⟨a⟩ := a
  cases a with
  | star => exact absurd (show (0 : ℤ) ≤ -1 from h) (by decide)
  | of a => exact ⟨op a, rfl⟩

/-- The ordinals `[m]` with `0 ≤ m ≤ k`. -/
abbrev simplicesLE (k : ℕ) : ObjectProperty SimplexCategoryᵒᵖ := fun a ↦ a.unop.len ≤ k

/-- The ordinals `[m]` with `-1 ≤ m ≤ k`. -/
abbrev ordinalsLE (k : ℕ) : ObjectProperty AugmentedSimplexCategoryᵒᵖ := fun a ↦
  augmentedSimplexDegree a.unop ≤ k

/-- The functor `[m] ↦ (k, [m])` on the ordinals with `m ≤ k`. -/
@[expose] def truncatedRow (k : ℕ) :
    (ordinalsLE k).FullSubcategory ⥤ skeletalPairs.FullSubcategory :=
  skeletalPairs.lift (Functor.prod' ((Functor.const _).obj k) (ordinalsLE k).ι) fun a ↦ a.property

variable {C : SSet.{u}}

/-- The functor `F` on the pairs `(n, [m])` with `-1 ≤ m ≤ n` is associated to the simplicial object
`X` if `F(n, [m]) = X_m` for `0 ≤ m`, and if `F` is a left Kan extension from these pairs. Then
`n ↦ F(n, [-1])` is the filtered object of `X`. -/
@[expose] def IsAssociated (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) : Prop :=
  smallNerveMap nonemptyInclusion ≫ F = smallNerveMap toSimplex ≫ X ∧
    IsPointwiseLeftKan (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F

/-- The augmented simplicial object `V` is a colimit cone on the simplicial object `X`. -/
@[expose] def IsRealization (V : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) : Prop :=
  smallNerveMap simplexInclusion ≫ V = X ∧ IsPointwiseLeftKan (smallProperty nonemptyOrdinals) V

/-- The simplicial object `Y` is the `k`-skeleton of `X`. This means that `Y` is a left Kan
extension of the restriction of `X` to the ordinals `[m]` with `m ≤ k`. -/
@[expose] def IsSkeletonOf (k : ℕ) (X Y : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) : Prop :=
  smallNerveMap (simplicesLE k).ι ≫ Y = smallNerveMap (simplicesLE k).ι ≫ X ∧
    IsPointwiseLeftKan (smallProperty (simplicesLE k)) Y

variable [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}

/-! ### Existence -/

/-- A functor which is associated to a simplicial object is skeletal. -/
theorem IsAssociated.isSkeletal (hF : IsAssociated X F) : IsSkeletal F :=
  (isSkeletal_iff F).2 ⟨hF.2, hF.1 ▸ isConstant_toSimplex X⟩

/-- Every simplicial object has an associated functor on the pairs `(n, [m])` with `m ≤ n`. -/
theorem exists_isAssociated (hC : AdmitsFiniteColimits C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) : ∃ F, IsAssociated X F := by
  obtain ⟨F, hF, h⟩ := exists_extension_of_trivialKanFibrations
    (trivialKanFibrations_restrictNonempty hC) _ (isConstant_toSimplex X)
  exact ⟨F, h, ((isSkeletal_iff F).1 hF).1⟩

private theorem exists_filtration (hC : AdmitsFiniteColimits C) (hF : IsAssociated X F) :
    ∃ G, IsSkeletalFiltration G ∧ smallNerveMap skeletalPairs.ι ≫ G = F :=
  exists_extension_of_trivialKanFibrations (trivialKanFibrations_restrictSkeletalFiltration hC) _
    hF.isSkeletal

/-! ### Inclusions -/

/-- The ordinals `[m]` with `0 ≤ m ≤ k`. -/
private abbrev midOrdinals (k : ℕ) : ObjectProperty AugmentedSimplexCategoryᵒᵖ := fun a ↦
  0 ≤ augmentedSimplexDegree a.unop ∧ augmentedSimplexDegree a.unop ≤ k

private theorem simplexInclusion_injective : Function.Injective simplexInclusion.obj :=
  fun _ _ h ↦ Opposite.unop_injective (WithInitial.of.inj (congrArg Opposite.unop h))

/-- The inclusion of the ordinals `[m]` with `0 ≤ m` into the ordinals with `-1 ≤ m` is full. -/
theorem isFullInclusion_simplexInclusion :
    IsFullInclusion (smallFunctor.{u} simplexInclusion) (smallProperty nonemptyOrdinals) :=
  isFullInclusion_smallFunctor simplexInclusion_injective fun _ ↦
    ⟨exists_simplexInclusion_obj_eq, fun ⟨_, ha⟩ ↦ ha ▸ Int.natCast_nonneg _⟩

/-- The inclusion of the ordinals `[m]` with `0 ≤ m ≤ k` into the ordinals with `-1 ≤ m ≤ k`. -/
private abbrev truncatedInclusion (k : ℕ) :
    (simplicesLE k).FullSubcategory ⥤ (ordinalsLE k).FullSubcategory :=
  (ordinalsLE k).lift ((simplicesLE k).ι ⋙ simplexInclusion) fun a ↦ Int.ofNat_le.2 a.property

private theorem isFullInclusion_truncatedInclusion (k : ℕ) :
    IsFullInclusion (smallFunctor.{u} (truncatedInclusion k))
      (smallProperty fun a : (ordinalsLE k).FullSubcategory ↦ nonemptyOrdinals a.obj) :=
  have : (truncatedInclusion k ⋙ (ordinalsLE k).ι).Full :=
    inferInstanceAs ((simplicesLE k).ι ⋙ simplexInclusion).Full
  have : (truncatedInclusion k ⋙ (ordinalsLE k).ι).Faithful :=
    inferInstanceAs ((simplicesLE k).ι ⋙ simplexInclusion).Faithful
  have := Functor.Full.of_comp_faithful (truncatedInclusion k) (ordinalsLE k).ι
  have := Functor.Faithful.of_comp (truncatedInclusion k) (ordinalsLE k).ι
  isFullInclusion_smallFunctor (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext
      (simplexInclusion_injective (congrArg (fun x ↦ x.obj) h)))
    fun d ↦ ⟨fun hd ↦ by
      obtain ⟨a, ha⟩ := exists_simplexInclusion_obj_eq hd
      exact ⟨⟨a, Int.ofNat_le.1 ((congrArg (fun x ↦ augmentedSimplexDegree x.unop) ha).trans_le
        d.property)⟩, ObjectProperty.FullSubcategory.ext ha⟩,
      fun ⟨_, ha⟩ ↦ ha ▸ Int.natCast_nonneg _⟩

private theorem isFullInclusion_mid (k : ℕ) :
    IsFullInclusion (smallFunctor.{u} ((simplicesLE k).ι ⋙ simplexInclusion))
      (smallProperty (midOrdinals k)) :=
  isFullInclusion_smallFunctor (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext
      (simplexInclusion_injective h))
    fun d ↦ ⟨fun hd ↦ by
      obtain ⟨a, rfl⟩ := exists_simplexInclusion_obj_eq hd.1
      exact ⟨⟨a, Int.ofNat_le.1 hd.2⟩, rfl⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ ⟨Int.natCast_nonneg _, Int.ofNat_le.2 a.property⟩⟩

/-! ### Skeleta and their colimits -/

/-- **The stages of the filtered object.** For a functor `F` associated to `X`, the row
`[m] ↦ F(k, [m])` is a colimit cone on the restriction of `X` to the ordinals `[m]` with
`m ≤ k`. -/
theorem IsAssociated.isPointwiseLeftKan_truncatedRow (hC : AdmitsFiniteColimits C)
    (hF : IsAssociated X F) (k : ℕ) :
    IsPointwiseLeftKan
      (smallProperty fun a : (ordinalsLE k).FullSubcategory ↦ nonemptyOrdinals a.obj)
      (smallNerveMap (truncatedRow k) ≫ F) := by
  obtain ⟨G, hG, rfl⟩ := exists_filtration hC hF
  refine isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ ?_
  exact (isLeftKanAt_comp_iff_of_full (r := (ordinalsLE k).ι) (P := midOrdinals k)
    (fun z hz ↦ ⟨hz, z.property⟩) (fun y hy _ ↦ ⟨⟨y, hy.2⟩, hy.1, rfl⟩)
      (smallNerveMap (pairsRow k) ≫ G)).2 (hG.isPointwiseLeftKan_row k (fun _ h h' ↦ ⟨h, h'⟩) _)

omit [C.Quasicategory] in
private theorem truncatedInclusion_row (hF : IsAssociated X F) (k : ℕ) :
    smallNerveMap (truncatedInclusion k) ≫ smallNerveMap (truncatedRow k) ≫ F =
      smallNerveMap (simplicesLE k).ι ≫ X :=
  congrArg (smallNerveMap (nonemptyPairs.lift (Functor.prod' ((Functor.const _).obj k)
    (simplicesLE k).ι) fun a ↦ a.property) ≫ ·) hF.1

/-- The skeleta of a simplicial object exist in a quasicategory with finite colimits. -/
theorem exists_isSkeletonOf (hC : AdmitsFiniteColimits C) (k : ℕ)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) : ∃ Y, IsSkeletonOf k X Y := by
  obtain ⟨F, hF⟩ := exists_isAssociated hC X
  obtain ⟨G, hG, hGF⟩ := exists_filtration hC hF
  refine ⟨smallNerveMap simplexInclusion ≫ smallNerveMap (pairsRow k) ≫ G, ?_, ?_⟩
  · rw [← truncatedInclusion_row hF, ← hGF]
    rfl
  · refine isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ ?_
    refine (isLeftKanAt_comp_iff_of_full (P := midOrdinals k)
      (fun z hz ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.2 hz⟩) (fun y hy _ ↦ ?_) _).2
        (hG.isPointwiseLeftKan_row k (fun _ h h' ↦ ⟨h, h'⟩) _)
    obtain ⟨y, rfl⟩ := exists_simplexInclusion_obj_eq hy.1
    exact ⟨y, Int.ofNat_le.1 hy.2, rfl⟩

private theorem isLeftKanAt_mid {k : ℕ} {V : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C}
    (hY : IsPointwiseLeftKan (smallProperty (simplicesLE k)) (smallNerveMap simplexInclusion ≫ V))
    {d : AugmentedSimplexCategoryᵒᵖ} (hd : nonemptyOrdinals d) :
    IsLeftKanAt (midOrdinals k) V d := by
  obtain ⟨d, rfl⟩ := exists_simplexInclusion_obj_eq hd
  refine (isLeftKanAt_comp_iff_of_full (r := simplexInclusion) (P' := simplicesLE k)
    (fun z hz ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.2 hz⟩) (fun y hy _ ↦ ?_) V).1 (hY _)
  obtain ⟨y, rfl⟩ := exists_simplexInclusion_obj_eq hy.1
  exact ⟨y, Int.ofNat_le.1 hy.2, rfl⟩

/-- A cone on the `k`-skeleton is a colimit cone if and only if it is a left Kan extension from the
ordinals `[m]` with `0 ≤ m ≤ k`. -/
private theorem isPointwiseLeftKan_mid_iff {k : ℕ} {Y : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    (hY : IsPointwiseLeftKan (smallProperty (simplicesLE k)) Y)
    {V : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C}
    (hV : smallNerveMap simplexInclusion ≫ V = Y) :
    IsPointwiseLeftKan (smallProperty nonemptyOrdinals) V ↔
      IsPointwiseLeftKan (smallProperty (midOrdinals k)) V := by
  subst hV
  exact isPointwiseLeftKan_smallProperty_iff_of_le (fun _ h ↦ h.1) fun d hd ↦ isLeftKanAt_mid hY hd

/-- **The colimit of the skeleton.** Let `F` be associated to `X`, and let `Y` be a `k`-skeleton of
`X`. Then the row `[m] ↦ F(k, [m])` extends to a colimit cone on `Y`. So `F(k, [-1])` is the colimit
of the `k`-skeleton. -/
theorem IsAssociated.exists_isRealization (hC : AdmitsFiniteColimits C) (hF : IsAssociated X F)
    {k : ℕ} {Y : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C} (hY : IsSkeletonOf k X Y) :
    ∃ V, IsRealization V Y ∧
      smallNerveMap (ordinalsLE k).ι ≫ V = smallNerveMap (truncatedRow k) ≫ F := by
  obtain ⟨V, hV, hV'⟩ := isFullInclusion_simplexInclusion.exists_extension
    (e := smallFunctor (truncatedInclusion k)) (isFullInclusion_ι (ordinalsLE k))
    (isFullInclusion_ι (simplicesLE k)) (fun x ↦ Int.ofNat_le.symm) rfl
    (fun d ↦ (le_or_gt 0 (augmentedSimplexDegree (ULift.down d).unop)).imp_right fun h ↦ by
      change augmentedSimplexDegree (ULift.down d).unop ≤ k
      lia)
    (fun x y _ _ f ↦ by
      obtain ⟨⟨y⟩⟩ := y
      cases y with
      | star => exact PEmpty.elim (ULift.down f).unop
      | of y => exact Int.natCast_nonneg _)
    (hY.1.trans (truncatedInclusion_row hF k).symm) hY.2
  refine ⟨V, ⟨hV, (isPointwiseLeftKan_mid_iff hY.2 hV).2 ?_⟩, hV'⟩
  refine isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ ?_
  by_cases hd : nonemptyOrdinals d
  · exact isLeftKanAt_mid (hV ▸ hY.2) hd
  · have hd' : ordinalsLE k d := by
      change ¬ (0 : ℤ) ≤ augmentedSimplexDegree d.unop at hd
      change augmentedSimplexDegree d.unop ≤ k
      lia
    refine (isLeftKanAt_comp_iff_of_full (r := (ordinalsLE k).ι) (e := ⟨d, hd'⟩)
      (P' := fun a ↦ nonemptyOrdinals a.obj) (fun z hz ↦ ⟨hz, z.property⟩)
      (fun y hy _ ↦ ⟨⟨y, hy.2⟩, hy.1, rfl⟩) V).1 ?_
    exact hV' ▸ hF.isPointwiseLeftKan_truncatedRow hC k _

/-! ### The maps between the stages -/

/-- A homotopy with constant value. -/
private def constHomotopy {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) : SSet.Homotopy f g where
  h := fst _ _ ≫ f
  h₀ := rfl
  h₁ := h
  rel := ((Subcomplex.isInitialBot (X := A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

omit [C.Quasicategory] in
private theorem IsSkeletonOf.restrict {k : ℕ} {Y : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    (hY : IsSkeletonOf (k + 1) X Y) :
    smallNerveMap (simplicesLE k).ι ≫ Y = smallNerveMap (simplicesLE k).ι ≫ X :=
  congrArg (smallNerveMap (ObjectProperty.ιOfLE (P := simplicesLE k) (P' := simplicesLE (k + 1))
    fun _ h ↦ Nat.le_succ_of_le h) ≫ ·) hY.1

/-- Let `V` and `V'` be colimit cones on the skeleta of `X` for `k` and `k + 1`. Then there is a
transformation from `V` to `V'` which is constant on the ordinals `[m]` with `0 ≤ m ≤ k`. -/
theorem IsRealization.exists_homotopy {k : ℕ} {Y Y' : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    (hY : IsSkeletonOf k X Y) (hY' : IsSkeletonOf (k + 1) X Y')
    {V V' : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C} (hV : IsRealization V Y)
    (hV' : IsRealization V' Y') :
    ∃ α : SSet.Homotopy V V', smallNerveMap ((simplicesLE k).ι ⋙ simplexInclusion) ▷ Δ[1] ≫ α.h =
      fst _ _ ≫ smallNerveMap ((simplicesLE k).ι ⋙ simplexInclusion) ≫ V := by
  refine (isFullInclusion_mid k).exists_homotopy ((isPointwiseLeftKan_mid_iff hY.2 hV.1).1 hV.2)
    (constHomotopy ?_)
  change smallNerveMap (simplicesLE k).ι ≫ smallNerveMap simplexInclusion ≫ V =
    smallNerveMap (simplicesLE k).ι ≫ smallNerveMap simplexInclusion ≫ V'
  rw [hV.1, hV'.1, hY.1, hY'.restrict]

/-- The comparison of a cylinder with the nerve of a product with `0 ⟶ 1`. -/
private def cylinder (K : Type) [SmallCategory K] :
    smallNerve.{u} K ⊗ (Δ[1] : SSet.{u}) ⟶ smallNerve.{u} (K × Fin 2) where
  app n := TypeCat.ofHom fun p ↦
    ((show ComposableArrows (AsSmall.{u} K) n.unop.len from p.1) ⋙ AsSmall.down).prod'
      (stdSimplex.asOrderHom p.2).monotone.functor ⋙ AsSmall.up
  naturality n m f := by ext p; rfl

private theorem ι₀_cylinder (K : Type) [SmallCategory K] : ι₀ ≫ cylinder.{u} K =
    smallNerveMap (Functor.prod' (𝟭 K) ((Functor.const _).obj 0)) := by
  ext n x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (congrArg ULift.up (_root_.Prod.ext rfl (Subsingleton.elim _ _)))

private theorem ι₁_cylinder (K : Type) [SmallCategory K] : ι₁ ≫ cylinder.{u} K =
    smallNerveMap (Functor.prod' (𝟭 K) ((Functor.const _).obj 1)) := by
  ext n x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (congrArg ULift.up (_root_.Prod.ext rfl (Subsingleton.elim _ _)))

/-- The map from the row `k` to the row `k + 1`. -/
private def rowStep (k : ℕ) :
    (ordinalsLE k).FullSubcategory × Fin 2 ⥤ skeletalPairs.FullSubcategory where
  obj a := ⟨(k + a.2.val, a.1.obj), (show ordinalsLE k a.1.obj from a.1.property).trans
    (Int.ofNat_le.2 (Nat.le_add_right _ _))⟩
  map f := ObjectProperty.homMk (homOfLE (Nat.add_le_add_left (leOfHom f.2) k), f.1.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the row `k` to the row `k + 1` on the nonempty ordinals. -/
private def simplexRowStep (k : ℕ) :
    (simplicesLE k).FullSubcategory × Fin 2 ⥤ nonemptyPairs.FullSubcategory where
  obj a := ⟨(k + a.2.val, a.1.obj), le_trans (show a.1.obj.unop.len ≤ k from a.1.property)
    (Nat.le_add_right _ _)⟩
  map f := ObjectProperty.homMk (homOfLE (Nat.add_le_add_left (leOfHom f.2) k), f.1.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

omit [C.Quasicategory] in
private theorem homMk_eq_of_edge_eq {x y x' y' : C _⦋0⦌} {e₁ e₂ : Edge x y}
    (h : homMk e₁ = homMk e₂) (f₁ f₂ : Edge x' y') (h₁ : f₁.edge = e₁.edge)
    (h₂ : f₂.edge = e₂.edge) : homMk f₁ = homMk f₂ := by
  obtain rfl : x' = x := f₁.src_eq.symm.trans ((congrArg (C.δ 1) h₁).trans e₁.src_eq)
  obtain rfl : y' = y := f₁.tgt_eq.symm.trans ((congrArg (C.δ 0) h₁).trans e₁.tgt_eq)
  rwa [Edge.ext h₁, Edge.ext h₂]

/-- The empty ordinal. -/
private abbrev star (k : ℕ) : (ordinalsLE k).FullSubcategory :=
  ⟨op WithInitial.star, show (-1 : ℤ) ≤ k by lia⟩

/-- **The maps of the filtered object.** Let `F` be associated to `X`. Let `V` and `V'` be cones
which extend the rows `k` and `k + 1` of `F`. Then every transformation from `V` to `V'` which is
constant on the ordinals `[m]` with `0 ≤ m ≤ k` has the component `F(k, [-1]) ⟶ F(k + 1, [-1])` at
the cone point. -/
theorem IsAssociated.exists_edge (hC : AdmitsFiniteColimits C) (hF : IsAssociated X F) {k : ℕ}
    {V V' : smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⟶ C}
    (hV : smallNerveMap (ordinalsLE k).ι ≫ V = smallNerveMap (truncatedRow k) ≫ F)
    (hV' : smallNerveMap (ordinalsLE (k + 1)).ι ≫ V' = smallNerveMap (truncatedRow (k + 1)) ≫ F)
    (α : SSet.Homotopy V V')
    (hα : smallNerveMap ((simplicesLE k).ι ⋙ simplexInclusion) ▷ Δ[1] ≫ α.h =
      fst _ _ ≫ smallNerveMap ((simplicesLE k).ι ⋙ simplexInclusion) ≫ V) :
    ∃ e : Edge
        ((smallNerveMap row ≫ F).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj k : AsSmall.{u} ℕ)))
        ((smallNerveMap row ≫ F).app (op ⦋0⦌)
          (nerveVertex (AsSmall.up.obj (k + 1) : AsSmall.{u} ℕ))),
      homMk e = smallHom (smallNerveMap row ≫ F) (homOfLE k.le_succ) ∧
        e.edge = α.h.app (op ⦋1⦌) ((smallNerve.{u} AugmentedSimplexCategoryᵒᵖ).σ 0
          (nerveVertex (AsSmall.up.obj (op WithInitial.star))), SSet.yonedaEquiv (𝟙 Δ[1])) := by
  let vtx (n : ℕ) : (smallNerve.{u} ℕ) _⦋0⦌ := nerveVertex (AsSmall.up.obj n : AsSmall.{u} ℕ)
  let s : (smallNerve.{u} (ordinalsLE k).FullSubcategory) _⦋0⦌ :=
    nerveVertex (AsSmall.up.obj (star k) : AsSmall.{u} _)
  let q : (ordinalsLE k).FullSubcategory ⥤ (ordinalsLE (k + 1)).FullSubcategory :=
    ObjectProperty.ιOfLE fun _ h ↦ h.trans (Int.ofNat_le.2 k.le_succ)
  let α' : SSet.Homotopy (smallNerveMap (truncatedRow k) ≫ F)
      (smallNerveMap (ordinalsLE k).ι ≫ V') :=
    { h := smallNerveMap (ordinalsLE k).ι ▷ Δ[1] ≫ α.h
      h₀ := (congrArg (smallNerveMap (ordinalsLE k).ι ≫ ·) α.h₀).trans hV
      h₁ := congrArg (smallNerveMap (ordinalsLE k).ι ≫ ·) α.h₁
      rel := ((Subcomplex.isInitialBot).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  let β : SSet.Homotopy (smallNerveMap (truncatedRow k) ≫ F)
      (smallNerveMap (ordinalsLE k).ι ≫ V') :=
    { h := cylinder _ ≫ smallNerveMap (rowStep k) ≫ F
      h₀ := congrArg (· ≫ smallNerveMap (rowStep k) ≫ F) (ι₀_cylinder _)
      h₁ := (congrArg (· ≫ smallNerveMap (rowStep k) ≫ F) (ι₁_cylinder _)).trans
        (congrArg (smallNerveMap q ≫ ·) hV').symm
      rel := ((Subcomplex.isInitialBot).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hβ : smallNerveMap (truncatedInclusion k) ▷ Δ[1] ≫ β.h =
      fst _ _ ≫ smallNerveMap (simplicesLE k).ι ≫ X :=
    congrArg (cylinder _ ≫ smallNerveMap (simplexRowStep k) ≫ ·) hF.1
  have hα' : smallNerveMap (truncatedInclusion k) ▷ Δ[1] ≫ α'.h =
      fst _ _ ≫ smallNerveMap (simplicesLE k).ι ≫ X :=
    hα.trans (congrArg (fst _ _ ≫ ·) ((congrArg (smallNerveMap (truncatedInclusion k) ≫ ·) hV).trans
      (truncatedInclusion_row hF k)))
  have key : homMk (homEdge α' s) = homMk (homEdge β s) :=
    (isFullInclusion_truncatedInclusion k).homMk_homEdge_eq
      (hF.isPointwiseLeftKan_truncatedRow hC k) (hα'.trans hβ.symm) s
  have he : (homEdge β s).edge =
      ((nerve.edgeMk (AsSmall.up.map (homOfLE k.le_succ) : (AsSmall.up.obj k : AsSmall.{u} ℕ) ⟶
        AsSmall.up.obj (k + 1))).map (smallNerveMap row ≫ F)).edge := by
    rw [homEdge_edge]
    change F.app (op ⦋1⦌) _ = F.app (op ⦋1⦌) _
    refine congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
    exact congrArg ULift.up (pairs_hom_ext (Quiver.Hom.unop_inj
      (WithInitial.starInitial.hom_ext _ _)))
  have h₀ : V.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op WithInitial.star))) =
      (smallNerveMap row ≫ F).app (op ⦋0⦌) (vtx k) :=
    ConcreteCategory.congr_hom (congr_app hV (op ⦋0⦌)) s
  have h₁ : V'.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op WithInitial.star))) =
      (smallNerveMap row ≫ F).app (op ⦋0⦌) (vtx (k + 1)) :=
    ConcreteCategory.congr_hom (congr_app hV' (op ⦋0⦌))
      (nerveVertex (AsSmall.up.obj (star (k + 1)) : AsSmall.{u} _))
  let e := homEdge α (nerveVertex (AsSmall.up.obj (op WithInitial.star)))
  refine ⟨.mk e.edge (e.src_eq.trans h₀) (e.tgt_eq.trans h₁), ?_, homEdge_edge α _⟩
  have hα'e : (homEdge α' s).edge = e.edge := by
    rw [homEdge_edge, homEdge_edge]
    rfl
  exact homMk_eq_of_edge_eq key _ ((nerve.edgeMk (AsSmall.up.map (homOfLE k.le_succ) :
    (AsSmall.up.obj k : AsSmall.{u} ℕ) ⟶ AsSmall.up.obj (k + 1))).map (smallNerveMap row ≫ F))
      hα'e.symm he.symm

end HigherAlgebra.FilteredObjects
