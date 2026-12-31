module

public import HigherAlgebra.DoldKan.LatchingSummand
public import HigherAlgebra.FilteredObjects.ShiftedStages
public import HigherAlgebra.Nerve.SmallNerveProducts
public import HigherAlgebra.Pointed.CofiberSequences
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Pointed.CofiberDiagrams
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Stable.ColimitsOfCofiberDiagrams
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The cells of a simplicial object

Let `X` be a simplicial object of a stable quasicategory `C`, and let `F` be the functor on the
pairs `(n, [m])` with `-1 ≤ m < n` that is strictly associated to `X`. So `F(n, [m]) = X_m` for
`0 ≤ m`, and the row `D(n) = F(n, [-1])` is a filtered object.

Fix `n`, and let `[m]` be an ordinal with `-1 ≤ m ≤ n`. The arrow from the pair `(n, [m])` to the
pair `(n + 1, [m])` is defined for `m < n`. We extend these arrows to `m = n` by a left Kan
extension, and we add their cofibers. The result is a diagram `B` of cofiber sequences
`B₀₀[m] ⟶ B₁₀[m] ⟶ B₁₁[m]`, and `B₀₁` is zero. We call `B` a cell (`IsSkeletalCell`). The square of
`B` at the empty ordinal is a given cofiber sequence `σ` with the top edge `D(n) ⟶ D(n + 1)`.

* `exists_isSkeletalCell` : there is a cell for every such `σ`.
* `IsSkeletalCell.isPointwiseLeftKan_source`, `IsSkeletalCell.smallNerveMap_source_eq` and
  `IsSkeletalCell.smallNerveMap_target_eq` : on the nonempty ordinals, `B₁₀` is the restriction of
  `X`, and `B₀₀` is a left Kan extension of the restriction of `X` to the `[m]` with `m < n`.
* `IsSkeletalCell.isIso_smallHom_topArrow` and `IsSkeletalCell.isZero` : for `0 ≤ m < n` the arrow
  `B₀₀[m] ⟶ B₁₀[m]` is an isomorphism, and `B₁₁[m]` is a zero object.
* `IsSkeletalCell.exists_isLatchingObject` : the arrow `B₀₀[n] ⟶ B₁₀[n] = X_n` is the map from the
  latching object of `X` to `X_n`.
* `IsSkeletalCell.existsUnique_iso` : a splitting of `X` in the homotopy category identifies the
  cofiber `B₁₁[n]` with the `n`-th summand.

For the existence we need the left Kan extension at the pair `([n], 0)` only. All arrows to this
pair come from the `[m]` with `0 ≤ m < n`, where the values are those of `X`. So the colimit is the
value of the `(n - 1)`-skeleton of `X` at `[n]`. The latching object is a colimit over the
surjections from `[n]`. It is the same colimit, because every arrow of the simplex category is a
surjection followed by an injection.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (fst lift)
open HigherAlgebra.DoldKan HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsZero)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (mk)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### Definitions -/

/-- The inclusion of the simplices `[m]` with `m ≤ n` into the ordinals `[m]` with `-1 ≤ m ≤ n`. -/
abbrev ordinalInclusion (n : ℕ) :
    (simplicesLE n).FullSubcategory ⥤ (ordinalsLE n).FullSubcategory :=
  (ordinalsLE n).lift ((simplicesLE n).ι ⋙ simplexInclusion) fun a ↦ Int.ofNat_le.2 a.property

/-- The simplex `[n]` as an ordinal `[m]` with `-1 ≤ m ≤ n`. -/
abbrev topOrdinal (n : ℕ) : (ordinalsLE n).FullSubcategory :=
  ⟨simplexInclusion.obj (op ⦋n⦌), le_rfl⟩

/-- The empty ordinal as an ordinal `[m]` with `-1 ≤ m ≤ n`. -/
abbrev emptyOrdinal (n : ℕ) : (ordinalsLE n).FullSubcategory :=
  ⟨op WithInitial.star, (by lia : (-1 : ℤ) ≤ n)⟩

/-- The functor `e ↦ n + e`. -/
abbrev addFunctor (n : ℕ) : Fin 2 ⥤ ℕ :=
  Monotone.functor (f := fun e ↦ n + e.val) fun _ _ h ↦ Nat.add_le_add_left h n

/-- The pairs `([m], e)` with `m < n + e`. Only the pair `([n], 0)` is left out. -/
abbrev lowerPairs (n : ℕ) : ObjectProperty ((ordinalsLE n).FullSubcategory × Fin 2) := fun a ↦
  augmentedSimplexDegree a.1.obj.unop < (n + a.2.val : ℕ)

/-- The functor `([m], e) ↦ (n + e, [m])`. -/
abbrev lowerPairsToStrict (n : ℕ) :
    (lowerPairs n).FullSubcategory ⥤ strictPairs.FullSubcategory :=
  strictPairs.lift ((lowerPairs n).ι ⋙ Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ addFunctor n)
    (CategoryTheory.Prod.fst _ _ ⋙ (ordinalsLE n).ι)) fun a ↦ a.property

/-- The functor that sends a surjection from `[n]` to its target, as a simplex `[m]` with
`m ≤ n`. -/
abbrev surjectionTargetLE (n : ℕ) :
    (surjections n).FullSubcategoryᵒᵖ ⥤ (simplicesLE n).FullSubcategory :=
  (simplicesLE n).lift (surjectionTarget n) fun f ↦
    have := SimplexCategory.epi_iff_surjective.2 f.unop.property
    SimplexCategory.len_le_of_epi f.unop.obj.hom

/-- The simplices `[m]` with `m < n`, among those with `m ≤ n`. -/
abbrev simplicesLT (n : ℕ) : ObjectProperty (simplicesLE n).FullSubcategory := fun a ↦
  a.obj.unop.len < n

variable {C : SSet.{u}}

/-- The arrow `(0, 0) ⟶ (1, 0)` of the square at `a`. -/
abbrev topArrow {n : ℕ} (a : (ordinalsLE n).FullSubcategory) :
    (a, ((0 : Fin 2), (0 : Fin 2))) ⟶ (a, (1, 0)) :=
  (𝟙 a, (homOfLE (Fin.zero_le _), 𝟙 _))

/-- The arrow `(1, 0) ⟶ (1, 1)` of the square at `a`. -/
abbrev rightArrow {n : ℕ} (a : (ordinalsLE n).FullSubcategory) :
    (a, ((1 : Fin 2), (0 : Fin 2))) ⟶ (a, (1, 1)) :=
  (𝟙 a, (𝟙 _, homOfLE (Fin.zero_le _)))

/-- Let `F` be a functor on the pairs `(n, [m])` with `-1 ≤ m < n`. The diagram `B` of squares on
the ordinals `[m]` with `-1 ≤ m ≤ n` is an `n`-th cell of `F` with the square `σ` if

* its top edges are the arrows `F(n, [m]) ⟶ F(n + 1, [m])` where these are defined,
* its top edges are a left Kan extension of their restriction to the pairs `([m], e)` with
  `m < n + e`,
* all its squares are cofiber sequences,
* its square at the empty ordinal is `σ`. -/
@[expose] def IsSkeletalCell [C.Quasicategory]
    (F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C) (n : ℕ)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C) : Prop :=
  smallNerveMap ((lowerPairs n).ι ⋙ topInclusion _) ≫ B =
      smallNerveMap (lowerPairsToStrict n) ≫ F ∧
    IsPointwiseLeftKan (smallProperty (lowerPairs n)) (smallNerveMap (topInclusion _) ≫ B) ∧
    (∀ a, IsZero C (B.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (a, (0, 1))))) ∧
      IsPushoutSquare (squareInclusion a ≫ B)) ∧
    squareInclusion (emptyOrdinal n) ≫ B = σ

variable [C.Quasicategory] {n : ℕ}

/-! ### Arrows to the largest ordinal -/

private theorem eq_topOrdinal {d : (ordinalsLE n).FullSubcategory × Fin 2} (hd : ¬ lowerPairs n d) :
    d = (topOrdinal n, 0) := by
  obtain ⟨⟨a, ha⟩, e⟩ := d
  have hd' : ¬ augmentedSimplexDegree a.unop < (n + e.val : ℕ) := hd
  have ha' : augmentedSimplexDegree a.unop ≤ n := ha
  obtain rfl : e = 0 := by
    refine Fin.ext ?_
    have := e.isLt
    lia
  obtain ⟨b, rfl⟩ := exists_simplexInclusion_obj_eq (a := a) (by lia)
  obtain ⟨b⟩ := b
  have h₁ : ¬ ((b.len : ℕ) : ℤ) < (n + 0 : ℕ) := hd'
  have h₂ : ((b.len : ℕ) : ℤ) ≤ n := ha'
  obtain rfl : b = ⦋n⦌ := SimplexCategory.ext (by lia)
  rfl

/-- The functor `[m] ↦ ([m], 0)` on the simplices with `m ≤ n`. -/
private abbrev simplexPair (n : ℕ) :
    (simplicesLE n).FullSubcategory ⥤ (ordinalsLE n).FullSubcategory × Fin 2 :=
  ordinalInclusion n ⋙ inclusionAt _ 0

private instance : (simplexPair n).Full := ⟨fun f ↦
  ⟨ObjectProperty.homMk (simplexInclusion.preimage f.1.hom), _root_.Prod.ext
    (ObjectProperty.hom_ext _ (simplexInclusion.map_preimage _)) (Subsingleton.elim _ _)⟩⟩

private instance : (simplexPair n).Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
  (simplexInclusion.map_injective (congrArg (fun z ↦ z.1.hom) h))⟩

/-- Every arrow from a lower pair to `([n], 0)` starts at a pair `([m], 0)` with `0 ≤ m < n`. -/
private theorem exists_simplexPair {y : (ordinalsLE n).FullSubcategory × Fin 2}
    (hy : lowerPairs n y) (f : y ⟶ (simplexPair n).obj ⟨op ⦋n⦌, le_rfl⟩) :
    ∃ z : (simplicesLE n).FullSubcategory, z.obj.unop.len < n ∧ (simplexPair n).obj z = y := by
  obtain ⟨⟨⟨a⟩, ha⟩, e⟩ := y
  obtain rfl : e = 0 := le_antisymm (leOfHom f.2) (Fin.zero_le _)
  cases a with
  | star => exact (f.1.hom.unop : WithInitial.of ⦋n⦌ ⟶ WithInitial.star).elim
  | of a => exact ⟨⟨op a, Int.ofNat_le.1 ha⟩, Int.ofNat_lt.1 hy, rfl⟩

private theorem isLeftKanAt_simplexPair_iff
    {E : smallNerve.{u} ((ordinalsLE n).FullSubcategory × Fin 2) ⟶ C} :
    IsLeftKanAt (simplicesLT n)
      (smallNerveMap (simplexPair n) ≫ E) ⟨op ⦋n⦌, le_rfl⟩ ↔
        IsLeftKanAt (lowerPairs n) E (topOrdinal n, 0) :=
  isLeftKanAt_comp_iff_of_full (fun _ hz ↦ Int.ofNat_lt.2 hz)
    (fun _ hy f ↦ exists_simplexPair hy f) E

/-- An arrow from `[n]` to `[m]` is a surjection followed by an injection. This factorization is
the first one of all factorizations through a surjection. -/
private theorem isLeftKanAt_surjectionTargetLE_iff
    {G : smallNerve.{u} (simplicesLE n).FullSubcategory ⟶ C} :
    IsLeftKanAt (properSurjections n) (smallNerveMap (surjectionTargetLE n) ≫ G)
      (identitySurjection n) ↔
        IsLeftKanAt (simplicesLT n) G
          ⟨op ⦋n⦌, le_rfl⟩ := by
  refine isLeftKanAt_comp_iff (r := surjectionTargetLE n) (e := identitySurjection n)
    (P' := properSurjections n)
    (P := simplicesLT n)
    (fun _ hz ↦ hz) (fun y hy f ↦ ?_) G
  obtain ⟨⟨m⟩, hm⟩ := y
  obtain ⟨g, rfl⟩ : ∃ g : ⦋n⦌ ⟶ m, f = ObjectProperty.homMk g.op := ⟨f.hom.unop, rfl⟩
  obtain ⟨k, π, i, hπ, hi, rfl⟩ : ∃ (k : SimplexCategory) (π : ⦋n⦌ ⟶ k) (i : k ⟶ m),
      Epi π ∧ Mono i ∧ π ≫ i = g :=
    ⟨_, factorThruImage g, image.ι g, inferInstance, inferInstance, image.fac g⟩
  let z : (surjections n).FullSubcategoryᵒᵖ :=
    op ⟨Under.mk π, SimplexCategory.epi_iff_surjective.1 hπ⟩
  refine ⟨z, lt_of_le_of_lt (SimplexCategory.len_le_of_mono i) hy, ObjectProperty.homMk i.op,
    Quiver.Hom.op (ObjectProperty.homMk (Under.homMk π (Category.id_comp _))), rfl,
    fun z' hz' g' k' h ↦ ?_⟩
  obtain ⟨⟨⟨⟨⟨⟩⟩, l, p⟩, hp⟩⟩ := z'
  obtain ⟨j, rfl⟩ : ∃ j : l ⟶ m, g' = ObjectProperty.homMk j.op := ⟨g'.hom.unop, rfl⟩
  have hk : k'.unop.hom.right = p := (Category.id_comp _).symm.trans (Under.w k'.unop.hom)
  have h' : p ≫ j = π ≫ i := by
    rw [← hk]
    exact congrArg (fun q ↦ q.hom.unop) h
  have hp' : Epi p := SimplexCategory.epi_iff_surjective.2 hp
  have := (strongEpi_of_epi p).llp i
  have sq : CommSq π p i j := ⟨h'.symm⟩
  refine ⟨Quiver.Hom.op (ObjectProperty.homMk (Under.homMk sq.lift sq.fac_left)),
    ⟨ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj sq.fac_right), Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-! ### Existence -/

variable {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}

/-- The restriction of `X` to the simplices `[m]` with `m < n` has a left Kan extension to `[n]`. -/
private theorem exists_extension_simplicesLT (hC : IsStable C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) (n : ℕ) :
    ∃ Y : smallNerve.{u} (simplicesLE n).FullSubcategory ⟶ C,
      smallNerveMap (simplicesLT n).ι ≫ Y =
        smallNerveMap ((simplicesLT n).ι ⋙ (simplicesLE n).ι) ≫ X ∧
      IsLeftKanAt (simplicesLT n) Y ⟨op ⦋n⦌, le_rfl⟩ := by
  cases n with
  | zero =>
    obtain ⟨z, hz⟩ := hC.1
    refine ⟨SSet.const z, ?_, isLeftKanAt_of_isZero fun a ↦ by simpa using hz⟩
    ext m x
    exact absurd (ULift.down (x.obj 0)).property (Nat.not_lt_zero _)
  | succ n =>
    obtain ⟨Z, hZ, hZ'⟩ := exists_isSkeletonOf hC.admitsFiniteColimits n X
    refine ⟨smallNerveMap (simplicesLE (n + 1)).ι ≫ Z, ?_, ?_⟩
    · exact congrArg (smallNerveMap ((simplicesLE n).lift
        ((simplicesLT (n + 1)).ι ⋙ (simplicesLE (n + 1)).ι)
          fun a ↦ Nat.le_of_lt_succ a.property) ≫ ·) hZ
    · exact (isLeftKanAt_comp_iff_of_full (r := (simplicesLE (n + 1)).ι)
        (P' := simplicesLT (n + 1)) (P := simplicesLE n) (e := ⟨op ⦋n + 1⦌, le_rfl⟩)
        (fun _ hz ↦ Nat.le_of_lt_succ hz)
        (fun y hy _ ↦ ⟨⟨y, Nat.le_succ_of_le hy⟩, Nat.lt_succ_of_le hy, rfl⟩) Z).2 (hZ' _)

/-- The pairs `([m], e)` with `0 ≤ m < n + e`. -/
private abbrev lowerNonemptyPairs (n : ℕ) :
    ObjectProperty ((simplicesLE n).FullSubcategory × Fin 2) := fun a ↦
  a.1.obj.unop.len < n + a.2.val

private abbrev lowerNonemptyInclusion (n : ℕ) :
    (lowerNonemptyPairs n).FullSubcategory ⥤ (lowerPairs n).FullSubcategory :=
  (lowerPairs n).lift ((lowerNonemptyPairs n).ι ⋙ (ordinalInclusion n).prod (𝟭 _)) fun a ↦
    Int.ofNat_lt.2 a.property

private abbrev lowerNonemptyToStrict (n : ℕ) :
    (lowerNonemptyPairs n).FullSubcategory ⥤ strictNonemptyPairs.FullSubcategory :=
  strictNonemptyPairs.lift ((lowerNonemptyPairs n).ι ⋙ Functor.prod'
    (CategoryTheory.Prod.snd _ _ ⋙ addFunctor n)
    (CategoryTheory.Prod.fst _ _ ⋙ (simplicesLE n).ι)) fun a ↦ a.property

omit [C.Quasicategory] in
/-- The values of `F` at the nonempty ordinals are the values of `X`. -/
private theorem lowerNonempty_eq (hF : IsStrictlyAssociated X F) (n : ℕ) :
    smallNerveMap (lowerNonemptyInclusion n) ≫ smallNerveMap (lowerPairsToStrict n) ≫ F =
      smallNerveMap ((lowerNonemptyPairs n).ι ⋙ CategoryTheory.Prod.fst _ _ ⋙
        (simplicesLE n).ι) ≫ X :=
  congrArg (smallNerveMap (lowerNonemptyToStrict n) ≫ ·) hF.1

private abbrev simplicesLTToLower (n : ℕ) :
    (simplicesLT n).FullSubcategory ⥤ (lowerNonemptyPairs n).FullSubcategory :=
  (lowerNonemptyPairs n).lift ((simplicesLT n).ι ⋙ inclusionAt _ 0) fun a ↦ a.property

private theorem simplexPair_injective : Function.Injective (simplexPair n).obj := fun _ _ h ↦
  ObjectProperty.FullSubcategory.ext (congrArg op (SimplexCategory.ext (Int.ofNat.inj
    (congrArg (fun z : (ordinalsLE n).FullSubcategory × Fin 2 ↦
      augmentedSimplexDegree z.1.obj.unop) h))))

/-- The arrows `F(n, [m]) ⟶ F(n + 1, [m])` have a left Kan extension to all pairs `([m], e)`. -/
private theorem exists_extension_lowerPairs (hC : IsStable C) (hF : IsStrictlyAssociated X F)
    (n : ℕ) : ∃ E : smallNerve.{u} ((ordinalsLE n).FullSubcategory × Fin 2) ⟶ C,
      smallNerveMap (lowerPairs n).ι ≫ E = smallNerveMap (lowerPairsToStrict n) ≫ F ∧
        IsPointwiseLeftKan (smallProperty (lowerPairs n)) E := by
  refine (isFullInclusion_ι.{u} (lowerPairs n)).exists_isPointwiseLeftKan _ fun d hd ↦ ?_
  obtain ⟨d⟩ := d
  obtain rfl := eq_topOrdinal hd
  obtain ⟨Y, hY, hY'⟩ := exists_extension_simplicesLT hC X n
  refine HasColimitAt.of_isColimitDiagram (a := smallFunctor (simplexPair n))
    (c := smallFunctor (simplicesLT n).ι)
    (e := smallFunctor (simplicesLTToLower n ⋙ lowerNonemptyInclusion n))
    (PA := smallProperty fun d ↦ ∃ a, (simplexPair n).obj a = d)
    (isFullInclusion_smallFunctor simplexPair_injective fun d ↦ Iff.rfl)
    (isFullInclusion_ι _) (isFullInclusion_ι _)
    (fun x ↦ Int.ofNat_lt.symm) rfl (x := AsSmall.up.obj ⟨op ⦋n⦌, le_rfl⟩) (fun y hy f ↦ ?_)
    (hY.trans ?_) hY'
  · obtain ⟨z, -, hz⟩ := exists_simplexPair hy (ULift.down f)
    exact ⟨z, hz⟩
  · exact congrArg (smallNerveMap (simplicesLTToLower n) ≫ ·) (lowerNonempty_eq hF n).symm

/-- The functor `e ↦ ([-1], e)`. -/
abbrev emptyPairs (n : ℕ) : Fin 2 ⥤ (lowerPairs n).FullSubcategory :=
  (lowerPairs n).lift (Functor.prod' ((Functor.const _).obj (emptyOrdinal n)) (𝟭 _)) fun e ↦
    (by lia : (-1 : ℤ) < (n + e.val : ℕ))

omit [C.Quasicategory] in
/-- The arrow of the pair `([-1], 0) ⟶ ([-1], 1)` is an arrow of the row of `F`. -/
private theorem emptyEdge_eq {E : smallNerve.{u} ((ordinalsLE n).FullSubcategory × Fin 2) ⟶ C}
    (hE : smallNerveMap (lowerPairs n).ι ≫ E = smallNerveMap (lowerPairsToStrict n) ≫ F) :
    SSet.yonedaEquiv.symm
        (nerve.edgeMk (AsSmall.up.map (cylinderArrow (emptyOrdinal n)))).edge ≫ E =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ≫
        smallNerveMap strictRow ≫ F := by
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  have h₁ := yonedaEquiv_symm_edgeMk_comp_smallNerveMap.{u} (emptyPairs n ⋙ (lowerPairs n).ι) f
  have h₂ := yonedaEquiv_symm_edgeMk_comp_smallNerveMap.{u} (addFunctor n) f
  refine (congrArg (· ≫ E) h₁).symm.trans (Eq.trans ?_ (congrArg (· ≫ _) h₂))
  exact congrArg (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map f)).edge ≫
    smallNerveMap (emptyPairs n) ≫ ·) hE

/-- Let `F` be strictly associated to a simplicial object of a stable quasicategory. Every cofiber
sequence whose top edge is the arrow `F(n, [-1]) ⟶ F(n + 1, [-1])` is the square of a cell at the
empty ordinal. -/
theorem exists_isSkeletalCell (hC : IsStable C) (hF : IsStrictlyAssociated X F) (n : ℕ)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hσ' : ι₀ ≫ σ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ≫
        smallNerveMap strictRow ≫ F) :
    ∃ B, IsSkeletalCell F n σ B := by
  obtain ⟨E, hE, hE'⟩ := exists_extension_lowerPairs hC hF n
  obtain ⟨B, rfl, hB, hB'⟩ := exists_cofiberDiagram hC.1 hC.hasCofiber E (emptyOrdinal n) hσ
    (hσ'.trans (emptyEdge_eq hE).symm)
  exact ⟨B, hE, hE', hB, hB'⟩

namespace IsSkeletalCell

variable {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
  {B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C}

/-- The squares of a cell are cofiber sequences. -/
theorem isCofiberSequence (h : IsSkeletalCell F n σ B) (a : (ordinalsLE n).FullSubcategory) :
    IsCofiberSequence (squareInclusion a ≫ B) := h.2.2.1 a

private theorem lower_eq (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F) :
    smallNerveMap (lowerNonemptyInclusion n ⋙ (lowerPairs n).ι ⋙ topInclusion _) ≫ B =
      smallNerveMap ((lowerNonemptyPairs n).ι ⋙ CategoryTheory.Prod.fst _ _ ⋙
        (simplicesLE n).ι) ≫ X :=
  (congrArg (smallNerveMap (lowerNonemptyInclusion n) ≫ ·) h.1).trans (lowerNonempty_eq hF n)

/-- The first functor of a cell agrees with `X` at the simplices `[m]` with `m < n`. -/
theorem smallNerveMap_source_eq (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F) :
    smallNerveMap ((simplicesLT n).ι ⋙ ordinalInclusion n ⋙ inclusionAt _ (0, 0)) ≫ B =
      smallNerveMap ((simplicesLT n).ι ⋙ (simplicesLE n).ι) ≫ X :=
  congrArg (smallNerveMap (simplicesLTToLower n) ≫ ·) (h.lower_eq hF)

/-- On the simplices `[m]` with `m ≤ n`, the first functor of a cell is a left Kan extension of its
restriction to the simplices with `m < n`. -/
theorem isPointwiseLeftKan_source (h : IsSkeletalCell F n σ B) :
    IsPointwiseLeftKan (smallProperty (simplicesLT n))
      (smallNerveMap (ordinalInclusion n ⋙ inclusionAt _ (0, 0)) ≫ B) := by
  refine isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 fun a ha ↦ ?_
  have ha' : a = ⟨op ⦋n⦌, le_rfl⟩ := ObjectProperty.FullSubcategory.ext
    (congrArg op (SimplexCategory.ext (le_antisymm a.property (not_lt.1 ha))))
  rw [ha']
  exact (isLeftKanAt_simplexPair_iff (E := smallNerveMap (topInclusion _) ≫ B)).2 (h.2.1 _)

/-- The second functor of a cell agrees with `X` at the simplices `[m]` with `m ≤ n`. -/
theorem smallNerveMap_target_eq (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F) :
    smallNerveMap (ordinalInclusion n ⋙ inclusionAt _ (1, 0)) ≫ B =
      smallNerveMap (simplicesLE n).ι ≫ X :=
  congrArg (smallNerveMap ((lowerNonemptyPairs n).lift (inclusionAt _ 1) fun a ↦
    Nat.lt_succ_of_le a.property) ≫ ·) (h.lower_eq hF)

/-- For `0 ≤ m < n` the first arrow of a cell at `[m]` is an isomorphism in the homotopy
category. -/
theorem isIso_smallHom_topArrow (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F)
    (a : (simplicesLE n).FullSubcategory) (ha : simplicesLT n a) :
    IsIso (smallHom B (topArrow ((ordinalInclusion n).obj a))) := by
  let G : Fin 2 ⥤ (lowerNonemptyPairs n).FullSubcategory :=
    (lowerNonemptyPairs n).lift (Functor.prod' ((Functor.const _).obj a) (𝟭 _)) fun e ↦
      Nat.lt_add_right _ ha
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  have hG := congrArg (smallNerveMap G ≫ ·) (h.lower_eq hF)
  refine (isIso_smallHom_smallNerveMap_comp_iff (G ⋙ lowerNonemptyInclusion n ⋙ (lowerPairs n).ι ⋙
    topInclusion _) B f).1 ?_
  have key : IsIso (smallHom (smallNerveMap (G ⋙ (lowerNonemptyPairs n).ι ⋙
      CategoryTheory.Prod.fst _ _ ⋙ (simplicesLE n).ι) ≫ X) f) :=
    (isIso_smallHom_smallNerveMap_comp_iff _ X f).2
      (isIso_smallHom X (𝟙 a.obj))
  exact (congrArg (fun Z ↦ IsIso (smallHom Z f)) hG).mpr key

private theorem ι₀_squareInclusion (a : (ordinalsLE n).FullSubcategory) :
    ι₀ ≫ squareInclusion.{u} a =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (topArrow a))).edge :=
  (congrArg (· ≫ smallNerveMap (topInclusion _)) (lift_const_cylinderIso_hom a)).trans
    (yonedaEquiv_symm_edgeMk_comp_smallNerveMap _ _)

private theorem squareRightEdge_squareInclusion (a : (ordinalsLE n).FullSubcategory) :
    squareRightEdge (squareInclusion.{u} a) =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (rightArrow a))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (congrArg ULift.up (_root_.Prod.ext
    ((Category.id_comp _).trans (Category.id_comp _)).symm
      (_root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

/-- For `0 ≤ m < n` the cofiber in a cell at `[m]` is a zero object. -/
theorem isZero (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F)
    (a : (simplicesLE n).FullSubcategory) (ha : simplicesLT n a) :
    IsZero C (B.app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj ((ordinalInclusion n).obj a, (1, 1))))) := by
  have hB := h.isCofiberSequence ((ordinalInclusion n).obj a)
  have h₀ : IsEquivalenceEdge (ι₀ ≫ squareInclusion ((ordinalInclusion n).obj a) ≫ B) := by
    rw [← Category.assoc, ι₀_squareInclusion]
    exact (represents_symm_mk₁_comp B _).isEquivalenceEdge_iff.2 (h.isIso_smallHom_topArrow hF a ha)
  obtain ⟨f, hf⟩ := exists_represents
    (ι₁ ≫ squareInclusion ((ordinalInclusion n).obj a) ≫ B) rfl rfl
  have : IsIso f :=
    hf.isEquivalenceEdge_iff.1 ((isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ h₀).1 hB.2)
  exact isZero_of_nonempty_iso hB.1 ⟨@asIso _ _ _ _ f this⟩

/-- The first arrow of a cell at the empty ordinal is the arrow `F(n, [-1]) ⟶ F(n + 1, [-1])`. -/
theorem represents_topArrow_emptyOrdinal (h : IsSkeletalCell F n σ B) :
    Represents (SSet.yonedaEquiv.symm
        (nerve.edgeMk (AsSmall.up.map (topArrow (emptyOrdinal n)))).edge ≫ B)
      (smallHom (smallNerveMap strictRow ≫ F) (homOfLE n.le_succ)) := by
  have h' := (congrArg (· ≫ B) (yonedaEquiv_symm_edgeMk_comp_smallNerveMap.{u} (topInclusion _)
    (cylinderArrow (emptyOrdinal n)))).symm.trans
      (emptyEdge_eq (E := smallNerveMap (topInclusion _) ≫ B) h.1)
  exact h'.symm ▸ represents_symm_mk₁_comp (smallNerveMap strictRow ≫ F) _

private theorem isPointwiseLeftKan_surjections (h : IsSkeletalCell F n σ B) :
    IsPointwiseLeftKan (smallProperty (properSurjections n)) (smallNerveMap
      (surjectionTargetLE n ⋙ ordinalInclusion n ⋙ inclusionAt _ (0, 0)) ≫ B) := by
  refine isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 fun a ha ↦ ?_
  have ha' : a = identitySurjection n := by
    obtain ⟨⟨⟨⟨⟨⟩⟩, l, p⟩, hp⟩⟩ := a
    have hp' : Epi p := SimplexCategory.epi_iff_surjective.2 hp
    obtain rfl : l = ⦋n⦌ :=
      SimplexCategory.ext (le_antisymm (SimplexCategory.len_le_of_epi p) (not_lt.1 ha))
    obtain rfl := SimplexCategory.eq_id_of_epi p
    rfl
  rw [ha']
  exact (isLeftKanAt_surjectionTargetLE_iff
    (G := smallNerveMap (ordinalInclusion n ⋙ inclusionAt _ (0, 0)) ≫ B)).2
      (h.isPointwiseLeftKan_source _)

private abbrev properToSimplicesLT (n : ℕ) :
    (properSurjections n).FullSubcategory ⥤ (simplicesLT n).FullSubcategory :=
  (simplicesLT n).lift ((properSurjections n).ι ⋙ surjectionTargetLE n) fun a ↦ a.property

private abbrev cylinderToLower (n : ℕ) :
    (simplicesLT n).FullSubcategory × Fin 2 ⥤ (lowerNonemptyPairs n).FullSubcategory :=
  (lowerNonemptyPairs n).lift ((simplicesLT n).ι.prod (𝟭 _)) fun a ↦
    Nat.lt_add_right _ a.1.property

/-- The first arrow of a cell at `[n]` is the map from the `n`-th latching object of `X` to
`X_n`. -/
theorem exists_isLatchingObject (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F) :
    ∃ b : mk (B.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (0, 0))))) ⟶
        mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌)))),
      Represents (SSet.yonedaEquiv.symm
        (nerve.edgeMk (AsSmall.up.map (topArrow (topOrdinal n)))).edge ≫ B) b ∧
      IsLatchingObject X n (smallNerveMap
        (surjectionTargetLE n ⋙ ordinalInclusion n ⋙ inclusionAt _ (0, 0)) ≫ B) b := by
  have hr := represents_symm_mk₁_comp B (AsSmall.up.map (topArrow (topOrdinal n)))
  obtain ⟨b, hb⟩ := exists_represents _ hr.app_zero (hr.app_one.trans
    (congrArg (fun Z ↦ Z.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj
      (⟨op ⦋n⦌, le_rfl⟩ : (simplicesLE n).FullSubcategory)))) (h.smallNerveMap_target_eq hF)))
  let β : smallNerve.{u} (surjections n).FullSubcategoryᵒᵖ ⊗ Δ[1] ⟶ C :=
    smallNerveMap (surjectionTargetLE n ⋙ ordinalInclusion n) ▷ Δ[1] ≫ (cylinderIso _).hom ≫
      smallNerveMap (topInclusion _) ≫ B
  refine ⟨b, hb, h.isPointwiseLeftKan_surjections, simplicialHomotopyOfCylinder β rfl
    (congrArg (smallNerveMap (surjectionTargetLE n) ≫ ·) (h.smallNerveMap_target_eq hF)),
    ?_, ?_⟩
  · have h₁ := congrArg (fun Z ↦ smallNerveMap (properToSimplicesLT n) ▷ Δ[1] ≫
      (cylinderIso _).hom ≫ smallNerveMap (cylinderToLower n) ≫ Z) (h.lower_eq hF)
    have h₂ := congrArg (fun Z ↦ fst _ (Δ[1] : SSet.{u}) ≫
      smallNerveMap (properToSimplicesLT n) ≫ Z) (h.smallNerveMap_source_eq hF)
    exact h₁.trans h₂.symm
  · have h₁ : lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj (identitySurjection n)))) (𝟙 _) ≫
        β = SSet.yonedaEquiv.symm
          (nerve.edgeMk (AsSmall.up.map (topArrow (topOrdinal n)))).edge ≫ B :=
      (congrArg (· ≫ smallNerveMap (topInclusion _) ≫ B)
        (lift_const_cylinderIso_hom (topOrdinal n))).trans
          (congrArg (· ≫ B) (yonedaEquiv_symm_edgeMk_comp_smallNerveMap (topInclusion _) _))
    exact h₁.symm ▸ hb

/-- Let the simplicial object that `X` gives in the homotopy category have a splitting. Then the map
from `X_n` to the cofiber in a cell at `[n]` is an epimorphism, and the cofiber is isomorphic to the
`n`-th summand, by exactly one isomorphism which is compatible with the maps from `X_n`. -/
theorem existsUnique_iso [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory]
    (hC : IsStable C) (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F)
    (s : SimplicialObject.Splitting (homotopySimplicialObject X)) :
    ∃ q : mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌)))) ⟶
        mk (B.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1))))),
      Represents (SSet.yonedaEquiv.symm
        (nerve.edgeMk (AsSmall.up.map (rightArrow (topOrdinal n)))).edge ≫ B) q ∧
      Epi q ∧ ∃! c : _ ≅ s.N n,
        q ≫ c.hom = s.πSummand (SimplicialObject.Splitting.IndexSet.id _) := by
  obtain ⟨b, hb, hb'⟩ := h.exists_isLatchingObject hF
  have hr := represents_symm_mk₁_comp B (AsSmall.up.map (rightArrow (topOrdinal n)))
  obtain ⟨q, hq⟩ := exists_represents _ (hr.app_zero.trans
    (congrArg (fun Z ↦ Z.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj
      (⟨op ⦋n⦌, le_rfl⟩ : (simplicesLE n).FullSubcategory)))) (h.smallNerveMap_target_eq hF)))
    hr.app_one
  suffices h' : RepresentsCofiberSequence (squareInclusion (topOrdinal n) ≫ B) b q by
    obtain ⟨⟨w, ⟨hw⟩⟩, h''⟩ := hb'.existsUnique_iso hC s h'
    exact ⟨q, hq, Cofork.IsColimit.epi hw, h''⟩
  refine ⟨h.isCofiberSequence _, ?_, ?_⟩
  · exact (congrArg (fun z ↦ Represents (z ≫ B) b) (ι₀_squareInclusion _)).mpr hb
  · exact (congrArg (fun z ↦ Represents (z ≫ B) q) (squareRightEdge_squareInclusion _)).mpr hq

end IsSkeletalCell

end HigherAlgebra.FilteredObjects
