module

public import HigherAlgebra.FilteredObjects.Skeleta
public import HigherAlgebra.Stable.HeartFunctors
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Stable.CofiberOfTruncatedColimits
import HigherAlgebra.Stable.ConnectiveKanExtensions

/-!
# The layers of a skeletal filtration

Let `G` be a skeletal filtration in a stable quasicategory. So `G(n, [-1])` is the colimit of the
`n`-skeleton `G(n, -)` of a simplicial object. We compute the cofiber of the map
`G(n, [-1]) ⟶ G(n + 1, [-1])`: it is the `(n + 1)`-fold suspension of the cofiber of
`G(n, [n + 1]) ⟶ G(n + 1, [n + 1])` (`nonempty_iso_skeletonLayer`). Indeed, both skeleta are left
Kan extensions from the ordinals `[m]` with `0 ≤ m ≤ n + 1`, so the two colimits are colimits of
truncated simplicial objects, and the map between these is an isomorphism in degrees `≤ n`.

Suppose that `C` has a t-structure and that the simplicial object has connective terms. Then all
values of `G` are connective, and the cofiber of `G(n, [-1]) ⟶ G(n + 1, [-1])` is in degrees
`≥ n + 1` (`shift_skeletonLayer`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Stable
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherToposTheory.PointwiseKanExtension
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- The arrow `(n, a) ⟶ (n + 1, a)`. -/
abbrev succPair (n : ℕ) (a : AugmentedSimplexCategoryᵒᵖ) :
    ((n, a) : AugmentedPairs) ⟶ (n + 1, a) := (homOfLE n.le_succ, 𝟙 a)

/-- The map from the row `n` to the row `n + 1` as a map from the product with the interval. -/
private def rowCylinder (n : ℕ) :
    smallNerve.{u} AugmentedSimplexCategoryᵒᵖ ⊗ (Δ[1] : SSet.{u}) ⟶ smallNerve AugmentedPairs where
  app _ := ↾fun x ↦ show ComposableArrows (AsSmall.{u} AugmentedPairs) _ from
    { obj i := AsSmall.up.obj (n + (stdSimplex.asOrderHom x.2 i : ℕ), ULift.down (x.1.obj i))
      map f := AsSmall.up.map (homOfLE (Nat.add_le_add_left
        ((stdSimplex.asOrderHom x.2).monotone (leOfHom f)) n), ULift.down (x.1.map f))
      map_id _ := ULift.ext (Prod.ext (Subsingleton.elim _ _)
        (congrArg ULift.down (x.1.map_id _)))
      map_comp _ _ := ULift.ext (Prod.ext (Subsingleton.elim _ _)
        (congrArg ULift.down (x.1.map_comp _ _))) }
  naturality _ _ _ := rfl

private theorem ι₀_rowCylinder (n : ℕ) :
    SSet.ι₀ ≫ rowCylinder.{u} n = smallNerveMap (pairsRow n) := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (ULift.ext (Prod.ext (Subsingleton.elim _ _) rfl))

private theorem ι₁_rowCylinder (n : ℕ) :
    SSet.ι₁ ≫ rowCylinder.{u} n = smallNerveMap (pairsRow (n + 1)) := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (ULift.ext (Prod.ext (Subsingleton.elim _ _) rfl))

private theorem sliceRight_rowCylinder (n : ℕ) (a : AugmentedSimplexCategoryᵒᵖ) :
    sliceRight (rowCylinder.{u} n) (nerveVertex (AsSmall.up.obj a)) =
      nerveEdge (AsSmall.up.map (succPair n a)) := by
  rw [← SSet.yonedaEquiv.apply_eq_iff_eq]
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
  refine ComposableArrows.ext₁ rfl rfl (ULift.ext (Prod.ext (Subsingleton.elim _ _) ?_))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The inclusion of the ordinals `[k]` with `0 ≤ k ≤ n`. -/
private def truncatedInclusion (n : ℕ) :
    (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⥤ AsSmall.{u} AugmentedSimplexCategoryᵒᵖ where
  obj a := AsSmall.up.obj (op (WithInitial.of (ULift.down a.unop).obj))
  map f := AsSmall.up.map (WithInitial.incl.map (ULift.down f.unop).hom).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The arrows from the ordinals `[k]` with `0 ≤ k ≤ n` to the empty ordinal. -/
private def truncatedArrows (n : ℕ) : (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⥤
    CostructuredArrow (truncatedInclusion n) (AsSmall.up.obj (op WithInitial.star)) where
  obj a := .mk (Y := a) (AsSmall.up.map (WithInitial.starInitial.to _).op)
  map f := CostructuredArrow.homMk f
    (ULift.ext (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)))

private theorem hasInitialFactorizations_truncatedArrows (n : ℕ) : HasInitialFactorizations
    (smallProperty fun a ↦ 0 ≤ augmentedSimplexDegree a.unop ∧ augmentedSimplexDegree a.unop ≤ n)
    (truncatedArrows.{u} n) := by
  rintro ⟨⟨a⟩⟩ ⟨h₀, h⟩ f
  cases a with
  | star => exact absurd (show (0 : ℤ) ≤ -1 from h₀) (by lia)
  | of a =>
    refine ⟨op (AsSmall.up.obj ⟨a, Int.ofNat_le.1 h⟩), 𝟙 _,
      ULift.ext (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)), fun t g _ ↦ ?_⟩
    refine ⟨Quiver.Hom.op (AsSmall.up.map
      (ObjectProperty.homMk (WithInitial.down (ULift.down g).unop))), Category.id_comp _,
      fun k hk ↦ ?_⟩
    refine Quiver.Hom.unop_inj (ULift.ext (ObjectProperty.hom_ext _ ?_))
    exact congrArg (fun z : AsSmall.up.obj (op (WithInitial.of a)) ⟶
      AsSmall.up.obj (op (WithInitial.of (ULift.down t.unop).obj)) ↦
        WithInitial.down (ULift.down z).unop) ((Category.id_comp _).symm.trans hk)

private theorem costructuredCone_inl (n : ℕ) (a : SimplexCategory.Truncated n) :
    (costructuredCone (truncatedArrows.{u} n)).app _ ((simplicialJoinInl _ _).app _
      (nerveVertex (op ⟨a⟩))) = nerveVertex (AsSmall.up.obj (op (WithInitial.of a.obj))) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (inl_costructuredCone (truncatedArrows.{u} n)) (op ⦋0⦌)) _

private theorem costructuredCone_inr (n : ℕ) :
    (costructuredCone (truncatedArrows.{u} n)).app _ (yonedaEquiv (simplicialJoinInr
      (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0])) =
      nerveVertex (AsSmall.up.obj (op WithInitial.star)) := by
  rw [← yonedaEquiv_comp, inr_costructuredCone, yonedaEquiv_const]

variable {C : SSet.{u}} [C.Quasicategory] {G : smallNerve.{u} AugmentedPairs ⟶ C}

omit [C.Quasicategory] in
private theorem sliceRight_whiskerRight_comp {A B D : SSet.{u}} (c : A ⟶ B) (R : B ⊗ Δ[1] ⟶ D)
    (F : D ⟶ C) (v : A _⦋0⦌) :
    sliceRight (c ▷ Δ[1] ≫ R ≫ F) v = sliceRight R (c.app _ v) ≫ F := by
  rw [← tensorHom_id, sliceRight_tensorHom_comp, Category.id_comp]
  rfl

omit [C.Quasicategory] in
private theorem ι₀_whiskerRight_comp {A B D : SSet.{u}} (c : A ⟶ B) (R : B ⊗ Δ[1] ⟶ D)
    (F : D ⟶ C) : SSet.ι₀ ≫ c ▷ Δ[1] ≫ R ≫ F = c ≫ (SSet.ι₀ ≫ R) ≫ F := rfl

omit [C.Quasicategory] in
private theorem ι₁_whiskerRight_comp {A B D : SSet.{u}} (c : A ⟶ B) (R : B ⊗ Δ[1] ⟶ D)
    (F : D ⟶ C) : SSet.ι₁ ≫ c ▷ Δ[1] ≫ R ≫ F = c ≫ (SSet.ι₁ ≫ R) ≫ F := rfl

/-- The image of an arrow is an equivalence if and only if it goes to an isomorphism in the homotopy
category. -/
private theorem isEquivalenceEdge_nerveEdge_comp_iff {D : Type u} [SmallCategory D] {a b : D}
    (f : a ⟶ b) (F : nerve D ⟶ C) :
    IsEquivalenceEdge (nerveEdge f ≫ F) ↔ IsIso ((homotopyCategoryFunctor F).map f) := by
  refine Iff.trans (iff_of_eq (congrArg (fun e ↦ IsIso (homMk (Edge.mk' e))) ?_))
    (isIso_homMk_app_iff F (ComposableArrows.mk₁ f))
  rw [yonedaEquiv_comp]
  exact congrArg _ (Equiv.apply_symm_apply _ _)

private theorem isColimitDiagram_row (hG : IsSkeletalFiltration G) {m n : ℕ} (h : m ≤ n) :
    IsColimitDiagram
      (costructuredCone (truncatedArrows.{u} n) ≫ smallNerveMap (pairsRow m) ≫ G) :=
  (isColimitDiagram_inducedCommaCone_iff
    (fun a ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (ULift.down a.unop).property⟩)
    (hasInitialFactorizations_truncatedArrows n) _).1
      (hG.isPointwiseLeftKan_row m (fun _ h₀ h' ↦ ⟨h₀, h'.trans (Int.ofNat_le.2 h)⟩) _)

omit [C.Quasicategory] in
private theorem sliceRight_cylinder (n : ℕ) {A : SSet.{u}} (c : A ⟶ smallNerve _) (v : A _⦋0⦌)
    {a : AugmentedSimplexCategoryᵒᵖ} (e : c.app _ v = nerveVertex (AsSmall.up.obj a)) :
    sliceRight (c ▷ (Δ[1] : SSet.{u}) ≫ rowCylinder n ≫ G) v =
      nerveEdge (AsSmall.up.map (succPair n a)) ≫ G := by
  rw [← sliceRight_rowCylinder, ← e]
  exact sliceRight_whiskerRight_comp c (rowCylinder n) G v

/-- Let `G` be a skeletal filtration in a stable quasicategory. The cofiber of the map
`G(n, [-1]) ⟶ G(n + 1, [-1])` is the `(n + 1)`-fold suspension of the cofiber of the map
`G(n, [n + 1]) ⟶ G(n + 1, [n + 1])`. -/
theorem nonempty_iso_skeletonLayer (hC : IsStable C) (hG : IsSkeletalFiltration G)
    (n : ℕ) {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hτ : IsCofiberSequence τ)
    (hσ' : squareTopEdge σ =
      nerveEdge (AsSmall.up.map (succPair n (op (WithInitial.of ⦋n + 1⦌)))) ≫ G)
    (hτ' : squareTopEdge τ = nerveEdge (AsSmall.up.map (succPair n (op WithInitial.star))) ≫ G)
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s)
    (hs₀ : Nonempty (mk (σ.app _ (squareShapeVertex 1 1)) ≅ mk (s 0))) :
    Nonempty (mk (τ.app _ (squareShapeVertex 1 1)) ≅ mk (s (n + 1 : ℕ))) := by
  have h₁ := sliceRight_cylinder (G := G) n _ _ (costructuredCone_inl (n + 1) ⟨⦋n + 1⦌, le_rfl⟩)
  have h₂ := sliceRight_cylinder (G := G) n _ _ (costructuredCone_inr (n + 1))
  refine nonempty_iso_cofiber_truncatedColimit hC
    (h := costructuredCone (truncatedArrows.{u} (n + 1)) ▷ (Δ[1] : SSet.{u}) ≫ rowCylinder n ≫ G)
    ?_ ?_ (fun a ha ↦ ?_) hσ hτ
    (hσ'.trans h₁.symm) (hτ'.trans h₂.symm) hs hs₀
  · rw [ι₀_whiskerRight_comp, ι₀_rowCylinder]
    exact isColimitDiagram_row hG n.le_succ
  · rw [ι₁_whiskerRight_comp, ι₁_rowCylinder]
    exact isColimitDiagram_row hG le_rfl
  · rw [sliceRight_cylinder n _ _ (costructuredCone_inl _ _)]
    refine (isEquivalenceEdge_nerveEdge_comp_iff _ G).2 ?_
    have := hG.isConstant _ n (n + 1) (Nat.lt_succ_iff.1 ha) n.le_succ
    exact (isIso_smallHom_smallNerveMap_comp_iff _ _ _).1
      ((isIso_smallHom_smallNerveMap_comp_iff _ _ _).1 this)

/-! ### Connectivity -/

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- If the values of a skeletal filtration at the pairs `(n, [m])` with `0 ≤ m ≤ n` are connective,
then all values are. -/
theorem connective_of_isSkeletalFiltration (hC : IsStable C) (h : IsTStructure P Q)
    (hG : IsSkeletalFiltration G)
    (hP : ∀ a, simplicialPairs a → P (mk (G.app _ (nerveVertex (AsSmall.up.obj a)))))
    (a : AugmentedPairs) : P (mk (G.app _ (nerveVertex (AsSmall.up.obj a)))) :=
  (h.isTruncationPair_left hC).left_of_isPointwiseLeftKan hC hG.isPointwiseLeftKan
    (fun d hd ↦ hP (ULift.down d) hd) _

/-- If the values of a skeletal filtration `G` at the pairs `(n, [m])` with `0 ≤ m ≤ n` are
connective, then the cofiber of the map `G(n, [-1]) ⟶ G(n + 1, [-1])` is an object in degrees
`≥ n + 1`. -/
theorem shift_skeletonLayer (hC : IsStable C) (h : IsTStructure P Q) (hG : IsSkeletalFiltration G)
    (hP : ∀ a, simplicialPairs a → P (mk (G.app _ (nerveVertex (AsSmall.up.obj a)))))
    (n : ℕ) {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hτ : IsCofiberSequence τ)
    (hτ' : squareTopEdge τ = nerveEdge (AsSmall.up.map (succPair n (op WithInitial.star))) ≫ G) :
    shift P (n + 1 : ℕ) (mk (τ.app _ (squareShapeVertex 1 1))) := by
  have hP' := connective_of_isSkeletalFiltration hC h hG hP
  have hP₀ : P.IsClosedUnderIsomorphisms :=
    (h.isTruncationPair_left hC).isClosedUnderIsomorphisms_left
  obtain ⟨σ, hσ, hσ'⟩ := hC.hasCofiber
    (nerveEdge (AsSmall.up.map (succPair n (op (WithInitial.of ⦋n + 1⦌)))) ≫ G)
  have h₁ : P (mk (σ.app _ (squareShapeVertex 1 1))) := by
    refine (h.isTruncationPair_left hC).isClosedUnderCofibers_left hC _ hσ ?_ ?_
    · have e : σ.app _ (squareShapeVertex 0 0) = _ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hσ' (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
      rw [e]
      exact (congrArg (fun x ↦ P (mk (G.app _ x))) (ComposableArrows.ext₀ rfl)).mpr (hP' (n, _))
    · have e : σ.app _ (squareShapeVertex 1 0) = _ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hσ' (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
      rw [e]
      exact (congrArg (fun x ↦ P (mk (G.app _ x))) (ComposableArrows.ext₀ rfl)).mpr
        (hP' (n + 1, _))
  obtain ⟨s, hs, hs₀⟩ := hC.exists_isSuspensionFamily (σ.app _ (squareShapeVertex 1 1)) 0
  obtain ⟨i⟩ := nonempty_iso_skeletonLayer hC hG n hσ hτ hσ' hτ' hs
    ⟨eqToIso (congrArg mk hs₀.symm)⟩
  have := isClosedUnderIsomorphisms_shift hC hP₀ (n + 1 : ℕ)
  refine (ObjectProperty.prop_iff_of_iso _ i).2 ?_
  have key := (hs.shift_iff hC hP₀ 0 (n + 1 : ℕ)).2 (by rwa [hs₀])
  rwa [zero_add] at key

end HigherAlgebra.FilteredObjects
