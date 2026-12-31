module

public import HigherAlgebra.FilteredObjects.SkeletalCells
public import HigherAlgebra.Pointed.SuspensionCubes
import HigherAlgebra.FilteredObjects.SkeletalCellColimits

/-!
# The layers of the skeletal filtration

Let `X` be a simplicial object of a stable quasicategory `C`, and let `D(n) = F(n, [-1])` be the
filtered object of its skeleta. The layer `D(n + 1) / D(n)` is the value of a skeletal cell `B` at
the empty ordinal and the corner `(1, 1)`. The values of `B` at `(1, 1)` and the faces of the
`n`-simplex form a suspension cube, and its value at the whole simplex is the summand of `X_n` that
does not come from degeneracies. So the layer is the `n`-fold suspension of this summand.

* `IsLayerComparison` : the relation that describes this isomorphism.
* `existsUnique_isLayerComparison` and `isIso_of_isLayerComparison` : there is exactly one such
  morphism, and it is an isomorphism.
* `comp_eq_comp_of_isLayerComparison` : it is natural in `X`, `F` and the layer.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.DoldKan HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.SimplexCategory HigherAlgebra.Stable
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {n : ℕ}

/-- The cube of a cell: the values at the corner `(1, 1)` and the faces of the `n`-simplex. -/
noncomputable abbrev layerCube
    (B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C) :
    smallNerve.{u} (Faces n) ⟶ C :=
  smallNerveMap (Faces.source n ⋙ inclusionAt _ (1, 1)) ≫ B

/-- Let `σ` be a cofiber sequence that starts with `D(n) ⟶ D(n + 1)`, and let `p : X_n ⟶ A` be a
morphism of the homotopy category. The morphism `κ` from the layer to the `n`-fold suspension of `A`
is a layer comparison if it is the comparison for the cube of a cell, where the cofiber of the
latching object at `[n]` is compared with `A` by `p`. -/
@[expose] def IsLayerComparison (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C) (n : ℕ)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) {x y : C _⦋0⦌} {A : C.HomotopyCategory} (p : mk x ⟶ A)
    (κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A) : Prop :=
  ∃ (B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C)
    (q : mk x ⟶ mk (B.app _ (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1))))))
    (c : mk (B.app _ (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1))))) ⟶ A),
    IsSkeletalCell F n σ B ∧ Represents (SSet.yonedaEquiv.symm
      (nerve.edgeMk (AsSmall.up.map (rightArrow (topOrdinal n)))).edge ≫ B) q ∧ q ≫ c = p ∧
      IsCubeComparison s (layerCube B) c κ

variable {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
  {B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C}

/-- The cube of a cell is a suspension cube. -/
theorem IsSkeletalCell.isSuspensionCube (hC : IsStable C) (h : IsSkeletalCell F n σ B)
    (hF : IsStrictlyAssociated X F) : IsSuspensionCube (layerCube B) where
  isPointwiseLeftKan := Faces.isPointwiseLeftKan_source
    (F := smallNerveMap (inclusionAt _ (1, 1)) ≫ B) (h.isPointwiseLeftKan_inclusionAt hC hF (1, 1))
  isZero f h₀ h₁ := by
    have h₂ : augmentedSimplexDegree f.unop.obj.left < n := by
      have := Finset.card_lt_univ_of_notMem (s := Faces.vertices f) (x := _) (Classical.choose_spec
        (not_forall.1 fun h ↦ h₁ (Faces.vertices_injective
          ((Finset.eq_univ_of_forall h).trans Faces.vertices_whole.symm))))
      have h₃ := Faces.card_vertices f
      rw [Fintype.card_fin] at this
      lia
    obtain ⟨a, ha, e⟩ : ∃ a, simplicesLT n a ∧
        (ordinalInclusion n).obj a = (Faces.source n).obj f := by
      obtain ⟨a, ha⟩ := exists_simplexInclusion_obj_eq (a := op f.unop.obj.left) h₀
      have ha' : a.unop.len < n := by
        rw [← Int.ofNat_lt]
        exact (congrArg (fun z ↦ augmentedSimplexDegree z.unop) ha).trans_lt h₂
      exact ⟨⟨a, ha'.le⟩, ha', ObjectProperty.FullSubcategory.ext ha⟩
    have h₄ := h.isZero hF a ha
    rw [e] at h₄
    exact (congrArg (IsZero C) (congrArg (B.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))).mpr h₄

/-- The value of the cube of a cell at the empty face is the vertex `(1, 1)` of `σ`. -/
theorem IsSkeletalCell.layerCube_empty (h : IsSkeletalCell F n σ B) :
    (layerCube B).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (Faces.empty n))) =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
  h.2.2.2 ▸ congrArg (B.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The object `x` in a layer comparison is `F(n + 1, [n])`, and `y` is the vertex `(1, 1)` of
`σ`. -/
theorem IsLayerComparison.ends_eq {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} {x y : C _⦋0⦌}
    {A : C.HomotopyCategory} {p : mk x ⟶ A}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    (h : IsLayerComparison s F n σ p κ) :
    F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ((lowerPairsToStrict n).obj
      ⟨(topOrdinal n, 1), Int.ofNat_lt.2 n.lt_succ_self⟩))) = x ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y := by
  obtain ⟨B, q, c, hB, hq, -, H, α, -, -, f, -, -, -, -, hf, -⟩ := h
  refine ⟨?_, hB.layerCube_empty.symm.trans hf.ends_eq.1⟩
  have h₀ := (represents_symm_mk₁_comp B
    (AsSmall.up.map (rightArrow (topOrdinal n)))).app_zero.symm.trans hq.app_zero
  refine Eq.trans ?_ h₀
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hB.1 (op ⦋0⦌))
    (nerveEquiv.symm (AsSmall.up.obj ⟨(topOrdinal n, 1), Int.ofNat_lt.2 n.lt_succ_self⟩))
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · exact congrArg (B.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory]

private theorem IsSkeletalCell.epi_of_represents (hC : IsStable C) (h : IsSkeletalCell F n σ B)
    (hF : IsStrictlyAssociated X F) (S : SimplicialObject.Splitting (homotopySimplicialObject X))
    {x : C _⦋0⦌} {q : mk x ⟶ mk (B.app _ (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1)))))}
    (hq : Represents (SSet.yonedaEquiv.symm
      (nerve.edgeMk (AsSmall.up.map (rightArrow (topOrdinal n)))).edge ≫ B) q) : Epi q := by
  obtain ⟨q', hq', hq'', -⟩ := h.existsUnique_iso hC hF S
  obtain rfl := hq.app_zero.symm.trans hq'.app_zero
  exact hq.unique hq' ▸ hq''

/-- The layer comparison is natural. Let `β` be a transformation from `F` to `F'`, and let `γ` be a
transformation from `σ` to `σ'` with the same component on the edge `D(n) ⟶ D(n + 1)`. Let `f` be
the component of `β` at `X_n = F(n + 1, [n])`, and let `l` be the component of `γ` at the layer. -/
theorem comp_eq_comp_of_isLayerComparison (hC : IsStable C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {F' : smallNerve.{u} strictPairs.FullSubcategory ⟶ C} {σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hF : IsStrictlyAssociated X F)
    (S : SimplicialObject.Splitting (homotopySimplicialObject X))
    (β : SSet.Homotopy F F') (γ : SSet.Homotopy σ σ')
    (hγ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ γ.h =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ▷ Δ[1] ≫
        smallNerveMap strictRow ▷ Δ[1] ≫ β.h)
    {x x' y y' : C _⦋0⦌} {A A' : C.HomotopyCategory} {p : mk x ⟶ A} {p' : mk x' ⟶ A'}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A'}
    (hκ : IsLayerComparison s F n σ p κ) (hκ' : IsLayerComparison s F' n σ' p' κ')
    {f : mk x ⟶ mk x'} {l : mk y ⟶ mk y'}
    (hf : IsComponent β (AsSmall.up.obj ((lowerPairsToStrict n).obj
      ⟨(topOrdinal n, 1), Int.ofNat_lt.2 n.lt_succ_self⟩)) f)
    (hl : Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ γ.h) l) {a : A ⟶ A'}
    (h : f ≫ p' = p ≫ a) :
    l ≫ κ' = κ ≫ (functorPower (mapHomotopyCategory (suspension s)) n).map a := by
  obtain ⟨B, q, c, hB, hq, rfl, hκ⟩ := hκ
  obtain ⟨B', q', c', hB', hq', rfl, hκ'⟩ := hκ'
  obtain ⟨H, h₁, h₂⟩ := hB.exists_homotopy hC hB' β γ hγ
  have hf' := (isComponent_iff_of_whiskerRight_eq h₁
    (AsSmall.up.obj ⟨(topOrdinal n, 1), Int.ofNat_lt.2 n.lt_succ_self⟩) f).2 hf
  have hl' : IsComponent H (AsSmall.up.obj (emptyOrdinal n, (1, 1))) l := by
    have h₃ := h₂ 1 1
    obtain rfl := hl.app_zero.symm.trans h₃.app_zero
    obtain rfl := hl.app_one.symm.trans h₃.app_one
    exact hl.unique h₃ ▸ isComponent_app H _
  have hu := isComponent_app H (AsSmall.up.obj (topOrdinal n, (1, 1)))
  have h₄ := hf'.comp_eq_comp (AsSmall.up.map (rightArrow (topOrdinal n))) hu hq hq'
  have hepi := hB.epi_of_represents hC hF S hq
  refine (hB.isSuspensionCube hC hF).comp_eq_comp hs hκ hκ' (homotopyPrecomp _ H)
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (Faces.whole n)) _).2 hu)
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (Faces.empty n)) _).2 hl') ?_
  rw [← cancel_epi q]
  refine (Category.assoc q _ _).symm.trans ((congrArg (· ≫ c') h₄).trans ?_)
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _))

section

variable {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hC : IsStable C)
  (hs : IsSuspensionSection s) (hF : IsStrictlyAssociated X F)
  (S : SimplicialObject.Splitting (homotopySimplicialObject X))
  (hσ : ι₀ ≫ σ = SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ≫
    smallNerveMap strictRow ≫ F) {y : C _⦋0⦌}

include hC hs hF S hσ

/-- There is at most one layer comparison. -/
theorem eq_of_isLayerComparison {x : C _⦋0⦌} {A : C.HomotopyCategory} {p : mk x ⟶ A}
    {κ κ' : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    (hκ : IsLayerComparison s F n σ p κ) (hκ' : IsLayerComparison s F n σ p κ') : κ = κ' := by
  have hγ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ CartesianMonoidalCategory.fst _ _ ≫ σ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ▷ Δ[1] ≫
        smallNerveMap strictRow ▷ Δ[1] ≫ CartesianMonoidalCategory.fst _ _ ≫ F := by
    simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, hσ]
  have h := comp_eq_comp_of_isLayerComparison hC hs hF S (.refl _) (.refl _) hγ
    hκ hκ' (f := 𝟙 _) (l := 𝟙 _) (a := 𝟙 A) ?_ ?_ (by simp)
  · simpa using h.symm
  · obtain ⟨hx, -⟩ := hκ.ends_eq
    exact hx ▸ isComponent_refl F _
  · obtain ⟨-, hy⟩ := hκ.ends_eq
    subst hy
    refine (congrArg (Represents · (𝟙 _)) ?_).mpr (represents_const _)
    exact (CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans (SSet.const_comp _ _)

/-- The layer comparison can be computed with every cell. -/
theorem IsLayerComparison.exists_isCubeComparison (hB : IsSkeletalCell F n σ B)
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj (S.N n)}
    (hκ : IsLayerComparison s F n σ
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) κ) :
    ∃ (q : mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌)))) ⟶
        mk (B.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1))))))
      (c : mk (B.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (topOrdinal n, (1, 1))))) ⟶ S.N n),
      Represents (SSet.yonedaEquiv.symm
        (nerve.edgeMk (AsSmall.up.map (rightArrow (topOrdinal n)))).edge ≫ B) q ∧
      q ≫ c = S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ∧
        IsCubeComparison s (layerCube B) c κ := by
  obtain ⟨q, hq, -, c, hc, -⟩ := hB.existsUnique_iso hC hF S
  obtain rfl := hB.layerCube_empty.trans hκ.ends_eq.2
  obtain ⟨κ', hκ'⟩ := (hB.isSuspensionCube hC hF).exists_isCubeComparison hs c.hom
  have h : IsLayerComparison s F n σ _ κ' := ⟨B, q, c.hom, hB, hq, hc, hκ'⟩
  exact ⟨q, c.hom, hq, hc, eq_of_isLayerComparison hC hs hF S hσ hκ h ▸ hκ'⟩

/-- There is exactly one layer comparison. -/
theorem existsUnique_isLayerComparison (hσ' : IsCofiberSequence σ)
    (hy : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y) :
    ∃! κ : mk y ⟶ _, IsLayerComparison s F n σ
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) κ := by
  obtain ⟨B, hB⟩ := exists_isSkeletalCell hC hF n hσ' hσ
  obtain ⟨q, hq, -, c, hc, -⟩ := hB.existsUnique_iso hC hF S
  obtain rfl := hB.layerCube_empty.trans hy
  obtain ⟨κ, hκ⟩ := (hB.isSuspensionCube hC hF).exists_isCubeComparison hs c.hom
  have h : IsLayerComparison s F n σ _ κ := ⟨B, q, c.hom, hB, hq, hc, hκ⟩
  exact ⟨κ, h, fun κ' h' ↦ eq_of_isLayerComparison hC hs hF S hσ h' h⟩

omit hσ in
/-- The layer comparison is an isomorphism. -/
theorem isIso_of_isLayerComparison
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj (S.N n)}
    (hκ : IsLayerComparison s F n σ
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) κ) : IsIso κ := by
  obtain ⟨B, q, c, hB, hq, hc, hκ⟩ := hκ
  have := hB.epi_of_represents hC hF S hq
  obtain ⟨q', hq', -, c', hc', -⟩ := hB.existsUnique_iso hC hF S
  obtain rfl := hq.unique hq'
  obtain rfl : c = c'.hom := (cancel_epi q).1 (hc.trans hc'.symm)
  exact (hB.isSuspensionCube hC hF).isIso_of_isCubeComparison hs hκ inferInstance

end

end HigherAlgebra.FilteredObjects
