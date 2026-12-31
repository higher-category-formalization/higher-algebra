module

public import HigherAlgebra.FilteredObjects.LayerComparison
public import HigherAlgebra.FilteredObjects.SkeletalGaps
public import HigherAlgebra.Pointed.DistinguishedTriangles
import HigherAlgebra.DoldKan.LastFace
import HigherAlgebra.DoldKan.SplitNormalization
import HigherAlgebra.Pointed.SuspensionCubeBoundary

/-!
# The boundary maps between the layers

Let `X` be a simplicial object of a stable quasicategory, and let `D(n)` be its skeleta. The layer
`D(n + 1) / D(n)` is the `n`-fold suspension of the summand `N_n` of `X_n` that does not come from
degeneracies. The cofiber sequence of `D(n) ⟶ D(n + 1) ⟶ D(n + 2)` has a boundary map from the layer
of `n + 1` to the suspension of the layer of `n`. This file computes it
(`comp_map_eq_of_isLayerComparison`). Let `t : N_(n + 1) ⟶ X_(n + 1)` be a section of the projection
that goes to zero under all faces but the last one. Then the boundary map is the `(n + 1)`-fold
suspension of the composite of `t`, the last face and the projection to `N_n`.

For the proof we restrict a skeletal gap to the category `BoundaryIndex n`. This gives one diagram
that contains the cubes of both layers and the square of the boundary map.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.DoldKan HigherAlgebra.GappedObjects HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.SimplexCategory HigherAlgebra.SimplexCategory.Faces HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}
  {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C}
  {M : smallNerve.{u} (AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ) ⟶ C}

omit [C.Quasicategory] in
/-- The first edge of the square of `0 ≤ n ≤ n + 1` is the arrow `D(n) ⟶ D(n + 1)`. -/
theorem ι₀_gapSquare (h : smallNerveMap firstRow ≫ G = smallNerveMap strictRow ≫ F) (n : ℕ) :
    SSet.ι₀ ≫ gapSquare G n.zero_le n.le_succ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ≫
        smallNerveMap strictRow ≫ F := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
  refine (congrArg (· ≫ G) (?_ : (SSet.ι₀ ≫ squareIsoNerve.hom ≫ nerveMap _ : Δ[1] ⟶ _) =
    SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ≫
      smallNerveMap firstRow))
  exact SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl rfl)

/-- The functor that sends a face `f` and a corner `(i, e)` to the source of `f` and to the vertex
`(i, e)` of the square of `n ≤ n + 1 ≤ n + 2`. -/
private abbrev boundaryInclusion (n : ℕ) :
    BoundaryIndex n ⥤ AugmentedSimplexCategoryᵒᵖ × OrderedPairs ℕ :=
  (IsBoundaryIndex n).ι ⋙ (Faces.source (n + 1) ⋙ (ordinalsLE (n + 1)).ι).prod
    (gapCorners n.le_succ (n + 1).le_succ)

private theorem lowerFaces_comp (n : ℕ) : lowerFaces n 0 ⋙ boundaryInclusion n =
    (Faces.source n ⋙ inclusionAt _ (1, 1)) ⋙ cellInclusion n :=
  congrArg (Functor.prod' (Faces.source n ⋙ (ordinalsLE n).ι)) (CategoryTheory.Functor.ext
    (F := (Functor.const _).obj (0, 0) ⋙ gapCorners n.le_succ (n + 1).le_succ)
    (G := (Functor.const _).obj (1, 1) ⋙ gapCorners n.zero_le n.le_succ)
    (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem upperFaces_comp (n : ℕ) : upperFaces n 1 ⋙ boundaryInclusion n =
    (Faces.source (n + 1) ⋙ inclusionAt _ (1, 1)) ⋙ cellInclusion (n + 1) :=
  congrArg (Functor.prod' (Faces.source (n + 1) ⋙ (ordinalsLE (n + 1)).ι))
    (CategoryTheory.Functor.ext
      (F := (Functor.const _).obj (1, 1) ⋙ gapCorners n.le_succ (n + 1).le_succ)
      (G := (Functor.const _).obj (1, 1) ⋙ gapCorners (n + 1).zero_le (n + 1).le_succ)
      (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)

namespace IsSkeletalGap

/-- The restriction of a skeletal gap is zero at the nonempty faces that are not large. -/
private theorem isZero_boundaryInclusion (h : IsSkeletalGap F G M) (hC : IsStable C)
    (hF : IsStrictlyAssociated X F) {n : ℕ} (x : BoundaryIndex n) (hx : IsNonemptyIndex n x)
    (hx' : ¬ IsLargeIndex n x) : IsZero C ((smallNerveMap (boundaryInclusion n) ≫ M).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj x))) := by
  rw [app_smallNerveMap_comp _ M rfl]
  obtain ⟨⟨f, ⟨i, e⟩⟩, hf⟩ := x
  obtain ⟨a, ha⟩ := exists_simplexInclusion_obj_eq (a := op f.unop.obj.left) hx
  have hm : (a.unop.len : ℤ) + 1 = (vertices f).card := by
    rw [card_vertices]
    exact congrArg (fun z ↦ augmentedSimplexDegree z.unop + 1) ha
  have hx' : ¬ n + 1 + e.val ≤ (vertices f).card := hx'
  have e' : (boundaryInclusion n).obj ⟨(f, (i, e)), hf⟩ =
      (simplexInclusion.obj a, (gapCorners n.le_succ (n + 1).le_succ).obj (i, e)) :=
    _root_.Prod.ext ha.symm rfl
  rw [e']
  fin_cases e
  · have hm' : a.unop.len < n := by
      change ¬ n + 1 + 0 ≤ _ at hx'
      lia
    fin_cases i
    · exact h.isZero hF hm'
    · exact h.isZero_add_two hC hF hm'
  · have hm' : a.unop.len < n + 1 := by
      change ¬ n + 1 + 1 ≤ _ at hx'
      lia
    fin_cases i
    · exact (h.isGappedSequence _).1 (n + 1)
    · exact h.isZero hF hm'

/-- In the first row, a skeletal gap has the values of `X`. -/
private theorem isValue_row (h : IsSkeletalGap F G M) (hF : IsStrictlyAssociated X F)
    {a b : strictNonemptyPairs.FullSubcategory} (ψ : a ⟶ b) :
    IsValue M (rowInclusion.map (strictPairs.ι.map (strictInclusion.map ψ)))
      ((homotopySimplicialObject X).map (strictToSimplex.map ψ)) := by
  have e : smallNerveMap (strictInclusion ⋙ strictPairs.ι ⋙ rowInclusion) ≫ M =
      smallNerveMap strictToSimplex ≫ X :=
    (congrArg (smallNerveMap strictInclusion ≫ ·) h.row).trans hF.1
  refine (isValue_comp_iff (strictInclusion ⋙ strictPairs.ι ⋙ rowInclusion) M ψ _).1 ?_
  rw [e]
  exact (isValue_comp_iff strictToSimplex X ψ _).2 (isValue_smallHom X _)

end IsSkeletalGap

section Algebra

variable {E : Type*} [Category* E] {Q N X₁ X₀ V V₀ L L₀ A : E} {e : Q ⟶ N} {t : N ⟶ X₁}
  {p : X₁ ⟶ V}

private theorem comp_eq_of_section {k : V ⟶ L} {c : L ⟶ N} {q : X₁ ⟶ L} {π : X₁ ⟶ N}
    (h : p ≫ k = q) (hc : q ≫ c = π) (ht : t ≫ π = 𝟙 N) : (((e ≫ t) ≫ p) ≫ k) ≫ c = e := by
  subst h
  simp only [Category.assoc] at hc ⊢
  rw [hc, ht, Category.comp_id]

private theorem comp_eq_zero_of_face [HasZeroMorphisms E] {f : V ⟶ V₀} {δ : X₁ ⟶ X₀}
    {p' : X₀ ⟶ V₀} (h : δ ≫ p' = p ≫ f) (ht : t ≫ δ = 0) : ((e ≫ t) ≫ p) ≫ f = 0 := by
  simp only [Category.assoc, ← h]
  rw [← Category.assoc t, ht, zero_comp, comp_zero]

private theorem comp_eq_comp_of_face {t : Q ⟶ X₁} {δ : X₁ ⟶ X₀} {q : X₀ ⟶ L₀} {i : L₀ ⟶ V₀}
    {p' : X₀ ⟶ V₀} {g : V ⟶ V₀} {j : X₀ ⟶ X₀} (h : δ ≫ p' = p ≫ g) (h' : q ≫ i = j ≫ p')
    (hj : j = 𝟙 X₀) : (t ≫ δ ≫ q) ≫ i = (t ≫ p) ≫ g := by
  subst hj
  simp only [Category.assoc, h', ← h, Category.id_comp]

private theorem comp_eq_of_face {r : Q ⟶ N} {d : N ⟶ A} {δ : X₁ ⟶ X₀} {q : X₀ ⟶ L₀} {c : L₀ ⟶ A}
    {π : X₀ ⟶ A} (hr : r = e) (hd : t ≫ δ ≫ π = d) (hc : q ≫ c = π) :
    r ≫ d = ((e ≫ t) ≫ δ ≫ q) ≫ c := by
  simp only [hr, ← hd, ← hc, Category.assoc]

end Algebra

/-- Let `κ` and `κ'` be the comparisons of the layers of `n` and `n + 1` with suspensions of `N_n`
and `N_(n + 1)`, and let `δ` be the boundary map between these layers. Let `t` be a section of the
projection `X_(n + 1) ⟶ N_(n + 1)` that goes to zero under all faces but the last one, and let `d`
be the composite of `t`, the last face and the projection to `N_n`. Then `κ` and `κ'` commute with
`δ` and the suspension of `d`. -/
theorem comp_map_eq_of_isLayerComparison [Preadditive C.HomotopyCategory]
    [HasFiniteProducts C.HomotopyCategory] {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hC : IsStable C) (hs : IsSuspensionSection s) (hF : IsStrictlyAssociated X F)
    (hG : IsGappedSequence G) (h : smallNerveMap firstRow ≫ G = smallNerveMap strictRow ≫ F)
    (S : SimplicialObject.Splitting (homotopySimplicialObject X)) {n : ℕ} {y y' : C _⦋0⦌}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj (S.N n)}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).obj (S.N (n + 1))}
    (hκ : IsLayerComparison s F n (gapSquare G n.zero_le n.le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) κ)
    (hκ' : IsLayerComparison s F (n + 1) (gapSquare G (n + 1).zero_le (n + 1).le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n + 1⦌))) κ')
    {δ : mk y' ⟶ (mapHomotopyCategory (suspension s)).obj (mk y)}
    (hδ : IsBoundaryMap y (gapSquare G n.le_succ (n + 1).le_succ) (s.app _ y)
      (S := (suspension s).app _ y) δ)
    {d : S.N (n + 1) ⟶ S.N n} {t : S.N (n + 1) ⟶ (homotopySimplicialObject X) _⦋n + 1⦌}
    (ht : t ≫ S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n + 1⦌)) = 𝟙 _)
    (ht' : ∀ j, j ≠ Fin.last _ → t ≫ (homotopySimplicialObject X).δ j = 0)
    (ht'' : t ≫ (homotopySimplicialObject X).δ (Fin.last _) ≫
      S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) = d) :
    δ ≫ (mapHomotopyCategory (suspension s)).map κ =
      κ' ≫ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).map d := by
  obtain ⟨M, hM⟩ := exists_isSkeletalGap hC hF hG h
  obtain ⟨q, c, hq, hc, hκ₁⟩ :=
    hκ.exists_isCubeComparison hC hs hF S (ι₀_gapSquare h n) (hM.isSkeletalCell n)
  obtain ⟨q', c', hq', hc', hκ₁'⟩ :=
    hκ'.exists_isCubeComparison hC hs hF S (ι₀_gapSquare h (n + 1)) (hM.isSkeletalCell (n + 1))
  have := isIso_of_isLayerComparison hC hs hF S hκ'
  -- The values of the first row of the gapped objects at `[n + 1]` and at `[n]`.
  let a : strictNonemptyPairs.FullSubcategory := ⟨(n + 2, op ⦋n + 1⦌), (n + 1).lt_succ_self⟩
  let b (e : ℕ) : strictNonemptyPairs.FullSubcategory :=
    ⟨(n + 1 + e, op ⦋n⦌), (by lia : n < n + 1 + e)⟩
  have hδ' (j : Fin (n + 2)) := hM.isValue_row hF
    (ObjectProperty.homMk (𝟙 _, (SimplexCategory.δ j).op) : a ⟶ b 1)
  have h₁ := hM.isValue_row hF (ObjectProperty.homMk (homOfLE (Nat.le_succ _), 𝟙 _) : b 0 ⟶ b 1)
  -- The arrows from the first row to the values at `(n, n + 2)`.
  let e₁ : (⟨(0, n + 2), Nat.zero_le _⟩ : OrderedPairs ℕ) ⟶ ⟨(n, n + 2), Nat.le_add_right _ _⟩ :=
    homOfLE ⟨n.zero_le, le_rfl⟩
  obtain ⟨p, hp⟩ := exists_isValue M ((pairsAt (simplexInclusion.obj (op ⦋n + 1⦌))).map e₁)
    (hδ' 0).ends_eq.1 rfl
  obtain ⟨p₂, hp₂⟩ := exists_isValue M ((pairsAt (simplexInclusion.obj (op ⦋n⦌))).map e₁)
    (hδ' 0).ends_eq.2 rfl
  have hq₁ := (isValue_comp_iff (cellInclusion n) M _ _).1 hq
  have hq₁' := (isValue_comp_iff (cellInclusion (n + 1)) M _ _).1 hq'
  -- The other arrows between the values at `(n, n + 1)`, `(n, n + 2)` and `(n + 1, n + 2)`.
  obtain ⟨i, hi⟩ := exists_isValue M ((pairsAt (simplexInclusion.obj (op ⦋n⦌))).map
    (show (⟨(n, n + 1), n.le_succ⟩ : OrderedPairs ℕ) ⟶ ⟨(n, n + 2), Nat.le_add_right _ _⟩ from
      homOfLE ⟨le_rfl, Nat.le_succ _⟩)) hq₁.ends_eq.2 rfl
  obtain ⟨g, hg⟩ := exists_isValue M ((simplexInclusion.map (SimplexCategory.δ (Fin.last _)).op,
    𝟙 _) : (simplexInclusion.obj (op ⦋n + 1⦌), (⟨(n, n + 2), Nat.le_add_right _ _⟩ :
      OrderedPairs ℕ)) ⟶ (simplexInclusion.obj (op ⦋n⦌), _)) rfl rfl
  obtain ⟨k, hk⟩ := exists_isValue M ((pairsAt (simplexInclusion.obj (op ⦋n + 1⦌))).map
    (show (⟨(n, n + 2), Nat.le_add_right _ _⟩ : OrderedPairs ℕ) ⟶ ⟨(n + 1, n + 2), Nat.le_succ _⟩
      from homOfLE ⟨n.le_succ, le_rfl⟩)) rfl hq₁'.ends_eq.2
  have : IsIso i := hi.isIso_iff.2 (hM.isIso_smallHom hC hF le_rfl)
  have s₁ := (hδ' (Fin.last _)).comp_eq_comp hp₂ hp hg
    (_root_.Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Subsingleton.elim _ _))
  have s₂ := hq₁.comp_eq_comp hi h₁ hp₂ (_root_.Prod.ext rfl (Subsingleton.elim _ _))
  have s₃ : p ≫ k = q' := (hp.comp hk).unique (hq₁'.congr
    (_root_.Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)))
  have h₁' : (homotopySimplicialObject X).map (𝟙 (op ⦋n⦌)) = 𝟙 _ :=
    (homotopySimplicialObject X).map_id _
  -- The section `t` as a morphism from a vertex of `C`.
  obtain ⟨w, hw⟩ : ∃ w : C _⦋0⦌, mk w = S.N (n + 1) := objEquiv.symm.surjective _
  let t' : mk w ⟶ mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n + 1⦌)))) :=
    eqToHom hw ≫ t
  have hc₁ : ((t' ≫ p) ≫ k) ≫ c' = eqToHom hw :=
    comp_eq_of_section s₃ hc' ht
  have : IsIso (((t' ≫ p) ≫ k) ≫ c') := hc₁ ▸ inferInstance
  refine comp_map_eq_of_isCubeComparison (W := smallNerveMap (boundaryInclusion n) ≫ M)
    (σ := t' ≫ p) (b := t' ≫ (homotopySimplicialObject X).δ (Fin.last _) ≫ q) (i := i) (g := g)
    (k := k) (c := c) (c' := c') hs (hM.isZero_boundaryInclusion hC hF) (fun j hj v' f hf ↦ ?_)
    ((isValue_comp_iff (boundaryInclusion n) M _ _).2 ?_)
    (r := ObjectProperty.homMk (Quiver.Hom.op (ObjectProperty.homMk (Over.homMk
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (Fin.last _))))), 𝟙 _))
    ((isValue_comp_iff (boundaryInclusion n) M _ _).2 ?_) ?_
    ((isValue_comp_iff (boundaryInclusion n) M _ _).2 ?_) ?_ ?_ ?_ ?_
  · have hf := (isValue_comp_iff (boundaryInclusion n) M _ _).1 hf
    obtain ⟨p₃, hp₃⟩ := exists_isValue M ((pairsAt (simplexInclusion.obj (op ⦋n⦌))).map e₁)
      (hδ' 0).ends_eq.2 hf.ends_eq.2
    exact comp_eq_zero_of_face ((hδ' j).comp_eq_comp hp₃ hp hf (_root_.Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Subsingleton.elim _ _))) (ht' j hj)
  · exact hi.congr (_root_.Prod.ext rfl (Subsingleton.elim _ _))
  · exact hg.congr (_root_.Prod.ext rfl (Subsingleton.elim _ _))
  · exact comp_eq_comp_of_face s₁ s₂ h₁'
  · exact hk.congr (_root_.Prod.ext rfl (Subsingleton.elim _ _))
  · exact (congrArg (fun E ↦ IsCubeComparison s (smallNerveMap E ≫ M) c κ)
      (lowerFaces_comp n)).mpr hκ₁
  · exact (congrArg (fun E ↦ IsCubeComparison s (smallNerveMap E ≫ M) c' κ')
      (upperFaces_comp n)).mpr hκ₁'
  · have e : gapSquare G n.le_succ (n + 1).le_succ =
        squareIso.hom ≫ smallNerveMap (emptySquare n) ≫ smallNerveMap (boundaryInclusion n) ≫ M :=
      congrArg (fun z ↦ gapSquare z n.le_succ (n + 1).le_succ) hM.empty.symm
    exact e ▸ hδ
  · exact comp_eq_of_face hc₁ ht'' hc

/-- The boundary map between the layers of `n + 1` and `n` is the `(n + 1)`-fold suspension of the
differential of the complex of nondegenerate summands, up to the sign `(-1) ^ (n + 1)`. -/
theorem comp_map_eq_nondegComplex_d_of_isLayerComparison [Preadditive C.HomotopyCategory]
    [HasFiniteProducts C.HomotopyCategory] {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hC : IsStable C) (hs : IsSuspensionSection s) (hF : IsStrictlyAssociated X F)
    (hG : IsGappedSequence G) (h : smallNerveMap firstRow ≫ G = smallNerveMap strictRow ≫ F)
    (S : SimplicialObject.Splitting (homotopySimplicialObject X)) {n : ℕ} {y y' : C _⦋0⦌}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj (S.N n)}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).obj (S.N (n + 1))}
    (hκ : IsLayerComparison s F n (gapSquare G n.zero_le n.le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) κ)
    (hκ' : IsLayerComparison s F (n + 1) (gapSquare G (n + 1).zero_le (n + 1).le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n + 1⦌))) κ')
    {δ : mk y' ⟶ (mapHomotopyCategory (suspension s)).obj (mk y)}
    (hδ : IsBoundaryMap y (gapSquare G n.le_succ (n + 1).le_succ) (s.app _ y)
      (S := (suspension s).app _ y) δ) :
    δ ≫ (mapHomotopyCategory (suspension s)).map κ =
      κ' ≫ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).map
        ((-1 : ℤ) ^ (n + 1) • S.nondegComplex.d (n + 1) n) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := (Normalization.ofSplitting S).exists_lastFace n
  have hr (n : ℕ) : (Normalization.ofSplitting S).r.f n =
      S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) :=
    (S.toNondegComplex_f n).trans (S.PInfty_comp_πSummand_id n)
  rw [hr] at h₁ h₃
  exact comp_map_eq_of_isLayerComparison hC hs hF hG h S hκ hκ' hδ h₁ h₂ h₃

end HigherAlgebra.FilteredObjects
