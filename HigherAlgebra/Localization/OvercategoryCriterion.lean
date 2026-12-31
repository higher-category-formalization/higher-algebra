module

public import HigherAlgebra.Localization.EquivalenceAfterInverting
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.IntervalReplacement
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# A criterion for localizations by overcategories

Let `W` be a set of edges of a simplicial set `K`, and let `θ : K ⟶ M` be a functor to a
quasicategory that is surjective on vertices and sends the edges in `W` to equivalences. For a
vertex `y` of `K`, the overcategory of `θ y` has a base change `K ×_M M_{/θ y}` over `K`, and this
base change has the vertex `(y, id)`. We prove that `θ` is the localization of `K` at `W` if all
these vertices are equivalences after inverting `W`.

For the proof, replace `K` by a localization `L : K ⟶ D` whose base changes along fiber products of
left and right fibrations are weak homotopy equivalences, and factor `θ` as `L` followed by
`g : D ⟶ M`. The mapping spaces of `D` and of `M` can be computed from fiber products with
overcategories, and the hypothesis then shows that `g` is fully faithful.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory hiding rightMappingSpace rightMappingSpaceMap
  rightMappingSpaceMap_homEquiv rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {K D M : SSet.{u}}

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### The functor of overcategories -/

/-- The functor between the overcategories of `y` and `g y`. -/
private noncomputable def overMap (g : D ⟶ M) (y : D _⦋0⦌) :
    leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ⟶
      leftJoinExtensions (SSet.const (g.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ M) :=
  ((leftJoinExtensionsArrow Δ[0]).map (Under.homMk g (SSet.const_comp _ _) :
    Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ⟶
      Under.mk (SSet.const (g.app (op ⦋0⦌) y)))).left

private theorem overMap_projection (g : D ⟶ M) (y : D _⦋0⦌) :
    overMap g y ≫ leftJoinExtensionsProjection _ = leftJoinExtensionsProjection _ ≫ g :=
  Arrow.w ((leftJoinExtensionsArrow Δ[0]).map (Under.homMk g (SSet.const_comp _ _) :
    Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ⟶
      Under.mk (SSet.const (g.app (op ⦋0⦌) y))))

private theorem const_identity_overMap (g : D ⟶ M) (y : D _⦋0⦌) :
    (SSet.const (pointOvercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ≫ overMap g y =
      SSet.const (pointOvercategoryIdentity (g.app (op ⦋0⦌) y)) := by
  rw [SSet.const_comp]
  congr 1
  apply (leftJoinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  change (pointOvercategoryIdentity y).right ≫ g = (pointOvercategoryIdentity _).right
  rw [pointOvercategoryIdentity_right, pointOvercategoryIdentity_right, SSet.const_comp]

private theorem rightMappingSpaceMap_fst (g : D ⟶ M) (x y : D _⦋0⦌) :
    rightMappingSpaceMap g x y ≫ pullback.fst _ _ = pullback.fst _ _ ≫ overMap g y := by
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let T := rightMappingSpace x y
  let Y : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  let Z : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const (g.app (op ⦋0⦌) y))
  let γ : Y ⟶ Z := Under.homMk g (SSet.const_comp _ _)
  let f : T ⟶ (leftJoinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj Y := pullback.fst _ _
  apply (adj.homEquiv T Z).symm.injective
  apply Under.UnderMorphism.ext
  have h := rightMappingSpaceMap_homEquiv g x y (𝟙 T)
  rw [Category.id_comp] at h
  have h₁ := congrArg Under.Hom.right (adj.homEquiv_naturality_right_symm f γ)
  have h₂ : (rightMappingSpaceHomEquiv T x y (𝟙 T)).val = ((adj.homEquiv T Y).symm f).right :=
    congrArg (fun k ↦ ((adj.homEquiv T Y).symm k).right) (Category.id_comp f)
  exact h.trans ((congrArg (· ≫ g) h₂).trans h₁.symm)

/-! ### The criterion -/

variable {W : Set ((Δ[1] : SSet.{u}) ⟶ K)} {θ : K ⟶ M}

/-- The base change along `θ` of the overcategory of `θ y`, as an object over `K`. -/
noncomputable abbrev overcategoryBaseChange (θ : K ⟶ M) (y : K _⦋0⦌) : Over K :=
  Over.mk (pullback.fst θ (leftJoinExtensionsProjection
    (SSet.const (θ.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ M)))

/-- The vertex `y` of `K` with the identity of `θ y`. -/
@[expose] noncomputable def toOvercategoryBaseChange (θ : K ⟶ M) (y : K _⦋0⦌) :
    Over.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) ⟶ overcategoryBaseChange θ y :=
  Over.homMk (pullback.lift (SSet.const y) (SSet.const (pointOvercategoryIdentity _)) (by
    rw [pointOvercategoryIdentity_comp_projection, SSet.const_comp])) (pullback.lift_fst _ _ _)

/-- The main step of the criterion. The hypothesis on `L` is the property of the replacement in
`exists_isLocalizationAt_forall_isPullback`. -/
private theorem weakEquivalence_overMap [D.Quasicategory] [M.Quasicategory] {L : K ⟶ D} {g : D ⟶ M}
    (hL : ∀ w ∈ W, IsEquivalenceEdge (w ≫ L))
    (hL' : ∀ {A R T X : SSet.{u}} {p : A ⟶ D} {q : R ⟶ D} {a : T ⟶ A} {r : T ⟶ R} {f : X ⟶ T}
        {k : X ⟶ K}, leftFibrations p → rightFibrations q → IsPullback a r p q →
        IsPullback f k (a ≫ p) L → simplicialGeometricWeakEquivalences f)
    {y : K _⦋0⦌} (h : IsEquivalenceAfterInverting W (toOvercategoryBaseChange (L ≫ g) y))
    {A : SSet.{u}} {p : A ⟶ D} (hp : leftFibrations p)
    {k : pullback (leftJoinExtensionsProjection
        (SSet.const (L.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)) p ⟶
      pullback (pullback.fst g (leftJoinExtensionsProjection
        (SSet.const (g.app (op ⦋0⦌) (L.app (op ⦋0⦌) y)) : (Δ[0] : SSet.{u}) ⟶ M))) p}
    (hk₁ : k ≫ pullback.fst _ _ ≫ pullback.snd _ _ = pullback.fst _ _ ≫ overMap g _)
    (hk₂ : k ≫ pullback.snd _ _ = pullback.snd _ _) :
    simplicialGeometricWeakEquivalences k := by
  let y₁ : D _⦋0⦌ := L.app (op ⦋0⦌) y
  let y₂ : M _⦋0⦌ := g.app (op ⦋0⦌) y₁
  let rM := leftJoinExtensionsProjection (SSet.const y₂ : (Δ[0] : SSet.{u}) ⟶ M)
  let rD := leftJoinExtensionsProjection (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ D)
  let q : pullback g rM ⟶ D := pullback.fst g rM
  have hq : rightFibrations q := rightFibrations.of_isPullback (IsPullback.of_hasPullback g rM).flip
    (rightFibrations_leftJoinExtensionsProjection _)
  let c : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y₁
  let F := pullback c p
  -- The fiber over `y₁`, included in the fiber product with the overcategory of `y₁`.
  let k₁ : F ⟶ pullback rD p :=
    pullback.lift (pullback.fst c p ≫ SSet.const (pointOvercategoryIdentity y₁)) (pullback.snd c p)
      (by rw [Category.assoc, pointOvercategoryIdentity_comp_projection, ← pullback.condition])
  have hk₁' : simplicialGeometricWeakEquivalences k₁ :=
    simplicialGeometricWeakEquivalences_fiber_overcategory hp y₁ (IsPullback.of_hasPullback c p)
      (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  -- The same fiber, included in the base change along `L`.
  let E := pullback (L ≫ g) rM
  let e : E ⟶ K := pullback.fst (L ≫ g) rM
  let Y := pullback (e ≫ L) p
  have he : (toOvercategoryBaseChange (L ≫ g) y).left ≫ e = SSet.const y :=
    Over.w (toOvercategoryBaseChange (L ≫ g) y)
  let k₂ : F ⟶ Y :=
    pullback.lift (pullback.fst c p ≫ (toOvercategoryBaseChange (L ≫ g) y).left)
      (pullback.snd c p) (by
        rw [Category.assoc, reassoc_of% he, SSet.const_comp]
        exact pullback.condition)
  have hk₂' : simplicialGeometricWeakEquivalences k₂ := by
    refine h.of_isPullback hL hp (x := pullback.fst c p) (x' := pullback.snd c p)
      (y := pullback.fst _ _) (y' := pullback.snd _ _) ?_ (IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    change IsPullback _ _ (SSet.const y ≫ L) p
    rw [SSet.const_comp]
    exact IsPullback.of_hasPullback c p
  -- The base change of `L`.
  let ι : E ⟶ pullback g rM := pullback.lift (e ≫ L) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition)
  let k₃ : Y ⟶ pullback q p := pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.lift_fst]; exact pullback.condition)
  have hk₃ : simplicialGeometricWeakEquivalences k₃ := by
    refine hL' (k := pullback.fst _ _ ≫ e) hp hq (IsPullback.of_hasPullback q p).flip ?_
    have sq₁ : IsPullback ι e q L := by
      refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback g rM).flip
      rw [pullback.lift_snd]
      exact (IsPullback.of_hasPullback (L ≫ g) rM).flip
    have sq₂ : IsPullback k₃ (pullback.fst (e ≫ L) p) (pullback.fst q p) ι := by
      refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q p).flip
      rw [pullback.lift_snd, pullback.lift_fst]
      exact (IsPullback.of_hasPullback (e ≫ L) p).flip
    have := sq₂.paste_vert sq₁
    rwa [pullback.condition] at this
  have hs : (toOvercategoryBaseChange (L ≫ g) y).left ≫ pullback.snd (L ≫ g) rM =
      SSet.const (pointOvercategoryIdentity y₂) := pullback.lift_snd _ _ _
  have hι : ι ≫ pullback.snd g rM = pullback.snd (L ≫ g) rM := pullback.lift_snd _ _ _
  have hk₂'' : k₂ ≫ pullback.fst (e ≫ L) p =
    pullback.fst c p ≫ (toOvercategoryBaseChange (L ≫ g) y).left := pullback.lift_fst _ _ _
  have hk₃' : k₃ ≫ pullback.fst q p = pullback.fst (e ≫ L) p ≫ ι := pullback.lift_fst _ _ _
  have hc₂ : (k₁ ≫ k) ≫ pullback.snd q p = (k₂ ≫ k₃) ≫ pullback.snd q p := by
    rw [Category.assoc, Category.assoc, hk₂, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd]
  have hc : k₁ ≫ k = k₂ ≫ k₃ := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) hc₂
    · change ((k₁ ≫ k) ≫ pullback.fst q p) ≫ q = ((k₂ ≫ k₃) ≫ pullback.fst q p) ≫ q
      rw [Category.assoc, Category.assoc (k₂ ≫ k₃), pullback.condition, ← Category.assoc, hc₂,
        Category.assoc]
    · rw [Category.assoc, Category.assoc, hk₁, pullback.lift_fst_assoc, Category.assoc,
        const_identity_overMap, Category.assoc, Category.assoc, reassoc_of% hk₃', hι,
        reassoc_of% hk₂'', hs]
  refine simplicialGeometricWeakEquivalences.of_precomp _ _ hk₁' ?_
  rw [hc]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hk₂' hk₃

/-- Under the hypotheses of the criterion, `g` induces weak homotopy equivalences on mapping
spaces. -/
private theorem weakEquivalence_rightMappingSpaceMap [D.Quasicategory] [M.Quasicategory]
    {L : K ⟶ D} {g : D ⟶ M} (hL : ∀ w ∈ W, IsEquivalenceEdge (w ≫ L))
    (hL' : ∀ {A R T X : SSet.{u}} {p : A ⟶ D} {q : R ⟶ D} {a : T ⟶ A} {r : T ⟶ R} {f : X ⟶ T}
        {k : X ⟶ K}, leftFibrations p → rightFibrations q → IsPullback a r p q →
        IsPullback f k (a ≫ p) L → simplicialGeometricWeakEquivalences f)
    {y : K _⦋0⦌} (h : IsEquivalenceAfterInverting W (toOvercategoryBaseChange (L ≫ g) y))
    (x : D _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap g x (L.app (op ⦋0⦌) y)) := by
  let y₁ : D _⦋0⦌ := L.app (op ⦋0⦌) y
  let y₂ : M _⦋0⦌ := g.app (op ⦋0⦌) y₁
  let x₂ : M _⦋0⦌ := g.app (op ⦋0⦌) x
  let rM := leftJoinExtensionsProjection (SSet.const y₂ : (Δ[0] : SSet.{u}) ⟶ M)
  let rD := leftJoinExtensionsProjection (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ D)
  let q : pullback g rM ⟶ D := pullback.fst g rM
  have hrD : rightFibrations rD := rightFibrations_leftJoinExtensionsProjection _
  have hq : rightFibrations q := rightFibrations.of_isPullback (IsPullback.of_hasPullback g rM).flip
    (rightFibrations_leftJoinExtensionsProjection _)
  let p := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  have hu : SSet.const (pointUndercategoryIdentity x) ≫ p = SSet.const x :=
    pointUndercategoryIdentity_comp_projection x
  let cx : (Δ[0] : SSet.{u}) ⟶ D := SSet.const x
  let cx₂ : (Δ[0] : SSet.{u}) ⟶ M := SSet.const x₂
  have hcx : cx ≫ g = cx₂ := SSet.const_comp _ _
  have ho : overMap g y₁ ≫ rM = rD ≫ g := overMap_projection g y₁
  let k : pullback rD p ⟶ pullback q p :=
    pullback.lift (pullback.lift (pullback.fst rD p ≫ rD) (pullback.fst rD p ≫ overMap g y₁)
      (by rw [Category.assoc, Category.assoc, ho])) (pullback.snd rD p)
      ((pullback.lift_fst _ _ _).trans pullback.condition)
  have hk₁ : k ≫ pullback.fst q p = pullback.lift (pullback.fst rD p ≫ rD)
      (pullback.fst rD p ≫ overMap g y₁) (by rw [Category.assoc, Category.assoc, ho]) :=
    pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd q p = pullback.snd rD p := pullback.lift_snd _ _ _
  have hk : simplicialGeometricWeakEquivalences k := by
    refine weakEquivalence_overMap hL hL' h (leftFibrations_joinExtensionsProjection _) ?_ hk₂
    rw [reassoc_of% hk₁]
    exact pullback.lift_snd _ _ _
  -- The mapping spaces are the fibers over `x`.
  let i : pullback rD cx ⟶ pullback rD p := pullback.lift (pullback.fst rD cx)
    (pullback.snd rD cx ≫ SSet.const (pointUndercategoryIdentity x)) (by
      rw [Category.assoc, hu]; exact pullback.condition)
  have hi : simplicialGeometricWeakEquivalences i :=
    simplicialGeometricWeakEquivalences_fiber_undercategory hrD x (IsPullback.of_hasPullback rD cx)
      (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  let f : pullback rM cx₂ ⟶ pullback g rM := pullback.lift (pullback.snd rM cx₂ ≫ cx)
    (pullback.fst rM cx₂) (by rw [Category.assoc, hcx]; exact pullback.condition.symm)
  have sq : IsPullback f (pullback.snd rM cx₂) q cx := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback g rM).flip
    rw [pullback.lift_snd, hcx]
    exact IsPullback.of_hasPullback rM cx₂
  let j : pullback rM cx₂ ⟶ pullback q p := pullback.lift f
    (pullback.snd rM cx₂ ≫ SSet.const (pointUndercategoryIdentity x)) (by
      rw [Category.assoc, hu]; exact sq.w)
  have hj : simplicialGeometricWeakEquivalences j :=
    simplicialGeometricWeakEquivalences_fiber_undercategory hq x sq (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  let m : pullback rD cx ⟶ pullback rM cx₂ := rightMappingSpaceMap g x y₁
  have hm : m ≫ pullback.fst rM cx₂ = pullback.fst rD cx ≫ overMap g y₁ :=
    rightMappingSpaceMap_fst g x y₁
  have hm' : m ≫ pullback.snd rM cx₂ = pullback.snd rD cx :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc₂ : (m ≫ j) ≫ pullback.snd q p = (i ≫ k) ≫ pullback.snd q p := by
    rw [Category.assoc, Category.assoc, hk₂, pullback.lift_snd, pullback.lift_snd,
      reassoc_of% hm']
  have hc : m ≫ j = i ≫ k := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) hc₂
    · change ((m ≫ j) ≫ pullback.fst q p) ≫ q = ((i ≫ k) ≫ pullback.fst q p) ≫ q
      rw [Category.assoc, Category.assoc (i ≫ k), pullback.condition, ← Category.assoc, hc₂,
        Category.assoc]
    · have hi₁ : i ≫ pullback.fst rD p = pullback.fst rD cx := pullback.lift_fst _ _ _
      have hj₁ : j ≫ pullback.fst q p = f := pullback.lift_fst _ _ _
      have hf : f ≫ pullback.snd g rM = pullback.fst rM cx₂ := pullback.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj₁,
        reassoc_of% hk₁, hf, hm, ← hi₁, Category.assoc]
      exact congrArg (i ≫ ·) (pullback.lift_snd _ _ _).symm
  refine simplicialGeometricWeakEquivalences.of_postcomp _ _ hj ?_
  change simplicialGeometricWeakEquivalences (m ≫ j)
  rw [hc]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi hk

/-- Let `W` be a set of edges of `K` and let `θ : K ⟶ M` be a functor to a quasicategory that is
surjective on vertices and sends the edges in `W` to equivalences. Suppose that for every vertex `y`
of `K`, the inclusion of the vertex `(y, id)` in the base change of the overcategory of `θ y` is an
equivalence after inverting `W`. Then `θ` is the localization of `K` at `W`. -/
theorem isLocalizationAt_of_isEquivalenceAfterInverting [M.Quasicategory]
    (hW : ∀ w ∈ W, IsEquivalenceEdge (w ≫ θ)) (hθ : Function.Surjective (θ.app (op ⦋0⦌)))
    (h : ∀ y, IsEquivalenceAfterInverting W (toOvercategoryBaseChange θ y)) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) θ := by
  obtain ⟨D, _, L, _, hL, hs, hL'⟩ := exists_isLocalizationAt_forall_isPullback W
  obtain ⟨g, rfl⟩ : ∃ g : D ⟶ M, L ≫ g = θ := by
    obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hL
      (invertsMorphisms_mem_iff.2 hW)
    obtain ⟨g, hg, -⟩ := HigherAlgebra.Quasicategories.exists_areHomotopic_extension L k hk
    exact ⟨g, hg⟩
  refine isLocalizationAt_comp_of_categoricalEquivalences hL ?_
  have hLW := invertsMorphisms_mem_iff.1 hL.1
  have hff : SimplicialMap.IsFullyFaithful g :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap g).2
      fun x y ↦ by
        obtain ⟨y, rfl⟩ := hs y
        have := rightMappingSpace_kanComplex x (L.app (op ⦋0⦌) y)
        have := rightMappingSpace_kanComplex (g.app (op ⦋0⦌) x)
          (g.app (op ⦋0⦌) (L.app (op ⦋0⦌) y))
        rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
          ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
        exact weakEquivalence_rightMappingSpaceMap hLW hL' (h y) x
  have hsurj : Function.Surjective (g.app (op ⦋0⦌)) := fun z ↦ by
    obtain ⟨y, rfl⟩ := hθ z
    exact ⟨L.app _ y, rfl⟩
  refine SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff g).2 ⟨hff, ⟨fun z ↦ ?_⟩⟩)
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨y, rfl⟩ := hsurj z
  exact ⟨HomotopyCategory.mk y, ⟨Iso.refl _⟩⟩

end HigherAlgebra.Localization
