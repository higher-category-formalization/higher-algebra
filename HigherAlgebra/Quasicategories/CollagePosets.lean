module

public import HigherAlgebra.Nerve.SubsetNerves
public import HigherAlgebra.Quasicategories.ColimitsOverTransitivity
public import HigherAlgebra.Quasicategories.FreeCones
import HigherAlgebra.Quasicategories.FullSubcategoryCofinality
-- The private theorem `quasicategory_relativeLink` says that relative slices are ∞-categories.
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences

/-!
# Free cones and partially ordered sets

Let `h` be a map from the collage of `i : A ⟶ B` and the identity of `B`, and let `g : Z ⟶ B`. Let
`Z₁` be a full subcategory of `Z` which contains the source of each map to an object of `Z₁`. If `h`
is free at all objects of `Z`, then the restriction of `h` to the collage of `i` and `g` is given by
colimits over the slices of the collage of `i` and the restriction of `g` to `Z₁`. This smaller
collage contains all of `A`.

Now let `Z` be the nerve of a subset `S'` of a partially ordered set, let `S ⊆ S'` be a smaller
subset, and let `y` be a maximal element of `S'` outside of `S`. Let `R₁` be a subset of `S` such
that each element of `S` below `y` and outside of `R₁` lies below exactly one element of `R₁` below
`y`. If `h` is free at `y` and at the elements of `R₁`, then the restriction of `h` is given at `y`
by a colimit over the slice of the collage for `S`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.RelativeSlices HigherAlgebra.Nerve
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B C O Z Z₁ : SSet.{u}} {q : C ⟶ O} {j : B ⟶ O} {i : A ⟶ B} {h : collage i (𝟙 B) ⟶ C}
  {W : (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B) → Prop}

/-- The vertex of the point. -/
private abbrev point : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))

/-- Let `Z₁` be a full subcategory of `Z` which contains the source of each map to an object of
`Z₁`. If `h` is free at all objects of `Z`, then it is given by colimits over the slices of the
collage for `Z₁`, for the cones with cone point outside of `Z₁`. It is enough to test the freeness
of `h` along maps with target outside of `Z₁`. -/
private theorem isColimitOverCone_collageMap_of_isFreeAt [A.Quasicategory] [B.Quasicategory]
    [Z.Quasicategory] [O.Quasicategory] (hq : categoricalFibrations q)
    (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j) {g : Z ⟶ B} {g₁ : Z₁ ⟶ B}
    (hfree : ∀ z : (Δ[0] : SSet.{u}) ⟶ Z, IsFreeAt q j i h W (z ≫ g))
    (z : Z₁ ⟶ Z) [Mono z] (hz : IsFullOnVertices z) (r : z ≫ g = g₁)
    (hcl : ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Z,
      SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ ε) ∈ Set.range (z.app (op ⦋0⦌)) →
        SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ ε) ∈ Set.range (z.app (op ⦋0⦌)))
    (hW : ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Z,
      SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ ε) ∉ Set.range (z.app (op ⦋0⦌)) → W (ε ≫ g))
    (x : (collage i g) _⦋0⦌)
    (e : simplicialJoin (simplicialJoin (relativeLink (collageMap i z r)
      (yonedaEquiv.symm x)) Δ[0]) (Δ[0] : SSet.{u}) ⟶ collage i g)
    (he : simplicialJoinInl _ _ ≫ e = linkEvaluation (collageMap i z r) (yonedaEquiv.symm x))
    (he' : SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e) ∉
      Set.range ((collageMap i z r).app (op ⦋0⦌))) :
    IsColimitOverCone q (linkEvaluation (collageMap i z r) (yonedaEquiv.symm x) ≫
      collageMap i g (Category.comp_id g) ≫ h) (e ≫ collageToBase i g ≫ j) := by
  have hj : (collageMap i g (Category.comp_id g) ≫ h) ≫ q = collageToBase i g ≫ j := by
    rw [Category.assoc, hh, collageMap_toBase_assoc]
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  have hl : collageInl i g₁ ≫ collageMap i z r = collageInl i g := collageInl_map z r
  have mem (f : (Δ[0] : SSet.{u}) ⟶ Z) := collageInr_mem_range_collageMap_iff (i := i) z r
    (SSet.yonedaEquiv f)
  simp only [← SSet.yonedaEquiv_comp] at mem
  rw [← hj]
  refine isColimitOverCone_linkEvaluation_of_le hq (P := rangeVertexProperty (collageMap i z r))
    (fun ε hε ↦ ?_) (collageInl i g) isFullOnVertices_collageInl (collageMap i z r)
    (isFullOnVertices_collageMap z hz r) (collageInl i g₁) hl (fun x hx e he he' ↦ ?_) x e he he'
  · obtain ⟨a, ha⟩ | ⟨b, hb⟩ := collage_vertex_cases (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ ε))
    · exact ⟨(collageInl i g₁).app _ a, (congrArg (fun t ↦ t.app (op ⦋0⦌) a) hl).trans ha⟩
    obtain ⟨ε, rfl⟩ := exists_collageInr_of_join ε point (yonedaEquiv.symm b) (by
      rw [yonedaEquiv_symm_comp, hb, Equiv.symm_apply_apply])
    rw [← Category.assoc] at hε ⊢
    exact (mem _).2 (hcl ε ((mem _).1 hε))
  rw [hj]
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := collage_vertex_cases x
  · exact absurd ⟨a, rfl⟩ hx
  have hb : yonedaEquiv.symm b ≫ collageInr i g = _ := yonedaEquiv_symm_comp _ _
  refine (hfree _).isColimitOverCone_collageInl hb e he ?_
  obtain ⟨ε, hε⟩ := exists_collageInr_of_join (⋆[simplicialJoinInr _ _, 𝟙 (Δ[0] : SSet.{u})] ≫ e)
    point (yonedaEquiv.symm b) (by
      rw [reassoc_of% simplicialJoinInl_naturality, he, linkEvaluation_inr, hb])
  rw [← Category.assoc, ← hε, Category.assoc, collageInr_toBase]
  refine hW ε fun hv ↦ he' ?_
  rwa [← mem, Category.assoc, hε, reassoc_of% simplicialJoinInr_naturality, Category.id_comp] at hv

variable {P : Type u} [PartialOrder P] {S S' S'' R R₁ : Set P}

/-- The collage of `i` and the restriction of `g` to the nerve of a subset. -/
abbrev subsetCollage (i : A ⟶ B) (g : nerve P ⟶ B) (S : Set P) : SSet.{u} :=
  collage i (subsetInclusion S ≫ g)

/-- The inclusion of the collage for a subset in the collage for a larger subset. -/
abbrev subsetCollageMap (i : A ⟶ B) (g : nerve P ⟶ B) (h : S ⊆ S') :
    subsetCollage i g S ⟶ subsetCollage i g S' :=
  collageMap i (subsetMap h) (subsetMap_inclusion_assoc h g)

/-- The maps between collages over nerves of subsets are compatible with composition. -/
theorem subsetCollageMap_comp (i : A ⟶ B) (g : nerve P ⟶ B) (h : S ⊆ S') (h' : S' ⊆ S'') :
    subsetCollageMap i g h ≫ subsetCollageMap i g h' = subsetCollageMap i g (h.trans h') := by
  have e := subsetMap_comp h h'
  rw [collageMap_comp _ _ _ _ (by rw [e, subsetMap_inclusion_assoc])]
  congr 1

/-- An object of the nerve belongs to the collage for a subset if and only if its value belongs to
the subset. -/
theorem mem_range_subsetCollageMap_iff {T : SSet.{u}} (i : A ⟶ B) (g : nerve P ⟶ B) (h : S ⊆ S')
    (f : T ⟶ nerve S') (v : T _⦋0⦌) : (f ≫ collageInr i _).app _ v ∈
      Set.range ((subsetCollageMap i g h).app (op ⦋0⦌)) ↔ (posetNerveEval f v).1 ∈ S :=
  (collageInr_mem_range_collageMap_iff _ _ _).trans (mem_range_subsetMap_iff h f v)

section Slices

variable {g : nerve P ⟶ B} (hS : S ⊆ S') {y : P} (hy : y ∈ S')
  {σ : (Δ[0] : SSet.{u}) ⟶ subsetCollage i g S'}
  (hσ : constant Δ[0] (⟨y, hy⟩ : S') ≫ collageInr i _ = σ) {T : SSet.{u}}

include hσ

/-- A map to the slice from a family of elements below `y`. -/
private theorem exists_link (z : T ⟶ nerve S) (hz : ∀ v, (posetNerveEval z v).1 ≤ y) :
    ∃ t : T ⟶ relativeLink (subsetCollageMap i g hS) σ,
      t ≫ linkProjection (subsetCollageMap i g hS) σ = z ≫ collageInr i _ := by
  obtain ⟨v, hv, hv'⟩ := exists_join_hom (z ≫ subsetMap hS) (constant Δ[0] (⟨y, hy⟩ : S'))
    (fun a b ↦ by rw [posetNerveEval_subsetMap, posetNerveEval_constant]; exact hz a)
  exact ⟨linkLift (v ≫ collageInr i _) (z ≫ collageInr i _)
    (by rw [← Category.assoc, hv, Category.assoc, Category.assoc, collageInr_map])
    (by rw [← Category.assoc, hv', hσ]), linkLift_projection _ _ _ _⟩

/-- The value of a map to the slice as a map to the collage. -/
private theorem exists_evaluation (t : T ⟶ relativeLink (subsetCollageMap i g hS) σ)
    (z : T ⟶ nerve S) (hz : t ≫ linkProjection (subsetCollageMap i g hS) σ = z ≫ collageInr i _)
    (x : T _⦋0⦌) : ∃ v : simplicialJoin T Δ[0] ⟶ nerve S',
      ⋆[t, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation (subsetCollageMap i g hS) σ =
        v ≫ collageInr i _ ∧ simplicialJoinInl _ _ ≫ v = z ≫ subsetMap hS ∧
          simplicialJoinInr _ _ ≫ v = constant Δ[0] (⟨y, hy⟩ : S') := by
  have h₀ : simplicialJoinInl T Δ[0] ≫ ⋆[t, 𝟙 (Δ[0] : SSet.{u})] ≫
      linkEvaluation (subsetCollageMap i g hS) σ = (z ≫ subsetMap hS) ≫ collageInr i _ := by
    rw [reassoc_of% simplicialJoinInl_naturality, linkEvaluation_inl, reassoc_of% hz,
      collageInr_map, Category.assoc]
  obtain ⟨v, hv⟩ := exists_collageInr_of_join _ x _ h₀
  refine ⟨v, hv.symm, ?_, ?_⟩
  · rw [← cancel_mono (collageInr i _), Category.assoc, hv, h₀]
  · rw [← cancel_mono (collageInr i _), Category.assoc, hv, hσ,
      reassoc_of% simplicialJoinInr_naturality, linkEvaluation_inr, Category.id_comp]

/-- The elements given by a map to the slice are below `y`. -/
private theorem posetNerveEval_le_of_link (t : T ⟶ relativeLink (subsetCollageMap i g hS) σ)
    (z : T ⟶ nerve S) (hz : t ≫ linkProjection (subsetCollageMap i g hS) σ = z ≫ collageInr i _)
    (x : T _⦋0⦌) : (posetNerveEval z x).1 ≤ y := by
  obtain ⟨v, -, h₀, h₁⟩ := exists_evaluation hS hy hσ t z hz x
  have := posetNerveEval_le_of_join v x point
  rw [h₀, h₁, posetNerveEval_subsetMap, posetNerveEval_constant] at this
  exact this

/-- A map to the slice is determined by a family of elements. -/
private theorem link_hom_ext_of_projection
    {t t' : T ⟶ relativeLink (subsetCollageMap i g hS) σ} (z : T ⟶ nerve S)
    (hz : t ≫ linkProjection (subsetCollageMap i g hS) σ = z ≫ collageInr i _)
    (hz' : t' ≫ linkProjection (subsetCollageMap i g hS) σ = z ≫ collageInr i _) (x : T _⦋0⦌) :
    t = t' := by
  obtain ⟨v, hv, h₀, h₁⟩ := exists_evaluation hS hy hσ t z hz x
  obtain ⟨v', hv', h₀', h₁'⟩ := exists_evaluation hS hy hσ t' z hz' x
  refine link_hom_ext (hz.trans hz'.symm) ?_
  rw [hv, hv', nerve_poset_join_hom_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm)]

end Slices

private theorem const_eq {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = yonedaEquiv.symm x := by
  refine yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  exact SSet.yonedaEquiv_const x

/-- The slice of a subset over an object contains a cofinal subset. -/
private theorem isRightAnodyne_linkPostcomp [A.Quasicategory] [B.Quasicategory] {g : nerve P ⟶ B}
    (hS : S ⊆ S') (hR : R ⊆ S') (hR₁ : R₁ ⊆ R) (hR' : R₁ ⊆ S) (y : P) (hy : y ∈ R)
    (H : ∀ p ∈ S, p ≤ y → p ∉ R₁ → ∃ t ∈ R₁, p ≤ t ∧ t ≤ y ∧ ∀ t' ∈ R₁, p ≤ t' → t' ≤ y → t' = t)
    {σ : (Δ[0] : SSet.{u}) ⟶ subsetCollage i g R}
    {σ' : (Δ[0] : SSet.{u}) ⟶ subsetCollage i g S'}
    (hσ : constant Δ[0] (⟨y, hR hy⟩ : S') ≫ collageInr i _ = σ')
    (w : subsetCollageMap i g hR₁ ≫ subsetCollageMap i g hR =
      subsetCollageMap i g hR' ≫ subsetCollageMap i g hS)
    (hσ' : σ ≫ subsetCollageMap i g hR = σ') :
    IsRightAnodyne (linkPostcomp w hσ') := by
  have := mono_linkPostcomp (subsetCollageMap i g hR) (subsetCollageMap i g hR') w hσ'
  have := quasicategory_relativeLink (subsetCollageMap i g hR₁) σ
  have := quasicategory_relativeLink (subsetCollageMap i g hS) σ'
  have hf := isFullOnVertices_collageMap (i := i) (subsetMap hR) (isFullOnVertices_subsetMap hR)
    (subsetMap_inclusion_assoc hR g)
  refine isRightAnodyne_of_isFullOnVertices _ (isFullOnVertices_linkPostcomp _ hf _
    (isFullOnVertices_collageMap _ (isFullOnVertices_subsetMap hR') _) w hσ') fun x hx T ↦ ?_
  have hx' (a : (Δ[0] : SSet.{u}) ⟶ subsetCollage i g R₁) :
      a ≫ subsetCollageMap i g hR' ≠ yonedaEquiv.symm x ≫ linkProjection _ σ' := by
    intro ha
    obtain ⟨s, hs⟩ := exists_lift_linkPostcomp _ hf _ w hσ' (yonedaEquiv.symm x) a ha
    exact hx ⟨yonedaEquiv s, (yonedaEquiv_comp _ _).symm.trans
      (by rw [hs, Equiv.apply_symm_apply])⟩
  obtain ⟨p, hp⟩ : ∃ p : S, yonedaEquiv.symm x ≫ linkProjection (subsetCollageMap i g hS) σ' =
      constant Δ[0] p ≫ collageInr i _ := by
    obtain ⟨b, hb⟩ | ⟨b, hb⟩ :=
      collage_vertex_cases ((linkProjection (subsetCollageMap i g hS) σ').app _ x)
    · refine absurd ?_ (hx' (yonedaEquiv.symm b ≫ collageInl i _))
      rw [Category.assoc, collageInl_map, yonedaEquiv_symm_comp, hb, yonedaEquiv_symm_comp]
    · exact ⟨b.obj 0, by
        rw [yonedaEquiv_symm_comp, ← hb, ← yonedaEquiv_symm_comp, yonedaEquiv_symm_eq_constant]⟩
  have hpy : p.1 ≤ y := by
    have := posetNerveEval_le_of_link hS (hR hy) hσ _ _ hp point
    rwa [posetNerveEval_constant] at this
  have hpR : p.1 ∉ R₁ := fun h ↦ hx' (constant Δ[0] ⟨p.1, h⟩ ≫ collageInr i _) (by
    rw [hp, Category.assoc, collageInr_map, constant_subsetMap_assoc])
  obtain ⟨t, htR, hpt, hty, ht⟩ := H p.1 p.2 hpy hpR
  obtain ⟨z, hz₀, hz₁⟩ := exists_join_hom (constant (Δ[0] : SSet.{u}) p)
    (constant T (⟨t, hR' htR⟩ : S)) (fun a b ↦ by
      rwa [posetNerveEval_constant, posetNerveEval_constant])
  obtain ⟨v, hv⟩ := exists_link hS (hR hy) hσ z fun a ↦ by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := simplicialJoin_vertex_mem_range _ _ a
    · rw [← posetNerveEval_comp, hz₀, posetNerveEval_constant]
      exact hpy
    · rw [← posetNerveEval_comp, hz₁, posetNerveEval_constant]
      exact hty
  refine ⟨v, ⟨?_, ?_⟩, fun v' h₀ ⟨t', h₁⟩ ↦ ?_⟩
  · rw [const_eq]
    refine link_hom_ext_of_projection hS (hR hy) hσ (constant Δ[0] p) ?_ hp point
    rw [Category.assoc, hv, ← Category.assoc, hz₀]
  · refine exists_lift_linkPostcomp _ hf _ w hσ' _ (constant T ⟨t, htR⟩ ≫ collageInr i _) ?_
    rw [Category.assoc, collageInr_map, Category.assoc, hv, constant_subsetMap_assoc, ← hz₁,
      Category.assoc]
  · have e₀ : simplicialJoinInl _ _ ≫ v' ≫ linkProjection (subsetCollageMap i g hS) σ' =
        constant Δ[0] p ≫ collageInr i _ := by rw [← Category.assoc, h₀, const_eq, hp]
    obtain ⟨z', hz'⟩ := exists_collageInr_of_join _ point _ e₀
    have hz₀' : simplicialJoinInl _ _ ≫ z' = constant Δ[0] p := by
      rw [← cancel_mono (collageInr i _), Category.assoc, hz', e₀]
    suffices z' = z from
      link_hom_ext_of_projection hS (hR hy) hσ z (by rw [← hz', this]) hv
        ((simplicialJoinInl _ _).app _ point)
    refine nerve_poset_join_hom_ext (hz₀'.trans hz₀.symm) (hom_ext_of_posetNerveEval fun a ↦ ?_)
    rw [hz₁, posetNerveEval_constant]
    have hle := posetNerveEval_le_of_join z' point a
    have hle' := posetNerveEval_le_of_link hS (hR hy) hσ _ _ hz'.symm
      ((simplicialJoinInr _ _).app _ a)
    rw [hz₀', posetNerveEval_constant] at hle
    rw [← posetNerveEval_comp] at hle'
    refine Subtype.ext (ht _ ?_ hle hle')
    have e₁ : (simplicialJoinInr _ _ ≫ z') ≫ collageInr i _ =
        (t' ≫ linkProjection (subsetCollageMap i g hR₁) σ) ≫ subsetCollageMap i g hR' := by
      rw [Category.assoc, Category.assoc, hz', ← reassoc_of% h₁, linkPostcomp_projection]
    rw [← mem_range_subsetCollageMap_iff i g hR', e₁]
    exact ⟨_, rfl⟩

private theorem exists_eq_constant (f : (Δ[0] : SSet.{u}) ⟶ nerve S) : ∃ p, f = constant _ p :=
  ⟨_, (Equiv.symm_apply_apply _ _).symm.trans (yonedaEquiv_symm_eq_constant (SSet.yonedaEquiv f))⟩

/-- An arrow which starts at a maximal element is constant. -/
private theorem inr_eq_constant {y₀ : S} (hmax : ∀ z, y₀ ≤ z → z = y₀)
    {z : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve S}
    (hz : simplicialJoinInl _ _ ≫ z = constant _ y₀) :
    simplicialJoinInr _ _ ≫ z = constant _ y₀ := by
  refine hom_ext_of_posetNerveEval fun v ↦ ?_
  have := posetNerveEval_le_of_join z point v
  rw [hz, posetNerveEval_constant] at this
  rw [posetNerveEval_constant, hmax _ this]

/-- Let `y` be a maximal element of `S'` which does not belong to `S`. Assume that each element of
`S` below `y` and outside of `R₁` lies below exactly one element of `R₁` below `y`, and that `h` is
free at all elements of `R₁` and at `y`. Then `h` is given at `y` by a colimit over the slice of the
collage for `S`. -/
private theorem isColimitOverCone_subsetCollageMap [A.Quasicategory] [B.Quasicategory]
    [O.Quasicategory] (hq : categoricalFibrations q) (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j)
    (g : nerve P ⟶ B) (hS : S ⊆ S') (hR' : R₁ ⊆ S) (y : P) (hy : y ∈ S') (hyS : y ∉ S)
    (hmax : ∀ z ∈ S', y ≤ z → z = y)
    (H : ∀ p ∈ S, p ≤ y → p ∉ R₁ → ∃ t ∈ R₁, p ≤ t ∧ t ≤ y ∧ ∀ t' ∈ R₁, p ≤ t' → t' ≤ y → t' = t)
    (hfree : ∀ r ∈ insert y R₁, IsFreeAt q j i h W (constant Δ[0] r ≫ g))
    (hW : ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve ↥(insert y R₁),
      simplicialJoinInr _ _ ≫ ε = constant _ ⟨y, Set.mem_insert _ _⟩ →
        W (ε ≫ subsetInclusion _ ≫ g))
    {σ : (Δ[0] : SSet.{u}) ⟶ subsetCollage i g S'}
    (hσ : constant Δ[0] (⟨y, hy⟩ : S') ≫ collageInr i _ = σ)
    (e : simplicialJoin (simplicialJoin (relativeLink (subsetCollageMap i g hS) σ) Δ[0])
      (Δ[0] : SSet.{u}) ⟶ subsetCollage i g S')
    (he : simplicialJoinInl _ _ ≫ e = linkEvaluation (subsetCollageMap i g hS) σ) :
    IsColimitOverCone q (linkEvaluation (subsetCollageMap i g hS) σ ≫
      collageMap i (subsetInclusion S' ≫ g) (Category.comp_id _) ≫ h)
      (e ≫ collageToBase i _ ≫ j) := by
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  let y₀ : ↥(insert y R₁) := ⟨y, Set.mem_insert _ _⟩
  have hR : insert y R₁ ⊆ S' := Set.insert_subset hy (hR'.trans hS)
  have hR₁ : R₁ ⊆ insert y R₁ := Set.subset_insert _ _
  let x := SSet.yonedaEquiv (constant (Δ[0] : SSet.{u}) y₀ ≫ collageInr i (subsetInclusion _ ≫ g))
  have hx : yonedaEquiv.symm x = constant Δ[0] y₀ ≫ collageInr i _ := Equiv.symm_apply_apply _ _
  have hxσ : yonedaEquiv.symm x ≫ subsetCollageMap i g hR = σ := by
    rw [hx, ← hσ, Category.assoc, collageInr_map, constant_subsetMap_assoc]
  have w : subsetCollageMap i g hR₁ ≫ subsetCollageMap i g hR =
      subsetCollageMap i g hR' ≫ subsetCollageMap i g hS := by
    rw [subsetCollageMap_comp, subsetCollageMap_comp]
  have hm := isRightAnodyne_linkPostcomp hS hR hR₁ hR' y (Set.mem_insert _ _) H hσ w hxσ
  have := mono_linkPostcomp (subsetCollageMap i g hR) (subsetCollageMap i g hR') w hxσ
  refine isColimitOverCone_of_isRightAnodyne hm ?_
  set m := linkPostcomp w hxσ
  have hme : ⋆[m, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation (subsetCollageMap i g hS) σ =
      linkEvaluation (subsetCollageMap i g hR₁) (yonedaEquiv.symm x) ≫ subsetCollageMap i g hR :=
    linkPostcomp_evaluation _ _
  obtain ⟨f, hf⟩ : ∃ f, ⋆[⋆[m, 𝟙 (Δ[0] : SSet.{u})], 𝟙 (Δ[0] : SSet.{u})] ≫ e = f := ⟨_, rfl⟩
  have f₀ : simplicialJoinInl _ _ ≫ f = linkEvaluation (subsetCollageMap i g hR₁)
      (yonedaEquiv.symm x) ≫ subsetCollageMap i g hR := by
    rw [← hf, reassoc_of% simplicialJoinInl_naturality, he, hme]
  have f₁ : simplicialJoinInr _ _ ≫ f =
      (constant Δ[0] y₀ ≫ collageInr i _) ≫ subsetCollageMap i g hR := by
    have hf' : simplicialJoinInl _ _ ≫ ⋆[simplicialJoinInr _ _, 𝟙 (Δ[0] : SSet.{u})] ≫ f =
        constant Δ[0] (⟨y, hy⟩ : S') ≫ collageInr i _ := by
      rw [reassoc_of% simplicialJoinInl_naturality, f₀, reassoc_of% linkEvaluation_inr, hxσ, hσ]
    obtain ⟨z, hz⟩ := exists_collageInr_of_join _ point _ hf'
    have hz₀ : simplicialJoinInl _ _ ≫ z = constant Δ[0] (⟨y, hy⟩ : S') := by
      rw [← cancel_mono (collageInr i _), Category.assoc, hz, hf']
    have hz₁ := inr_eq_constant (y₀ := ⟨y, hy⟩) (fun z hz ↦ Subtype.ext (hmax _ z.2 hz)) hz₀
    rw [← hx, hxσ, ← hσ, ← hz₁, Category.assoc, hz, reassoc_of% simplicialJoinInr_naturality,
      Category.id_comp]
  obtain ⟨e', he'⟩ := exists_lift_of_isFullOnVertices (isFullOnVertices_collageMap (i := i) _
    (isFullOnVertices_subsetMap hR) (subsetMap_inclusion_assoc hR g)) f (fun v ↦ by
      obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := simplicialJoin_vertex_mem_range _ _ v
      · exact ⟨_, (congrArg (fun t ↦ t.app (op ⦋0⦌) v) f₀).symm⟩
      · exact ⟨_, (congrArg (fun t ↦ t.app (op ⦋0⦌) v) f₁).symm⟩)
  have hmem (f : (Δ[0] : SSet.{u}) ⟶ nerve ↥(insert y R₁)) :
      SSet.yonedaEquiv f ∈ Set.range ((subsetMap hR₁).app (op ⦋0⦌)) ↔ f ≠ constant _ y₀ := by
    have h := mem_range_subsetMap_iff hR₁ f point
    rw [← SSet.yonedaEquiv_comp, Category.id_comp] at h
    obtain ⟨p, rfl⟩ := exists_eq_constant f
    rw [h, posetNerveEval_constant]
    refine ⟨fun hp e ↦ hyS (hR' ?_), fun hp ↦
      p.2.resolve_left fun e ↦ hp (congrArg (constant _) (Subtype.ext e))⟩
    have e' := congrArg (fun f ↦ posetNerveEval f point) e
    simp only [posetNerveEval_constant] at e'
    rwa [e'] at hp
  have key := isColimitOverCone_collageMap_of_isFreeAt (W := W) hq hh (g := subsetInclusion _ ≫ g)
    (fun z ↦ ?_) (subsetMap hR₁) (isFullOnVertices_subsetMap hR₁) (subsetMap_inclusion_assoc hR₁ g)
    (fun ε hε ↦ ?_) (fun ε hε ↦ hW ε (by rwa [hmem, not_not] at hε)) x e' ?_ ?_
  · have c₁ : ⋆[m, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation (subsetCollageMap i g hS) σ ≫
        collageMap i (subsetInclusion S' ≫ g) (Category.comp_id _) ≫ h =
        linkEvaluation (subsetCollageMap i g hR₁) (yonedaEquiv.symm x) ≫
          collageMap i (subsetInclusion _ ≫ g) (Category.comp_id _) ≫ h := by
      rw [reassoc_of% hme, collageMap_comp_assoc _ _ _ _ (by
        rw [Category.comp_id, subsetMap_inclusion_assoc])]
      congr 3
      exact subsetMap_inclusion_assoc hR g
    have c₂ : ⋆[⋆[m, 𝟙 (Δ[0] : SSet.{u})], 𝟙 (Δ[0] : SSet.{u})] ≫ e ≫ collageToBase i _ ≫ j =
        e' ≫ collageToBase i _ ≫ j := by
      rw [reassoc_of% hf, ← he', Category.assoc, collageMap_toBase_assoc]
    rw [c₁, c₂]
    exact key
  · obtain ⟨p, rfl⟩ := exists_eq_constant z
    rw [← Category.assoc]
    convert hfree _ p.2 using 2
    exact hom_ext_of_posetNerveEval fun v ↦ by rw [posetNerveEval_subsetInclusion,
      posetNerveEval_constant, posetNerveEval_constant]
  · rw [hmem] at hε ⊢
    exact fun h ↦ hε (inr_eq_constant (fun z hz ↦ Subtype.ext (hmax _ (hR z.2) hz)) h)
  · rw [← cancel_mono (subsetCollageMap i g hR), Category.assoc, he', f₀]
  · have e₁ : simplicialJoinInr _ _ ≫ e' = constant Δ[0] y₀ ≫ collageInr i _ := by
      rw [← cancel_mono (subsetCollageMap i g hR), Category.assoc, he', f₁]
    have h := mem_range_subsetCollageMap_iff i g hR₁ (constant Δ[0] y₀) point
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, posetNerveEval_constant] at h
    rw [e₁, h]
    exact fun h ↦ hyS (hR' h)

/-- Let `S'` be obtained from `S` by adding maximal elements. Assume that for each new element `y`
there is a subset `R₁` of `S` such that each element of `S` below `y` and outside of `R₁` lies below
exactly one element of `R₁` below `y`, and that `h` is free at the elements of `R₁` and at `y`. Then
the restriction of maps out of `h` from `S'` to `S` is a trivial Kan fibration. -/
theorem trivialKanFibrations_liftHomMap_subsetCollageMap [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] [O.Quasicategory] (hq : categoricalFibrations q)
    (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j) (g : nerve P ⟶ B) (hS : S ⊆ S')
    (H : ∀ y ∈ S', y ∉ S → (∀ z ∈ S', y ≤ z → z = y) ∧ ∃ R₁ ⊆ S,
      (∀ p ∈ S, p ≤ y → p ∉ R₁ → ∃ t ∈ R₁, p ≤ t ∧ t ≤ y ∧ ∀ t' ∈ R₁, p ≤ t' → t' ≤ y → t' = t) ∧
      (∀ r ∈ insert y R₁, IsFreeAt q j i h W (constant Δ[0] r ≫ g)) ∧
      ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve ↥(insert y R₁),
        simplicialJoinInr _ _ ≫ ε = constant _ ⟨y, Set.mem_insert _ _⟩ →
          W (ε ≫ subsetInclusion _ ≫ g))
    {h' k : subsetCollage i g S' ⟶ C}
    (hh' : collageMap i (subsetInclusion S' ≫ g) (Category.comp_id _) ≫ h = h')
    (w : h' ≫ q = k ≫ q) {y' : subsetCollage i g S ⟶ subsetCollage i g S'}
    (hy : subsetCollageMap i g hS ≫ 𝟙 _ = y') :
    trivialKanFibrations (liftHomMap w (subsetCollageMap i g hS) hy) := by
  refine trivialKanFibrations_liftHomMap_of_isColimitOverCone hq w _
    (isFullOnVertices_collageMap _ (isFullOnVertices_subsetMap hS) _) (fun x hx e he ↦ ?_) hy
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := collage_vertex_cases x
  · exact absurd ⟨(collageInl i _).app _ b, congrArg (fun t ↦ t.app (op ⦋0⦌) b)
      (collageInl_map (i := i) _ (subsetMap_inclusion_assoc hS g))⟩ hx
  have hb : constant Δ[0] (b.obj 0 : S') ≫ collageInr i _ =
      yonedaEquiv.symm ((collageInr i (subsetInclusion S' ≫ g)).app _ b) := by
    rw [← yonedaEquiv_symm_eq_constant, yonedaEquiv_symm_comp]
  have hbS : (b.obj 0 : S').1 ∉ S := by
    have h := mem_range_subsetCollageMap_iff i g hS (𝟙 _) b
    rw [Category.id_comp, posetNerveEval_id] at h
    exact fun hbS ↦ hx (h.2 hbS)
  obtain ⟨hmax, R₁, hR₁, hR₂, hfree, hW⟩ := H _ (b.obj 0 : S').2 hbS
  have key := isColimitOverCone_subsetCollageMap hq hh g hS hR₁ _ (b.obj 0 : S').2 hbS hmax hR₂
    hfree hW hb e he
  subst hh'
  rw [Category.assoc, hh, collageMap_toBase_assoc]
  exact key

end

end HigherAlgebra.Quasicategory
