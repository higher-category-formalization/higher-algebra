module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
public import HigherToposTheory.Chapter1.FullSimplicialSubcategoryNerve

/-!
# Maps between relative slices

For a map `i : A ⟶ B` and a diagram `σ : S ⟶ B` the relative slice `relativeLink i σ` classifies
joins `T ⋆ S ⟶ B` which extend `σ`, with a lift of the restriction to `T` along `i`. It is called
relative link in the Higher Topos Theory library. We describe its maps, and we compare the relative
slices of two maps `i : A ⟶ B` and `i' : A' ⟶ B'`. If `B` is a full subcategory of `B'` and `A` is
`A'`, then the relative slices agree.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A A' B B' S T : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} {σ : S ⟶ B}

/-- The map to a relative slice given by a join and a lift of its restriction. -/
def linkLift (v : simplicialJoin T S ⟶ B) (a : T ⟶ A) (h₀ : simplicialJoinInl T S ≫ v = a ≫ i)
    (h₁ : simplicialJoinInr T S ≫ v = σ) : T ⟶ relativeLink i σ :=
  pullback.lift ((simplicialOvercategoryHomEquiv σ T).symm ⟨v, h₁⟩) a (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, h₀])

/-- The lift of the map to a relative slice given by a join. -/
@[reassoc (attr := simp)]
theorem linkLift_projection (v : simplicialJoin T S ⟶ B) (a : T ⟶ A)
    (h₀ : simplicialJoinInl T S ≫ v = a ≫ i) (h₁ : simplicialJoinInr T S ≫ v = σ) :
    linkLift v a h₀ h₁ ≫ linkProjection i σ = a :=
  pullback.lift_snd _ _ _

/-- The join of the map to a relative slice given by a join. -/
@[reassoc (attr := simp)]
theorem linkLift_evaluation (v : simplicialJoin T S ⟶ B) (a : T ⟶ A)
    (h₀ : simplicialJoinInl T S ≫ v = a ≫ i) (h₁ : simplicialJoinInr T S ≫ v = σ) :
    ⋆[linkLift v a h₀ h₁, 𝟙 S] ≫ linkEvaluation i σ = v := by
  rw [linkEvaluation_on_probe, linkLift, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The join which belongs to a map to a relative slice, on the first factor. -/
@[reassoc]
theorem inl_map_linkEvaluation (x : T ⟶ relativeLink i σ) :
    simplicialJoinInl T S ≫ ⋆[x, 𝟙 S] ≫ linkEvaluation i σ = x ≫ linkProjection i σ ≫ i := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]

/-- The join which belongs to a map to a relative slice, on the second factor. -/
@[reassoc]
theorem inr_map_linkEvaluation (x : T ⟶ relativeLink i σ) :
    simplicialJoinInr T S ≫ ⋆[x, 𝟙 S] ≫ linkEvaluation i σ = σ := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]

/-- Maps to a relative slice are equal if the joins and the lifts are equal. -/
theorem link_hom_ext {f g : T ⟶ relativeLink i σ}
    (h₀ : f ≫ linkProjection i σ = g ≫ linkProjection i σ)
    (h₁ : ⋆[f, 𝟙 S] ≫ linkEvaluation i σ = ⋆[g, 𝟙 S] ≫ linkEvaluation i σ) : f = g := by
  refine pullback.hom_ext ?_ h₀
  rw [linkEvaluation_on_probe, linkEvaluation_on_probe] at h₁
  exact (simplicialOvercategoryHomEquiv σ T).injective (Subtype.ext h₁)

/-- Joins with a fixed second factor are compatible with composition. -/
theorem joinMap_comp_id {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⋆[f ≫ g, 𝟙 S] = ⋆[f, 𝟙 S] ≫ ⋆[g, 𝟙 S] := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

/-- A commutative square of monomorphisms gives a monomorphism between relative slices. -/
theorem mono_linkPostcomp (f : B ⟶ B') [Mono f] (g : A ⟶ A') [Mono g] (w : i ≫ f = g ≫ i')
    {σ' : S ⟶ B'} (h : σ ≫ f = σ') : Mono (linkPostcomp w h) := by
  refine ⟨fun a b e ↦ link_hom_ext ?_ ?_⟩
  · rw [← cancel_mono g, Category.assoc, Category.assoc, ← linkPostcomp_projection w h,
      reassoc_of% e]
  · rw [← cancel_mono f, Category.assoc, Category.assoc, ← linkPostcomp_evaluation w h,
      ← Category.assoc, ← Category.assoc, ← joinMap_comp_id, ← joinMap_comp_id, e]

/-- A map whose vertices lie in a full subcategory factors through the subcategory. -/
theorem exists_lift_of_isFullOnVertices {f : B ⟶ B'} [Mono f] (hf : IsFullOnVertices f)
    (t : T ⟶ B') (ht : ∀ v : T _⦋0⦌, t.app _ v ∈ Set.range (f.app (op ⦋0⦌))) :
    ∃ s, s ≫ f = t := by
  have h : Subcomplex.range t ≤ Subcomplex.range f := by
    rw [hf]
    exact range_le_fullSubcategory_of_vertices _ t ht
  refine ⟨Subcomplex.lift t h ≫ inv (Subcomplex.toRange f), ?_⟩
  have e : inv (Subcomplex.toRange f) ≫ f = (Subcomplex.range f).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  rw [Category.assoc, e, Subcomplex.lift_ι]

/-- A map is full on vertices if every simplex whose vertices lift has a lift. -/
theorem isFullOnVertices_of_exists_lift {f : B ⟶ B'}
    (h : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ B'),
      (∀ v : (Δ[n] : SSet.{u}) _⦋0⦌, s.app _ v ∈ Set.range (f.app (op ⦋0⦌))) → ∃ t, t ≫ f = s) :
    IsFullOnVertices f := by
  apply IsFullOnVertices.of_le
  rintro ⟨⟨n⟩⟩ x hx
  obtain ⟨t, ht⟩ := h n (yonedaEquiv.symm x) fun v ↦ hx (stdSimplex.objEquiv v)
  exact ⟨yonedaEquiv t, yonedaEquiv.symm.injective (by rw [← yonedaEquiv_symm_comp]; simpa)⟩

/-- Let `f` be the inclusion of a full subcategory which contains the diagram `σ`. A map to the
relative slice of the large simplicial set comes from the small one if its projection does. -/
theorem exists_lift_linkPostcomp (f : B ⟶ B') [Mono f] (hf : IsFullOnVertices f) (g : A ⟶ A')
    (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') (t : T ⟶ relativeLink i' σ')
    (a : T ⟶ A) (ha : a ≫ g = t ≫ linkProjection i' σ') : ∃ s, s ≫ linkPostcomp w h = t := by
  have e₀ : simplicialJoinInl T S ≫ ⋆[t, 𝟙 S] ≫ linkEvaluation i' σ' = (a ≫ i) ≫ f := by
    rw [inl_map_linkEvaluation, ← reassoc_of% ha, Category.assoc, w]
  have e₁ : simplicialJoinInr T S ≫ ⋆[t, 𝟙 S] ≫ linkEvaluation i' σ' = σ ≫ f := by
    rw [inr_map_linkEvaluation, h]
  obtain ⟨v, hv⟩ := exists_lift_of_isFullOnVertices hf (⋆[t, 𝟙 S] ≫ linkEvaluation i' σ')
    fun x ↦ by
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := simplicialJoin_vertex_mem_range _ _ x
      · exact ⟨(a ≫ i).app _ x, (congrArg (fun t ↦ t.app (op ⦋0⦌) x) e₀).symm⟩
      · exact ⟨σ.app _ x, (congrArg (fun t ↦ t.app (op ⦋0⦌) x) e₁).symm⟩
  refine ⟨linkLift v a (by rw [← cancel_mono f, Category.assoc, hv, e₀])
    (by rw [← cancel_mono f, Category.assoc, hv, e₁]), link_hom_ext ?_ ?_⟩
  · rw [Category.assoc, linkPostcomp_projection, linkLift_projection_assoc, ha]
  · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc, hv]

/-- Full subcategories which contain the diagram give a full subcategory of the relative slice. -/
theorem isFullOnVertices_linkPostcomp (f : B ⟶ B') [Mono f] (hf : IsFullOnVertices f) (g : A ⟶ A')
    [Mono g] (hg : IsFullOnVertices g) (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') :
    IsFullOnVertices (linkPostcomp w h) := by
  refine isFullOnVertices_of_exists_lift fun n s hs ↦ ?_
  obtain ⟨a, ha⟩ := exists_lift_of_isFullOnVertices hg (s ≫ linkProjection i' σ') fun v ↦ by
    obtain ⟨x, hx⟩ := hs v
    refine ⟨(linkProjection i σ).app _ x, ?_⟩
    have := congrArg (fun t ↦ t.app (op ⦋0⦌) x) (linkPostcomp_projection w h)
    exact this.symm.trans (congrArg ((linkProjection i' σ').app (op ⦋0⦌)) hx)
  exact exists_lift_linkPostcomp f hf g w h s a ha

/-- The relative slice does not change if the target is replaced by a full subcategory which
contains the source and the diagram. -/
theorem isIso_linkPostcomp (f : B ⟶ B') [Mono f] (hf : IsFullOnVertices f) (g : A ⟶ A') [IsIso g]
    (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') : IsIso (linkPostcomp w h) := by
  have := mono_linkPostcomp f g w h
  obtain ⟨s, hs⟩ := exists_lift_linkPostcomp f hf g w h (𝟙 _) (linkProjection i' σ' ≫ inv g)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp])
  exact ⟨s, by rw [← cancel_mono (linkPostcomp w h), Category.assoc, hs, Category.comp_id,
    Category.id_comp], hs⟩

end

end HigherAlgebra.Quasicategory
