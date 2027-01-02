module

public import HigherAlgebra.Quasicategories.Collage
public import HigherAlgebra.Quasicategories.RelativeLinks
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Full subcategories and slices of a collage

Let `i : A ⟶ B` and `g : Z ⟶ B` be maps. Then `A` and each full subcategory of `Z` give full
subcategories of the collage of `i` and `g`. The relative slice of `A` over an object `z` of `Z` is
the relative slice of `i` over the image of `z` in `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (stdSimplex_hom_ext_on_vertices)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B Z Z' S T : SSet.{u}} (i : A ⟶ B) (g : Z ⟶ B)

/-- The inclusion of `A` into the collage is a monomorphism. -/
instance mono_collageInl : Mono (collageInl i g) := by
  have := mono_joinInl A Z
  have h := collageInl_toJoin i g
  exact mono_of_mono_fac h

/-- The inclusion of `Z` into the collage is a monomorphism. -/
instance mono_collageInr : Mono (collageInr i g) := by
  have := mono_joinInr A Z
  have h := collageInr_toJoin i g
  exact mono_of_mono_fac h

/-- The map between collages given by a monomorphism is a monomorphism. -/
instance mono_collageMap {g' : Z' ⟶ B} (z : Z' ⟶ Z) [Mono z] (h : z ≫ g = g') :
    Mono (collageMap i z h) := by
  have : Mono ⋆[𝟙 A, z] :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono (𝟙 A) z
  exact (isPullback_collageMap z h).mono_fst_of_mono

variable {i g}

/-- A map to the collage over the first end of the interval is a map to the first simplicial set. -/
theorem exists_collageInl (f : T ⟶ collage i g)
    (h : (f ≫ collageToJoin i g) ≫ joinColor A Z = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ a, a ≫ collageInl i g = f := by
  obtain ⟨a, ha⟩ := exists_of_color_zero _ h
  refine ⟨a, ?_⟩
  ext1
  · rw [Category.assoc, collageInl_toJoin, ha]
  · have := mono_joinInl B B
    have e := (isCollagePair_collage i g).comp f
    have e' := lift_joinCylinder_zero (𝟙 T) (f ≫ collageToBase i g) _
      ((Category.id_comp _).trans h)
    rw [Category.id_comp, Category.id_comp] at e'
    rw [Category.assoc, collageInl_toBase, ← cancel_mono (simplicialJoinInl B B), ← e']
    refine Eq.symm (Eq.trans e ?_)
    rw [← ha, Category.assoc, simplicialJoinInl_naturality, Category.assoc]

/-- A map to the collage over the second end of the interval is a map to the second simplicial
set. -/
theorem exists_collageInr (f : T ⟶ collage i g)
    (h : (f ≫ collageToJoin i g) ≫ joinColor A Z = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ z, z ≫ collageInr i g = f := by
  obtain ⟨a, ha⟩ := exists_of_color_one _ h
  refine ⟨a, ?_⟩
  ext1
  · rw [Category.assoc, collageInr_toJoin, ha]
  · have := mono_joinInr B B
    have e := (isCollagePair_collage i g).comp f
    have e' := lift_joinCylinder_one (𝟙 T) (f ≫ collageToBase i g) _
      ((Category.id_comp _).trans h)
    rw [Category.id_comp, Category.id_comp] at e'
    rw [Category.assoc, collageInr_toBase, ← cancel_mono (simplicialJoinInr B B), ← e']
    refine Eq.symm (Eq.trans e ?_)
    rw [← ha, Category.assoc, simplicialJoinInr_naturality, Category.assoc]

/-- Each object of the collage is an object of one of the two simplicial sets. -/
theorem collage_vertex_cases (x : (collage i g) _⦋0⦌) :
    (∃ a, (collageInl i g).app _ a = x) ∨ ∃ z, (collageInr i g).app _ z = x := by
  obtain h | h := interval_point_cases ((yonedaEquiv.symm x ≫ collageToJoin i g) ≫ joinColor A Z)
  · obtain ⟨a, ha⟩ := exists_collageInl _ h
    exact Or.inl ⟨yonedaEquiv a, (yonedaEquiv_comp _ _).symm.trans
      (by rw [ha, Equiv.apply_symm_apply])⟩
  · obtain ⟨a, ha⟩ := exists_collageInr _ h
    exact Or.inr ⟨yonedaEquiv a, (yonedaEquiv_comp _ _).symm.trans
      (by rw [ha, Equiv.apply_symm_apply])⟩

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  rw [SSet.const_app]
  simp

/-- The color of an object of the first simplicial set. -/
theorem collageInl_color_app (a : A _⦋0⦌) :
    (collageToJoin i g ≫ joinColor A Z).app _ ((collageInl i g).app _ a) =
      stdSimplex.obj₀Equiv.symm 0 := by
  have : collageInl i g ≫ collageToJoin i g ≫ joinColor A Z =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by rw [collageInl_toJoin_assoc, inl_color]
  exact (congrArg (fun t ↦ t.app (op ⦋0⦌) a) this).trans (const_app_zero _ _)

/-- The color of an object of the second simplicial set. -/
theorem collageInr_color_app (z : Z _⦋0⦌) :
    (collageToJoin i g ≫ joinColor A Z).app _ ((collageInr i g).app _ z) =
      stdSimplex.obj₀Equiv.symm 1 := by
  have : collageInr i g ≫ collageToJoin i g ≫ joinColor A Z =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by rw [collageInr_toJoin_assoc, inr_color]
  exact (congrArg (fun t ↦ t.app (op ⦋0⦌) z) this).trans (const_app_zero _ _)

/-- The objects of the first simplicial set are not objects of the second one. -/
theorem collageInl_app_ne (a : A _⦋0⦌) (z : Z _⦋0⦌) :
    (collageInl i g).app _ a ≠ (collageInr i g).app _ z := by
  intro h
  have := (collageInl_color_app (i := i) (g := g) a).symm.trans
    ((congrArg _ h).trans (collageInr_color_app z))
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

private theorem interval_join_eq_one {X Y : SSet.{u}} (c : simplicialJoin X Y ⟶ Δ[1])
    (x : X _⦋0⦌) (h : simplicialJoinInl X Y ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    c = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine stdSimplex_hom_ext_on_vertices fun v ↦ ?_
  rw [const_app_zero]
  have hx (x : X _⦋0⦌) : c.app _ ((simplicialJoinInl X Y).app _ x) =
      stdSimplex.obj₀Equiv.symm 1 :=
    (congrArg (fun t ↦ t.app (op ⦋0⦌) x) h).trans (const_app_zero _ _)
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := simplicialJoin_vertex_mem_range _ _ v
  · exact hx x
  · have key := (nervePosetJoinHomEquiv X Y _ (c ≫ (stdSimplex.isoNerve.{u} 1).hom)).2 x y
    have key' : (c.app _ ((simplicialJoinInl X Y).app _ x)) 0 ≤
        (c.app _ ((simplicialJoinInr X Y).app _ y)) 0 := key
    rw [hx] at key'
    refine stdSimplex.obj₀Equiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact le_antisymm (Fin.le_last _) key'

/-- A map from a join to the collage comes from the second simplicial set if the first factor is not
empty and comes from the second simplicial set. -/
theorem exists_collageInr_of_join {X Y : SSet.{u}} (f : simplicialJoin X Y ⟶ collage i g)
    (x : X _⦋0⦌) (z : X ⟶ Z) (h : simplicialJoinInl X Y ≫ f = z ≫ collageInr i g) :
    ∃ z', z' ≫ collageInr i g = f :=
  exists_collageInr f (interval_join_eq_one _ x (by
    rw [Category.assoc, reassoc_of% h, collageInr_toJoin_assoc, inr_color, SSet.comp_const]))

/-- A map to the collage whose objects lie in the first simplicial set is a map to this
simplicial set. -/
theorem exists_collageInl_of_vertices (f : T ⟶ collage i g)
    (h : ∀ v : T _⦋0⦌, f.app _ v ∈ Set.range ((collageInl i g).app (op ⦋0⦌))) :
    ∃ a, a ≫ collageInl i g = f := by
  refine exists_collageInl f (stdSimplex_hom_ext_on_vertices fun v ↦ ?_)
  obtain ⟨a, ha⟩ := h v
  refine (?_ : _ = _).trans ((collageInl_color_app (i := i) (g := g) a).trans
    (const_app_zero _ v).symm)
  rw [ha]
  rfl

/-- The first simplicial set is a full subcategory of the collage. -/
theorem isFullOnVertices_collageInl : IsFullOnVertices (collageInl i g) :=
  isFullOnVertices_of_exists_lift fun _ s hs ↦ exists_collageInl_of_vertices s hs

/-- The second simplicial set is a full subcategory of the collage. -/
theorem isFullOnVertices_collageInr : IsFullOnVertices (collageInr i g) :=
  isFullOnVertices_of_exists_lift fun _ s hs ↦ by
    refine exists_collageInr s (stdSimplex_hom_ext_on_vertices fun v ↦ ?_)
    obtain ⟨z, hz⟩ := hs v
    refine (?_ : _ = _).trans ((collageInr_color_app (i := i) (g := g) z).trans
      (const_app_zero _ v).symm)
    rw [hz]
    rfl

/-- An isomorphism gives an isomorphism of collages. -/
theorem isIso_collageMap {g' : Z' ⟶ B} (z : Z' ⟶ Z) [IsIso z] (h : z ≫ g = g') :
    IsIso (collageMap i z h) := by
  have : IsIso ⋆[𝟙 A, z] := by
    have hz : IsIso (𝟙 A ×ₘ z) := ⟨𝟙 A ×ₘ inv z, by simp, by simp⟩
    infer_instance
  exact (isPullback_collageMap z h).isIso_fst_of_isIso

/-- The maps between collages are compatible with composition. -/
@[reassoc]
theorem collageMap_comp {Z'' : SSet.{u}} {g' : Z' ⟶ B} {g'' : Z'' ⟶ B} (z : Z' ⟶ Z) (z' : Z'' ⟶ Z')
    (h : z ≫ g = g') (h' : z' ≫ g' = g'') (h'' : (z' ≫ z) ≫ g = g'') :
    collageMap i z' h' ≫ collageMap i z h = collageMap i (z' ≫ z) h'' := by
  ext1
  · rw [Category.assoc, collageMap_toJoin, collageMap_toJoin_assoc, collageMap_toJoin,
      ← Functor.map_comp, prod_comp, Category.id_comp]
  · rw [Category.assoc, collageMap_toBase, collageMap_toBase, collageMap_toBase]

/-- An object of the second simplicial set belongs to the smaller collage if and only if it belongs
to the smaller simplicial set. -/
theorem collageInr_mem_range_collageMap_iff {g' : Z' ⟶ B} (z : Z' ⟶ Z) (h : z ≫ g = g')
    (b : Z _⦋0⦌) : (collageInr i g).app _ b ∈ Set.range ((collageMap i z h).app (op ⦋0⦌)) ↔
      b ∈ Set.range (z.app (op ⦋0⦌)) := by
  have hr (b' : Z' _⦋0⦌) := congrArg (fun t ↦ t.app (op ⦋0⦌) b') (collageInr_map (i := i) z h)
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨b', hb'⟩ ↦ ⟨_, (hr b').trans (congrArg _ hb')⟩⟩
  obtain ⟨a, rfl⟩ | ⟨b', rfl⟩ := collage_vertex_cases x
  · have e := congrArg (fun t ↦ t.app (op ⦋0⦌) a) (collageInl_map (i := i) z h)
    exact absurd (e.symm.trans hx) (collageInl_app_ne _ _)
  · exact ⟨b', injective_of_mono ((collageInr i g).app _) ((hr b').symm.trans hx)⟩

/-- A full subcategory of the second simplicial set gives a full subcategory of the collage. -/
theorem isFullOnVertices_collageMap {g' : Z' ⟶ B} (z : Z' ⟶ Z) [Mono z] (hz : IsFullOnVertices z)
    (h : z ≫ g = g') : IsFullOnVertices (collageMap i z h) := by
  refine isFullOnVertices_of_exists_lift fun n s hs ↦ ?_
  obtain ⟨t, ht⟩ := exists_lift_join (X := A) z (s ≫ collageToJoin i g) fun m a y hy ↦
    exists_lift_of_isFullOnVertices hz y fun v ↦ by
      obtain ⟨y', hy'⟩ := exists_collageInr (a ≫ s) (by
        rw [Category.assoc a, hy, Category.assoc, inr_color, SSet.comp_const])
      have e : y' = y := by
        have := mono_joinInr A Z
        rw [← cancel_mono (simplicialJoinInr A Z), ← hy, ← collageInr_toJoin i g,
          reassoc_of% hy']
      subst e
      rw [← collageInr_mem_range_collageMap_iff (i := i) z h]
      exact (congrArg (fun t ↦ t.app (op ⦋0⦌) v) hy').symm ▸ hs (a.app _ v)
  exact ⟨(isPullback_collageMap z h).lift s t ht.symm, (isPullback_collageMap z h).lift_fst _ _ _⟩

/-- The relative slice of the first simplicial set over a diagram in the second one is the relative
slice over the image of the diagram. -/
theorem isIso_linkPostcomp_collageToBase (σ : S ⟶ Z) {σ' : S ⟶ collage i g}
    (hσ : σ ≫ collageInr i g = σ') {σ'' : S ⟶ B} (hσ' : σ' ≫ collageToBase i g = σ'')
    (w : collageInl i g ≫ collageToBase i g = 𝟙 A ≫ i) :
    IsIso (linkPostcomp w hσ') := by
  let L := relativeLink i σ''
  have hz : simplicialJoinInr L S ≫ linkEvaluation i σ'' = σ ≫ g := by
    rw [linkEvaluation_inr, ← hσ', ← hσ, Category.assoc, collageInr_toBase]
  let v := collageOfJoin (linkEvaluation i σ'') (linkProjection i σ'') σ
    (linkEvaluation_inl _ _) hz
  have h₁ : simplicialJoinInr _ _ ≫ v = σ' := by rw [inr_collageOfJoin, hσ]
  let r : relativeLink i σ'' ⟶ relativeLink (collageInl i g) σ' :=
    linkLift v (linkProjection i σ'') (inl_collageOfJoin _ _ _ _ _) h₁
  have hid {X Y D : SSet.{u}} (e : simplicialJoin X Y ⟶ D) : ⋆[𝟙 X, 𝟙 Y] ≫ e = e := by
    rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨r, link_hom_ext ?_ ?_, link_hom_ext ?_ ?_⟩
  · rw [Category.assoc, linkLift_projection, linkPostcomp_projection, Category.comp_id,
      Category.id_comp]
  · rw [joinMap_comp_id, Category.assoc, linkLift_evaluation, hid]
    refine collage_hom_ext_of_join (linkProjection _ _) σ ?_ ?_ (linkEvaluation_inl _ _)
      ((linkEvaluation_inr _ _).trans hσ.symm) ?_
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, inl_collageOfJoin,
        linkPostcomp_projection_assoc, Category.id_comp]
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, inr_collageOfJoin]
    · rw [Category.assoc, collageOfJoin_toBase, linkPostcomp_evaluation]
  · rw [Category.assoc, linkPostcomp_projection, Category.comp_id, linkLift_projection,
      Category.id_comp]
  · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc,
      collageOfJoin_toBase, hid]

end

end HigherAlgebra.Quasicategory
