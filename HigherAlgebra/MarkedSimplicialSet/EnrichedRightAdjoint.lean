module

public import HigherAlgebra.MarkedSimplicialSet.TensorStrength
public import HigherAlgebra.MarkedSimplicialSet.TensorEnrichment
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherAlgebra.MarkedSimplicialSet.TensorCotensor

/-!
# Enriching a right adjoint on marked simplicial sets over a base

Given `L ⊣ R` and a simplicial tensor comparison for `L`, transpose a family
`X ⊗ K ⟶ R Y` to a map `L X ⊗ K ⟶ Y`. Starting with `X ⊗ K ⟶ Y`, precompose with
the counit at `X` tensored with `K` and transpose back. This defines the action of
`enrichedRight` on families. The projection and diagonal laws of `TensorStrength`
make it preserve identities and composition.

The comparison from maps `L X ⟶ Y` to maps `X ⟶ R Y` is given by applying the
enriched right adjoint and precomposing with the unit. It is an isomorphism
because it induces the family bijection for every parameter (`comparison_isIso`).
For a transformation `η : 𝟭 _ ⟶ L` compatible with tensors, the right mate of
`η` is simplicially natural (`mate_enriched`).
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open HigherToposTheory (enrichedUnderlying)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.TensorStrength

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {L R : MarkedOver T ⥤ MarkedOver T} (s : TensorStrength L) (adj : L ⊣ R)

private abbrev tensorObj (X : MarkedOver T) (K : SSet.{u}) := ((tensor T).obj X).obj K
private abbrev tensorMap {X Y : MarkedOver T} (f : X ⟶ Y) (K : SSet.{u}) :=
  ((tensor T).map f).app K

variable {K K' : SSet.{u}} {X Y Z : MarkedOver T}

@[reassoc]
private theorem tensorMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (K : SSet.{u}) :
    tensorMap (f ≫ g) K = tensorMap f K ≫ tensorMap g K := by
  simp [tensorMap]

@[reassoc]
private theorem diag_natural (f : X ⟶ Y) (K : SSet.{u}) :
    tensorMap f K ≫ tensorDiag Y K = tensorDiag X K ≫ tensorMap (tensorMap f K) K := by
  apply MarkedOver.hom_ext
  rfl

/-- Adjunction applied to families with an arbitrary parameter. -/
private def transpose (K : SSet.{u}) (X Y : MarkedOver T) :
    (tensorObj X K ⟶ R.obj Y) ≃ (tensorObj (L.obj X) K ⟶ Y) :=
  (adj.homEquiv _ _).symm.trans ((s.e X K).symm.homCongr (Iso.refl Y))

private theorem transpose_apply (f : tensorObj X K ⟶ R.obj Y) :
    s.transpose adj K X Y f = (s.e X K).hom ≫ L.map f ≫ adj.counit.app Y := by
  simp [transpose, Adjunction.homEquiv_counit]

private def mapFamily (a : tensorObj X K ⟶ Y) : tensorObj (R.obj X) K ⟶ R.obj Y :=
  (s.transpose adj K (R.obj X) Y).symm (tensorMap (adj.counit.app X) K ≫ a)

private theorem transpose_mapFamily (a : tensorObj X K ⟶ Y) :
    s.transpose adj K (R.obj X) Y (s.mapFamily adj a) = tensorMap (adj.counit.app X) K ≫ a :=
  Equiv.apply_symm_apply _ _

private theorem transpose_precomp (f : X ⟶ Y) (a : tensorObj Y K ⟶ R.obj Z) :
    s.transpose adj K X Z (tensorMap f K ≫ a) =
      tensorMap (L.map f) K ≫ s.transpose adj K Y Z a := by
  rw [transpose_apply, transpose_apply, L.map_comp, Category.assoc,
    ← Category.assoc, ← s.natural, Category.assoc]

private theorem mapFamily_param (i : K ⟶ K') (a : tensorObj X K' ⟶ Y) :
    ((tensor T).obj (R.obj X)).map i ≫ s.mapFamily adj a =
      s.mapFamily adj (((tensor T).obj X).map i ≫ a) := by
  apply (s.transpose adj _ _ _).injective
  rw [transpose_mapFamily, transpose_apply, L.map_comp, Category.assoc,
    ← Category.assoc, ← s.param, Category.assoc, ← transpose_apply, transpose_mapFamily]
  exact ((tensor T).map (adj.counit.app X)).naturality_assoc i a

private theorem mapFamily_const (f : X ⟶ Y) :
    s.mapFamily adj (tensorFst X K ≫ f) = tensorFst (R.obj X) K ≫ R.map f := by
  apply (s.transpose adj _ _ _).injective
  rw [transpose_mapFamily, transpose_apply, L.map_comp, Category.assoc,
    ← Category.assoc (s.e _ _).hom, s.proj, adj.counit_naturality f]
  exact tensor_map_app_comp_tensorFst_assoc (adj.counit.app X) K f

-- Transpose the composite. Compatibility with the diagonal reduces the claim to
-- naturality of the diagonal for the counit.
private theorem mapFamily_comp (a : tensorObj X K ⟶ Y) (b : tensorObj Y K ⟶ Z) :
    s.mapFamily adj (tensorDiag X K ≫ tensorMap a K ≫ b) =
      tensorDiag (R.obj X) K ≫ tensorMap (s.mapFamily adj a) K ≫ s.mapFamily adj b := by
  apply (s.transpose adj _ _ _).injective
  rw [transpose_mapFamily, transpose_apply, L.map_comp, Category.assoc,
    ← Category.assoc (s.e _ _).hom, ← s.diag, Category.assoc, Category.assoc,
    ← transpose_apply, transpose_precomp, transpose_mapFamily,
    ← tensorMap_comp_assoc, ← tensorMap_comp_assoc,
    Category.assoc (s.e _ _).hom, ← transpose_apply, transpose_mapFamily,
    tensorMap_comp_assoc, ← diag_natural_assoc]
  rfl

/-- The map of simplicial mapping spaces obtained from the universal family of maps. -/
public def enrichedMap (X Y : MarkedOver T) :
    (X ⟶[SSet.{u}] Y) ⟶ (R.obj X ⟶[SSet.{u}] R.obj Y) :=
  (tensorHomEquiv _ _ _).symm (s.mapFamily adj (tensorHomEquiv _ X Y (𝟙 _)))

private theorem family_map (a : K ⟶ (X ⟶[SSet.{u}] Y)) :
    tensorHomEquiv K _ _ (a ≫ s.enrichedMap adj X Y) =
      s.mapFamily adj (tensorHomEquiv K X Y a) := by
  rw [tensorHomEquiv_comp_left, enrichedMap, Equiv.apply_symm_apply, mapFamily_param,
    ← tensorHomEquiv_comp_left, Category.comp_id]

private theorem map_hom (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f ≫ s.enrichedMap adj X Y = eHomEquiv SSet.{u} (R.map f) := by
  have h : toUnit (𝟙_ SSet.{u}) = 𝟙 _ :=
    (isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _
  apply (tensorHomEquiv _ _ _).injective
  rw [family_map, ← Category.id_comp (eHomEquiv _ f), ← Category.id_comp (eHomEquiv _ (R.map f)),
    ← h, tensorHomEquiv_eHomEquiv, tensorHomEquiv_eHomEquiv, mapFamily_const]

/-- The right adjoint acts on families by transposing after the counit. -/
@[expose] public def enrichedRight : EnrichedFunctor SSet.{u} (MarkedOver T) (MarkedOver T) where
  obj := R.obj
  map := s.enrichedMap adj
  map_id X := by
    rw [← eHomEquiv_id, map_hom, R.map_id, eHomEquiv_id]
  map_comp X Y Z := by
    let A := (X ⟶[SSet.{u}] Y)
    let B := (Y ⟶[SSet.{u}] Z)
    have h : (s.enrichedMap adj X Y ⊗ₘ s.enrichedMap adj Y Z) =
        lift (fst A B ≫ s.enrichedMap adj X Y) (snd A B ≫ s.enrichedMap adj Y Z) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [A, B]
    have h' : lift (fst A B) (snd A B) = 𝟙 _ := by simp
    apply (tensorHomEquiv _ _ _).injective
    rw [family_map, h, tensorHomEquiv_lift_comp, family_map, family_map,
      ← Category.id_comp (eComp _ X Y Z), ← h', tensorHomEquiv_lift_comp]
    exact s.mapFamily_comp adj _ _

/-- On ordinary morphisms the enriched functor acts by the given right adjoint. -/
public theorem underlying_map (f : X ⟶ Y) :
    (enrichedUnderlying (s.enrichedRight adj)).map f = R.map f := by
  change (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ s.enrichedMap adj X Y) = _
  rw [map_hom, Equiv.symm_apply_apply]

/-- The underlying ordinary functor is the given right adjoint. -/
public theorem underlying : enrichedUnderlying (s.enrichedRight adj) = R := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro X Y f
  exact (s.underlying_map adj f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem hom_formula (a : K ⟶ (L.obj X ⟶[SSet.{u}] Y)) :
    s.transpose adj K X Y (tensorHomEquiv K X (R.obj Y)
      (a ≫ s.enrichedMap adj (L.obj X) Y ≫ eHomWhiskerRight SSet.{u} (adj.unit.app X) (R.obj Y))) =
      tensorHomEquiv K _ _ a := by
  rw [← Category.assoc, tensorHomEquiv_naturality_left, family_map, transpose_precomp,
    transpose_mapFamily, ← tensorMap_comp_assoc, adj.left_triangle_components]
  simp [tensorMap]

private theorem hom_isIso (X Y : MarkedOver T) :
    IsIso ((s.enrichedRight adj).map (L.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (R.obj Y)) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  let E := (tensorHomEquiv K X (R.obj Y)).trans (s.transpose adj K X Y)
  let p := s.enrichedMap adj (L.obj X) Y ≫
    eHomWhiskerRight SSet.{u} (adj.unit.app X) (R.obj Y)
  have h : (fun g : K ⟶ (L.obj X ⟶[SSet.{u}] Y) ↦ g ≫ p) =
      ⇑((tensorHomEquiv K (L.obj X) Y).trans E.symm) := by
    funext a
    apply E.injective
    exact (s.hom_formula adj a).trans (E.apply_symm_apply _).symm
  exact h.symm ▸ ((tensorHomEquiv K (L.obj X) Y).trans E.symm).bijective

/-- The original adjunction with right adjoint given by the underlying enriched functor. -/
public def enrichedAdjunction : L ⊣ enrichedUnderlying (s.enrichedRight adj) :=
  adj.ofNatIsoRight (NatIso.ofComponents (fun X ↦ Iso.refl (R.obj X)) (by
    intro X Y f
    exact (Category.comp_id _).trans ((s.underlying_map adj f).symm.trans
      (Category.id_comp _).symm)))

/-- The transported adjunction has the original unit components. -/
public theorem unit_app (X : MarkedOver T) :
    (s.enrichedAdjunction adj).unit.app X = adj.unit.app X :=
  Category.comp_id _

/-- Applying the enriched right adjoint and restricting along the unit gives an
isomorphism of simplicial mapping spaces. -/
public theorem comparison_isIso (X Y : MarkedOver T) :
    IsIso ((s.enrichedRight adj).map (L.obj X) Y ≫ eHomWhiskerRight SSet.{u}
      ((s.enrichedAdjunction adj).unit.app X) ((s.enrichedRight adj).obj Y)) := by
  rw [s.unit_app adj]
  exact s.hom_isIso adj X Y

/-- An ordinary right adjoint to a functor with a tensor comparison admits a
simplicial enrichment exhibiting the adjunction on mapping spaces. -/
public theorem exists_enriched (s : TensorStrength L) (adj : L ⊣ R) :
    ∃ (G : EnrichedFunctor SSet.{u} (MarkedOver T) (MarkedOver T))
      (a : L ⊣ enrichedUnderlying G), enrichedUnderlying G = R ∧
        ∀ X Y : MarkedOver T, IsIso (G.map (L.obj X) Y ≫
          eHomWhiskerRight SSet.{u} (a.unit.app X) (G.obj Y)) :=
  ⟨s.enrichedRight adj, s.enrichedAdjunction adj, s.underlying adj, s.comparison_isIso adj⟩

variable (η : 𝟭 (MarkedOver T) ⟶ L)

/-- The right mate of a transformation from the identity to the left adjoint. -/
@[expose] public def mate : enrichedUnderlying (s.enrichedRight adj) ⟶ 𝟭 (MarkedOver T) where
  app X := η.app (R.obj X) ≫ adj.counit.app X
  naturality X Y f := by
    change (enrichedUnderlying (s.enrichedRight adj)).map f ≫ η.app (R.obj Y) ≫ adj.counit.app Y =
      (η.app (R.obj X) ≫ adj.counit.app X) ≫ f
    erw [s.underlying_map adj, Category.assoc, ← adj.counit_naturality f, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ adj.counit.app Y) (η.naturality (R.map f))

/-- The component of the mate is evaluation by the counit after applying η. -/
public theorem mate_app (X : MarkedOver T) :
    (s.mate adj η).app X = η.app (R.obj X) ≫ adj.counit.app X := rfl

/-- Evaluation of the mate at the unit recovers η. -/
public theorem unit_comp_mate (X : MarkedOver T) :
    adj.unit.app X ≫ (s.mate adj η).app (L.obj X) = η.app X := by
  change adj.unit.app X ≫ η.app (R.obj (L.obj X)) ≫ adj.counit.app (L.obj X) = η.app X
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ adj.counit.app (L.obj X))
    (η.naturality (adj.unit.app X))).trans ((Category.assoc _ _ _).trans
    ((congrArg (η.app X ≫ ·) (adj.left_triangle_components X)).trans (Category.comp_id _))))

variable (h : ∀ (X : MarkedOver T) (K : SSet.{u}),
  ((tensor T).map (η.app X)).app K ≫ (s.e X K).hom = η.app (((tensor T).obj X).obj K))

include h in
private theorem mate_family {X Y : MarkedOver T} {K : SSet.{u}} (a : tensorObj X K ⟶ Y) :
    s.mapFamily adj a ≫ (s.mate adj η).app Y = tensorMap ((s.mate adj η).app X) K ≫ a := by
  erw [mate_app, mate_app, tensorMap_comp_assoc, ← s.transpose_mapFamily adj a,
    transpose_apply, ← Category.assoc, ← Category.assoc (tensorMap _ _), ← Category.assoc]
  exact congrArg (· ≫ adj.counit.app Y) ((η.naturality (s.mapFamily adj a)).trans
    (congrArg (· ≫ L.map (s.mapFamily adj a)) (h (R.obj X) K).symm))

include h in
/-- Compatibility of η with tensors makes its right mate simplicially natural. -/
public theorem mate_enriched (X Y : MarkedOver T) :
    (s.enrichedRight adj).map X Y ≫ eHomWhiskerLeft SSet.{u} (R.obj X) ((s.mate adj η).app Y) =
      eHomWhiskerRight SSet.{u} ((s.mate adj η).app X) Y := by
  let K := (X ⟶[SSet.{u}] Y)
  apply (tensorHomEquiv K (R.obj X) Y).injective
  let f : R.obj X ⟶ X := (s.mate adj η).app X
  let g : R.obj Y ⟶ Y := (s.mate adj η).app Y
  change tensorHomEquiv K (R.obj X) Y
      (s.enrichedMap adj X Y ≫ eHomWhiskerLeft SSet.{u} (R.obj X) g) =
    tensorHomEquiv K (R.obj X) Y (eHomWhiskerRight SSet.{u} f Y)
  rw [tensorHomEquiv_comp_right, ← Category.id_comp (s.enrichedMap adj X Y), family_map,
    ← Category.id_comp (eHomWhiskerRight _ _ _), tensorHomEquiv_naturality_left]
  exact s.mate_family adj η h _

end

end HigherAlgebra.MarkedOver.TensorStrength
