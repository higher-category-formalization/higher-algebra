module

public import HigherAlgebra.Homology.HomologicalSpectralSequence

/-!
# Maps between homological spectral sequences

Let `α : X ⟶ Y` be a map of spectral objects in an abelian category, and let `S` and `S'` be
spectral sequences associated to `X` and `Y`, with identifications `u` and `u'` of their objects
with the images of `SpectralObject.transition`. We prove that there is exactly one map from `S` to
`S'` that is given by the maps `α` induces on these images. If `α` is an isomorphism, then so is
this map. In particular two spectral sequences associated to the same spectral object are
isomorphic, by exactly one isomorphism compatible with the identifications.

## Main definitions

* `SpectralObject.imagePageMap`: the map between the objects on the pages.
* `SpectralObject.IsInducedMap`: the condition that a map of spectral sequences is given by these
  maps.

## Main results

* `SpectralObject.existsUnique_isInducedMap`: the map of spectral sequences exists and is unique.
* `SpectralObject.existsUnique_iso_isInducedMap`: the version for isomorphisms.
-/

public section

open CategoryTheory.Limits (factorThruImage)
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] (s : ℤ →o ι)
  {X Y Z : SpectralObject A ι}

omit s in
/-- Maps of spectral objects commute with the connecting maps. -/
@[reassoc]
theorem connecting_hom_app (α : X ⟶ Y) {i j j' k : ι} (hij : i ≤ j) (hjk : j' ≤ k) (h : j = j')
    (n n' : ℤ) (hn : n + 1 = n') :
    X.connecting hij hjk h n n' hn ≫ (α.hom n').app _ =
      (α.hom n).app _ ≫ Y.connecting hij hjk h n n' hn := by
  subst h
  rw [connecting_rfl, connecting_rfl, α.comm]

section Page

variable (α : X ⟶ Y) (β : Y ⟶ Z) (r : ℤ) (h : 1 ≤ r) (p q : ℤ)

/-- The map between the sources of a page. -/
abbrev pageSourceMap : X.pageSource s r h p q ⟶ Y.pageSource s r h p q :=
  (α.hom (-(p + q))).app _

/-- The map between the targets of a page. -/
abbrev pageTargetMap : X.pageTarget s r h p q ⟶ Y.pageTarget s r h p q :=
  (α.hom (-(p + q))).app _

/-- The map between the objects at `(p, q)` on the `r`th pages. -/
noncomputable def imagePageMap : X.imagePage s r h p q ⟶ Y.imagePage s r h p q :=
  Limits.image.map (Arrow.homMk (pageSourceMap s α r h p q) (pageTargetMap s α r h p q)
    ((α.hom (-(p + q))).naturality _).symm :
      Arrow.mk (X.transition s r h p q) ⟶ Arrow.mk (Y.transition s r h p q))

/-- The map between the objects on the pages is compatible with the maps from the sources. -/
@[reassoc (attr := simp)]
theorem factorThruImage_imagePageMap :
    factorThruImage (X.transition s r h p q) ≫ imagePageMap s α r h p q =
      pageSourceMap s α r h p q ≫ factorThruImage (Y.transition s r h p q) :=
  Limits.image.factor_map (Arrow.homMk (pageSourceMap s α r h p q) (pageTargetMap s α r h p q) _ :
    Arrow.mk (X.transition s r h p q) ⟶ Arrow.mk (Y.transition s r h p q))

/-- The map between the objects on the pages is compatible with the maps to the targets. -/
@[reassoc (attr := simp)]
theorem imagePageMap_ι :
    imagePageMap s α r h p q ≫ Limits.image.ι (Y.transition s r h p q) =
      Limits.image.ι (X.transition s r h p q) ≫ pageTargetMap s α r h p q :=
  Limits.image.map_ι (Arrow.homMk (pageSourceMap s α r h p q) (pageTargetMap s α r h p q) _ :
    Arrow.mk (X.transition s r h p q) ⟶ Arrow.mk (Y.transition s r h p q))

variable {r p q} {s h α} in
/-- The map between the objects on the pages commutes with the differentials. -/
theorem IsImageDifferential.comp_imagePageMap {p' q' : ℤ} {hp : p' = p - r} {hq : q' = q + r - 1}
    {d d'} (hd : X.IsImageDifferential s h hp hq d) (hd' : Y.IsImageDifferential s h hp hq d') :
    d ≫ imagePageMap s α r h p' q' = imagePageMap s α r h p q ≫ d' := by
  rw [← cancel_epi (factorThruImage (X.transition s r h p q)), reassoc_of% hd.1,
    factorThruImage_imagePageMap, factorThruImage_imagePageMap_assoc, hd'.1]
  exact connecting_hom_app_assoc α _ _ _ _ _ _ _

end Page

variable {S S' S'' : SpectralSequence A homologicalShape 1}
  (u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ X.imagePage s r h p q)
  (u' : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S'.page r h).X (p, q) ≅ Y.imagePage s r h p q)
  (u'' : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S''.page r h).X (p, q) ≅ Z.imagePage s r h p q)

/-- Let `u` and `u'` identify the objects of the spectral sequences `S` and `S'` with the images for
the spectral objects `X` and `Y`. A map from `S` to `S'` is induced by `α : X ⟶ Y` if it is given by
the maps `imagePageMap` on these images. -/
@[expose] def IsInducedMap (α : X ⟶ Y) (Φ : S ⟶ S') : Prop :=
  ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ),
    (u r h p q).inv ≫ (Φ.hom r h).f (p, q) ≫ (u' r h p q).hom = imagePageMap s α r h p q

variable {s u u' u''} {α : X ⟶ Y} {β : Y ⟶ Z}

/-- An induced map is determined by its composites with the epimorphisms onto the images. -/
theorem isInducedMap_iff {Φ : S ⟶ S'} : IsInducedMap s u u' α Φ ↔
    ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), factorThruImage (X.transition s r h p q) ≫
      (u r h p q).inv ≫ (Φ.hom r h).f (p, q) ≫ (u' r h p q).hom =
        pageSourceMap s α r h p q ≫ factorThruImage (Y.transition s r h p q) := by
  refine forall_congr' fun r ↦ forall_congr' fun h ↦ forall_congr' fun p ↦ forall_congr' fun q ↦ ?_
  rw [← factorThruImage_imagePageMap, cancel_epi]

/-- There is at most one induced map. -/
theorem IsInducedMap.unique {Φ Ψ : S ⟶ S'} (h₁ : IsInducedMap s u u' α Φ)
    (h₂ : IsInducedMap s u u' α Ψ) : Φ = Ψ := by
  refine SpectralSequence.hom_ext fun r h ↦ HomologicalComplex.hom_ext _ _ fun ⟨p, q⟩ ↦ ?_
  have := (h₁ r h p q).trans (h₂ r h p q).symm
  rwa [cancel_epi, cancel_mono] at this

variable (s u) in
/-- The identity is induced by the identity. -/
theorem isInducedMap_id : IsInducedMap s u u (𝟙 X) (𝟙 S) :=
  isInducedMap_iff.2 fun r h p q ↦ by
    have : pageSourceMap s (𝟙 X) r h p q = 𝟙 _ := rfl
    simp [this]

/-- Composites of induced maps are induced by the composites. -/
theorem IsInducedMap.comp {Φ : S ⟶ S'} {Ψ : S' ⟶ S''} (h₁ : IsInducedMap s u u' α Φ)
    (h₂ : IsInducedMap s u' u'' β Ψ) : IsInducedMap s u u'' (α ≫ β) (Φ ≫ Ψ) :=
  isInducedMap_iff.2 fun r h p q ↦ by
    have e : pageSourceMap s (α ≫ β) r h p q =
      pageSourceMap s α r h p q ≫ pageSourceMap s β r h p q := rfl
    have h₁ := isInducedMap_iff.1 h₁ r h p q
    have h₂ := isInducedMap_iff.1 h₂ r h p q
    rw [← cancel_mono (u' r h p q).inv] at h₁
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
    rw [e, Category.assoc, ← h₂, ← reassoc_of% h₁, SpectralSequence.comp_hom,
      HomologicalComplex.comp_f, Category.assoc]

/-- A map of spectral objects induces a map between associated spectral sequences. -/
theorem exists_isInducedMap (hS : X.IsAssociated s S u) (hS' : Y.IsAssociated s S' u')
    (α : X ⟶ Y) : ∃ Φ, IsInducedMap s u u' α Φ := by
  let f (r : ℤ) (h : 1 ≤ r) : S.page r h ⟶ S'.page r h :=
    { f i := (u r h i.1 i.2).hom ≫ imagePageMap s α r h i.1 i.2 ≫ (u' r h i.1 i.2).inv
      comm' i j hij := by
        obtain ⟨hp, hq⟩ : j.1 = i.1 - r ∧ j.2 = i.2 + r - 1 := by
          have : i + (-r, r - 1) = j := hij
          rw [← this]
          exact ⟨rfl, (add_sub_assoc _ _ _).symm⟩
        have := (hS.1 r h i.1 i.2 j.1 j.2 hp hq).comp_imagePageMap (α := α)
          (hS'.1 r h i.1 i.2 j.1 j.2 hp hq)
        rw [← cancel_epi (u r h i.1 i.2).inv, ← cancel_mono (u' r h j.1 j.2).hom]
        simpa using this.symm }
  refine ⟨{ hom := f, comm := ?_ }, fun r h p q ↦ by simp [f]⟩
  rintro r _ ⟨p, q⟩ rfl h
  obtain ⟨⟨z, z₁, z₂⟩, -⟩ := hS.2 r h p q
  obtain ⟨⟨z', z₁', z₂'⟩, -⟩ := hS'.2 r h p q
  have hn : X.nextSource s r h p q ≫ pageSourceMap s α r h p q =
      pageSourceMap s α (r + 1) (by lia) p q ≫ Y.nextSource s r h p q :=
    (α.hom (-(p + q))).naturality _
  have h₁ : z ≫ HomologicalComplex.cyclesMap (f r h) (p, q) =
      pageSourceMap s α (r + 1) (by lia) p q ≫ z' := by
    rw [← cancel_mono ((S'.page r h).iCycles (p, q)), ← cancel_mono (u' r h p q).hom]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i_assoc]
    have k₁ : z' ≫ (S'.page r h).iCycles (p, q) ≫ (u' r h p q).hom = _ := z₁'
    have k₂ : z ≫ (S.page r h).iCycles (p, q) ≫ (u r h p q).hom = _ := z₁
    rw [k₁, ← reassoc_of% hn, ← factorThruImage_imagePageMap, ← reassoc_of% k₂]
    simp [f]
  have h₂ : z ≫ (S.page r h).homologyπ (p, q) =
      factorThruImage (X.transition s (r + 1) (by lia) p q) ≫ (u (r + 1) (by lia) p q).inv ≫
        (S.iso r (r + 1) (p, q) rfl h).inv := z₂
  have h₂' : z' ≫ (S'.page r h).homologyπ (p, q) =
      factorThruImage (Y.transition s (r + 1) (by lia) p q) ≫ (u' (r + 1) (by lia) p q).inv ≫
        (S'.iso r (r + 1) (p, q) rfl h).inv := z₂'
  rw [← cancel_epi (S.iso r (r + 1) (p, q) rfl h).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (u (r + 1) (by lia) p q).inv,
    ← cancel_epi (factorThruImage (X.transition s (r + 1) (by lia) p q)), ← reassoc_of% h₂,
    HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% h₁, reassoc_of% h₂']
  simp [f]

/-- **Functoriality of the spectral sequence.** Let `S` and `S'` be spectral sequences associated
to `X` and `Y`. A map `X ⟶ Y` of spectral objects induces exactly one map `S ⟶ S'`. -/
theorem existsUnique_isInducedMap (hS : X.IsAssociated s S u) (hS' : Y.IsAssociated s S' u')
    (α : X ⟶ Y) : ∃! Φ, IsInducedMap s u u' α Φ :=
  existsUnique_of_exists_of_unique (exists_isInducedMap hS hS' α) fun _ _ ↦ IsInducedMap.unique

/-- **Uniqueness of the spectral sequence.** Let `S` and `S'` be spectral sequences associated to
`X` and `Y`. An isomorphism from `X` to `Y` induces exactly one isomorphism from `S` to `S'`. -/
theorem existsUnique_iso_isInducedMap (hS : X.IsAssociated s S u) (hS' : Y.IsAssociated s S' u')
    (e : X ≅ Y) : ∃! Φ : S ≅ S', IsInducedMap s u u' e.hom Φ.hom := by
  obtain ⟨Φ, hΦ⟩ := exists_isInducedMap hS hS' e.hom
  obtain ⟨Ψ, hΨ⟩ := exists_isInducedMap hS' hS e.inv
  exact ⟨⟨Φ, Ψ, (e.hom_inv_id ▸ hΦ.comp hΨ).unique (isInducedMap_id s u),
    (e.inv_hom_id ▸ hΨ.comp hΦ).unique (isInducedMap_id s u')⟩, hΦ,
    fun Φ' h ↦ Iso.ext (h.unique hΦ)⟩

end CategoryTheory.Abelian.SpectralObject
