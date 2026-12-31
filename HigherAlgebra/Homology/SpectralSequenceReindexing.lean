module

public import HigherAlgebra.Homology.HomologicalSpectralSequence

/-!
# Associated spectral sequences and the choice of the spectral object

Let `X` and `X'` be spectral objects in an abelian category, which may be indexed by different
preorders, with monotone maps `s` and `s'` from the integers to the indices. The spectral sequence
of `X` and `s` uses only the objects `H^n(s i ≤ s j)`. We prove that a spectral sequence associated
to `X` and `s` is also associated to `X'` and `s'` if these objects are isomorphic, compatibly with
the maps and the connecting maps.

## Main definitions

* `SpectralObject.IndexIso`: the isomorphisms between the objects `H^n(s i ≤ s j)`.

## Main results

* `SpectralObject.IsAssociated.of_indexIso`: the transport of an associated spectral sequence.
-/

public section

open CategoryTheory.Limits (factorThruImage)
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {A ι ι' : Type*} [Category* A] [Abelian A] [Preorder ι] [Preorder ι']

/-- The map `H^n(s i ≤ s j) ⟶ H^n(s i' ≤ s j')` for integers `i ≤ i'` and `j ≤ j'`. -/
abbrev indexMap (X : SpectralObject A ι) (s : ℤ →o ι) (n : ℤ) {i j i' j' : ℤ} (h : i ≤ j)
    (h' : i' ≤ j') (hi : i ≤ i') (hj : j ≤ j') : (X.H n).obj (mk₁ (homOfLE (s.monotone h))) ⟶
      (X.H n).obj (mk₁ (homOfLE (s.monotone h'))) :=
  (X.H n).map (homMk₁ (homOfLE (s.monotone hi)) (homOfLE (s.monotone hj)))

/-- Isomorphisms between the objects `H^n(s i ≤ s j)` of `X` and the objects `H^n(s' i ≤ s' j)` of
`X'`, which commute with the maps and the connecting maps. -/
structure IndexIso (X : SpectralObject A ι) (s : ℤ →o ι) (X' : SpectralObject A ι')
    (s' : ℤ →o ι') where
  /-- The isomorphism for a pair of integers. -/
  iso (n : ℤ) {i j : ℤ} (h : i ≤ j) : (X.H n).obj (mk₁ (homOfLE (s.monotone h))) ≅
    (X'.H n).obj (mk₁ (homOfLE (s'.monotone h)))
  /-- The isomorphisms commute with the maps between the objects. -/
  map_comp (n : ℤ) {i j i' j' : ℤ} (h : i ≤ j) (h' : i' ≤ j') (hi : i ≤ i') (hj : j ≤ j') :
    X.indexMap s n h h' hi hj ≫ (iso n h').hom = (iso n h).hom ≫ X'.indexMap s' n h h' hi hj
  /-- The isomorphisms commute with the connecting maps. -/
  connecting_comp (n n' : ℤ) (hn : n + 1 = n') {i j j' k : ℤ} (hij : i ≤ j) (hjk : j' ≤ k)
    (h : j = j') : X.connecting (s.monotone hij) (s.monotone hjk) (congrArg s h) n n' hn ≫
      (iso n' hij).hom = (iso n hjk).hom ≫
        X'.connecting (s'.monotone hij) (s'.monotone hjk) (congrArg s' h) n n' hn

variable {X : SpectralObject A ι} {s : ℤ →o ι} {X' : SpectralObject A ι'} {s' : ℤ →o ι'}

namespace IndexIso

variable (a : X.IndexIso s X' s') (r : ℤ) (h : 1 ≤ r) (p q : ℤ)

/-- The isomorphism between the images that form the pages. -/
noncomputable def imagePageIso : X.imagePage s r h p q ≅ X'.imagePage s' r h p q :=
  Limits.im.mapIso (Arrow.isoMk (a.iso _ (by lia)) (a.iso _ (by lia))
    (a.map_comp _ _ _ (by lia) (by lia)).symm :
      Arrow.mk (X.transition s r h p q) ≅ Arrow.mk (X'.transition s' r h p q))

/-- The isomorphism between the images is compatible with the maps from the sources. -/
@[reassoc]
theorem factorThruImage_imagePageIso_hom :
    factorThruImage (X.transition s r h p q) ≫ (a.imagePageIso r h p q).hom =
      (a.iso _ (by lia)).hom ≫ factorThruImage (X'.transition s' r h p q) :=
  Limits.image.factor_map (Arrow.isoMk (a.iso _ _) (a.iso _ _) _ :
    Arrow.mk (X.transition s r h p q) ≅ Arrow.mk (X'.transition s' r h p q)).hom

/-- The isomorphism between the images is compatible with the maps to the targets. -/
@[reassoc]
theorem imagePageIso_hom_ι :
    (a.imagePageIso r h p q).hom ≫ Limits.image.ι (X'.transition s' r h p q) =
      Limits.image.ι (X.transition s r h p q) ≫ (a.iso _ (by lia)).hom :=
  Limits.image.map_ι (Arrow.isoMk (a.iso _ _) (a.iso _ _) _ :
    Arrow.mk (X.transition s r h p q) ≅ Arrow.mk (X'.transition s' r h p q)).hom

end IndexIso

/-- If the objects `H^n(s i ≤ s j)` of `X` are isomorphic to the objects `H^n(s' i ≤ s' j)` of `X'`,
then a spectral sequence associated to `X` and `s` is also associated to `X'` and `s'`. -/
theorem IsAssociated.of_indexIso {S : SpectralSequence A homologicalShape 1}
    {u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ X.imagePage s r h p q}
    (hS : X.IsAssociated s S u) (a : X.IndexIso s X' s') :
    X'.IsAssociated s' S fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q := by
  refine ⟨fun r h p q p' q' hp hq ↦ ?_, fun r h p q ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hS.1 r h p q p' q' hp hq
    constructor
    · rw [← cancel_epi (a.iso (-(p + q)) (show p - r ≤ p by lia)).hom,
        ← a.factorThruImage_imagePageIso_hom_assoc]
      have := a.connecting_comp (-(p + q)) (-(p' + q')) (by lia) (show p' - r ≤ p' by lia)
        (show p - r ≤ p by lia) hp
      rw [← reassoc_of% this, ← a.factorThruImage_imagePageIso_hom, ← reassoc_of% h₁]
      simp
    · rw [← cancel_epi (a.imagePageIso r h p q).hom, a.imagePageIso_hom_ι_assoc]
      have := a.connecting_comp (-(p + q)) (-(p' + q')) (by lia)
        (show p' - 1 ≤ p' + r - 1 by lia) (show p - 1 ≤ p + r - 1 by lia) (by lia)
      rw [← this, ← reassoc_of% h₂]
      simp [a.imagePageIso_hom_ι]
  · obtain ⟨⟨z, hz, hz'⟩, y, hy, hy'⟩ := hS.2 r h p q
    have h₁ : X.nextSource s r h p q ≫ (a.iso _ (by lia)).hom =
        (a.iso _ (by lia)).hom ≫ X'.nextSource s' r h p q :=
      a.map_comp _ _ _ (by lia) le_rfl
    have h₂ : X.nextTarget s r h p q ≫ (a.iso _ (by lia)).hom =
        (a.iso _ (by lia)).hom ≫ X'.nextTarget s' r h p q :=
      a.map_comp _ _ _ le_rfl (by lia)
    refine ⟨⟨(a.iso _ (by lia)).inv ≫ z, ?_, ?_⟩, y ≫ (a.iso _ (by lia)).hom, ?_, ?_⟩
    · rw [Category.assoc, Iso.inv_comp_eq, ← reassoc_of% h₁, ← a.factorThruImage_imagePageIso_hom,
        ← reassoc_of% hz]
      simp
    · rw [Category.assoc, Iso.inv_comp_eq, hz']
      simp [← a.factorThruImage_imagePageIso_hom_assoc]
    · rw [reassoc_of% hy, h₂, ← a.imagePageIso_hom_ι_assoc]
      simp
    · rw [reassoc_of% hy', ← a.imagePageIso_hom_ι]
      simp

end CategoryTheory.Abelian.SpectralObject
