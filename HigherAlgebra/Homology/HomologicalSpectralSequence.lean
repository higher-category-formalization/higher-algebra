module

public import HigherAlgebra.Homology.SpectralObjectPageImage

/-!
# The homological spectral sequence of a spectral object

Let `X` be a spectral object in an abelian category, indexed by a preorder `ι`, and let `s` be a
monotone map from the integers to `ι`. We write `H_n` for `H^(-n)`. The object at `(p, q)` on the
`r`th page is the image of the map `H_(p + q)(p - r ≤ p) ⟶ H_(p + q)(p - 1 ≤ p + r - 1)`. The
differential has bidegree `(-r, r - 1)` and is induced by the connecting maps of `X`. The homology
of a page is the next page. The sequence starts at the page `1`.

## Main definitions

* `SpectralObject.coreE₁Homological`: the indices of this spectral sequence.
* `SpectralObject.imagePage`: the image of `SpectralObject.transition`.
* `SpectralObject.IsImageDifferential`: the condition that determines the differentials.
* `SpectralObject.IsAssociated`: a spectral sequence has the objects `imagePage`, the differentials
  which are induced by the connecting maps, and the structure isomorphisms which are induced by the
  maps of `X`.

## Main results

* `SpectralObject.existsUnique_isImageDifferential`: the differentials exist and are unique.
* `SpectralObject.IsImageDifferential.comp_eq_zero`: the composite of two differentials is zero.
* `SpectralObject.exists_isAssociated`: there is an associated spectral sequence.
* `SpectralObject.existsUnique_isImageHomologyIso`: the homology of a page is the next page, by
  exactly one induced isomorphism.
* `SpectralObject.isIso_factorThruImage_transition_one`: the first page consists of the objects
  `H_(p + q)(p - 1 ≤ p)`.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open Category Limits ComposableArrows

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] (s : ℤ →o ι)

/-- The complex shape for differentials of bidegree `(-r, r - 1)`. -/
abbrev homologicalShape (r : ℤ) : ComplexShape (ℤ × ℤ) := ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)

/-- The relation of the shape in coordinates. -/
theorem homologicalShape_rel {r p q p' q' : ℤ} (hp : p' = p - r) (hq : q' = q + r - 1) :
    (homologicalShape r).Rel (p, q) (p', q') := by
  simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]
  lia

/-- The indices of the homological spectral sequence that starts at the page `1`. The position
`(p, q)` has the cohomological degree `-(p + q)` and the indices `p - r ≤ p - 1 ≤ p ≤ p + r - 1`. -/
@[expose] def coreE₁Homological : SpectralSequenceDataCore ι homologicalShape 1 where
  deg pq := -(pq.1 + pq.2)
  i₀ r pq _ := s (pq.1 - r)
  i₁ pq := s (pq.1 - 1)
  i₂ pq := s pq.1
  i₃ r pq _ := s (pq.1 + r - 1)
  le₀₁ _ _ _ := s.monotone (by lia)
  le₁₂ _ := s.monotone (by lia)
  le₂₃ _ _ _ := s.monotone (by lia)
  hc := by rintro r pq _ rfl _; dsimp; lia
  hc₀₂ := by rintro r pq _ rfl _; exact congrArg s (by dsimp; lia)
  hc₁₃ := by rintro r pq _ rfl _; exact congrArg s (by dsimp; lia)
  antitone_i₀ _ _ _ _ _ := s.monotone (by lia)
  monotone_i₃ _ _ _ _ _ := s.monotone (by lia)
  i₀_prev := by rintro r _ pq _ rfl rfl _; exact congrArg s (by dsimp; lia)
  i₃_next := by rintro r _ pq _ rfl rfl _; exact congrArg s (by dsimp; lia)

variable (X : SpectralObject A ι)

instance : X.HasSpectralSequence (coreE₁Homological s) where
  isZero_H_obj_mk₁_i₀_le _ _ _ hpq := (hpq _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq hpq := (hpq (pq - (-r, r - 1)) (by simp)).elim

section Images

variable (r : ℤ) (h : 1 ≤ r) (p q : ℤ)

/-- The object `H_(p + q)(p - r ≤ p)`. -/
abbrev pageSource : A :=
  (X.H (-(p + q))).obj (mk₁ (homOfLE (s.monotone (show p - r ≤ p by lia))))

/-- The object `H_(p + q)(p - 1 ≤ p + r - 1)`. -/
abbrev pageTarget : A :=
  (X.H (-(p + q))).obj (mk₁ (homOfLE (s.monotone (show p - 1 ≤ p + r - 1 by lia))))

/-- The map `H_(p + q)(p - r ≤ p) ⟶ H_(p + q)(p - 1 ≤ p + r - 1)`. -/
abbrev transition : X.pageSource s r h p q ⟶ X.pageTarget s r h p q :=
  (X.H (-(p + q))).map (homMk₁ (homOfLE (s.monotone (by lia))) (homOfLE (s.monotone (by lia))))

/-- The object at `(p, q)` on the `r`th page, as the image of `transition`. -/
noncomputable abbrev imagePage : A := Limits.image (X.transition s r h p q)

/-- The map from the source of the next page to the source of a page. -/
abbrev nextSource : X.pageSource s (r + 1) (by lia) p q ⟶ X.pageSource s r h p q :=
  (X.H (-(p + q))).map (homMk₁ (homOfLE (s.monotone (by lia))) (𝟙 _))

/-- The map from the target of a page to the target of the next page. -/
abbrev nextTarget : X.pageTarget s r h p q ⟶ X.pageTarget s (r + 1) (by lia) p q :=
  (X.H (-(p + q))).map (homMk₁ (𝟙 _) (homOfLE (s.monotone (by lia))))

variable {r p q} {p' q' : ℤ} (hp : p' = p - r) (hq : q' = q + r - 1)

/-- The connecting map between the sources of a page. -/
abbrev sourceConnecting : X.pageSource s r h p q ⟶ X.pageSource s r h p' q' :=
  X.connecting _ _ (congrArg s hp) _ _ (by lia)

/-- The connecting map between the targets of a page. -/
abbrev targetConnecting : X.pageTarget s r h p q ⟶ X.pageTarget s r h p' q' :=
  X.connecting _ _ (congrArg s (by lia)) _ _ (by lia)

/-- The map `d` between two objects on a page is induced by the connecting maps. -/
@[expose] def IsImageDifferential (d : X.imagePage s r h p q ⟶ X.imagePage s r h p' q') : Prop :=
  Limits.factorThruImage (X.transition s r h p q) ≫ d =
      X.sourceConnecting s h hp hq ≫ Limits.factorThruImage (X.transition s r h p' q') ∧
    d ≫ Limits.image.ι (X.transition s r h p' q') =
      Limits.image.ι (X.transition s r h p q) ≫ X.targetConnecting s h hp hq

/-- There is exactly one map between the objects on a page that is induced by the connecting
maps. -/
theorem existsUnique_isImageDifferential : ∃! d, X.IsImageDifferential s h hp hq d := by
  let f : Arrow.mk (X.transition s r h p q) ⟶ Arrow.mk (X.transition s r h p' q') :=
    Arrow.homMk (X.sourceConnecting s h hp hq) (X.targetConnecting s h hp hq)
      (X.map_connecting _ _ _).symm
  refine ⟨Limits.image.map f, ⟨Limits.image.factor_map f, Limits.image.map_ι f⟩, fun d hd ↦ ?_⟩
  rw [← cancel_mono (Limits.image.ι (X.transition s r h p' q')), hd.2]
  exact (Limits.image.map_ι f).symm

variable {X s h hp hq} in
/-- The composite of two differentials is zero. -/
theorem IsImageDifferential.comp_eq_zero {d} (hd : X.IsImageDifferential s h hp hq d)
    {p'' q'' : ℤ} {hp' : p'' = p' - r} {hq' : q'' = q' + r - 1} {d'}
    (hd' : X.IsImageDifferential s h hp' hq' d') : d ≫ d' = 0 := by
  rw [← cancel_epi (Limits.factorThruImage (X.transition s r h p q)), reassoc_of% hd.1, hd'.1,
    ← assoc, X.connecting_connecting, zero_comp, comp_zero]

variable (r p q)

/-- The object at `(p, q)` on the `r`th page of the spectral sequence of `X`. -/
noncomputable abbrev homologicalPageX : A :=
  ((X.spectralSequence (coreE₁Homological s)).page r h).X (p, q)

/-- The epimorphism from `H_(p + q)(p - r ≤ p)` to the object at `(p, q)` on the `r`th page. -/
noncomputable def sourceToPage : X.pageSource s r h p q ⟶ X.homologicalPageX s r h p q :=
  X.toPage (coreE₁Homological s) r h (p, q)

/-- The monomorphism from the object at `(p, q)` on the `r`th page to
`H_(p + q)(p - 1 ≤ p + r - 1)`. -/
noncomputable def pageToTarget : X.homologicalPageX s r h p q ⟶ X.pageTarget s r h p q :=
  X.ofPage (coreE₁Homological s) r h (p, q)

instance : Epi (X.sourceToPage s r h p q) :=
  inferInstanceAs (Epi (X.toPage (coreE₁Homological s) r h (p, q)))

instance : Mono (X.pageToTarget s r h p q) :=
  inferInstanceAs (Mono (X.ofPage (coreE₁Homological s) r h (p, q)))

/-- The object on the page is the image of `transition`. -/
theorem sourceToPage_pageToTarget :
    X.sourceToPage s r h p q ≫ X.pageToTarget s r h p q = X.transition s r h p q :=
  X.toPage_ofPage (coreE₁Homological s) r h (p, q) _

/-- The isomorphism from the object at `(p, q)` on the `r`th page to the image of `transition`. -/
noncomputable def pageIsoImagePage : X.homologicalPageX s r h p q ≅ X.imagePage s r h p q :=
  have := strongEpi_of_epi (X.sourceToPage s r h p q)
  Limits.image.isoStrongEpiMono _ _ (X.sourceToPage_pageToTarget s r h p q)

/-- The isomorphism to the image is compatible with the maps to the targets. -/
@[reassoc (attr := simp)]
theorem pageIsoImagePage_hom_ι : (X.pageIsoImagePage s r h p q).hom ≫
    Limits.image.ι (X.transition s r h p q) = X.pageToTarget s r h p q :=
  have := strongEpi_of_epi (X.sourceToPage s r h p q)
  Limits.image.isoStrongEpiMono_hom_comp_ι _ _ (X.sourceToPage_pageToTarget s r h p q)

/-- The isomorphism to the image is compatible with the maps from the sources. -/
@[reassoc (attr := simp)]
theorem sourceToPage_pageIsoImagePage_hom : X.sourceToPage s r h p q ≫
    (X.pageIsoImagePage s r h p q).hom = Limits.factorThruImage (X.transition s r h p q) := by
  rw [← cancel_mono (Limits.image.ι (X.transition s r h p q)), assoc, pageIsoImagePage_hom_ι,
    Limits.image.fac, sourceToPage_pageToTarget]

variable {r p q}

/-- The differential of a page is induced by the connecting map on the sources. -/
@[reassoc]
theorem sourceToPage_d : X.sourceToPage s r h p q ≫
    ((X.spectralSequence (coreE₁Homological s)).page r h).d (p, q) (p', q') =
      X.sourceConnecting s h hp hq ≫ X.sourceToPage s r h p' q' :=
  X.toPage_d (coreE₁Homological s) r h (homologicalShape_rel hp hq)

/-- The differential of a page is induced by the connecting map on the targets. -/
@[reassoc]
theorem d_pageToTarget : ((X.spectralSequence (coreE₁Homological s)).page r h).d (p, q) (p', q') ≫
    X.pageToTarget s r h p' q' = X.pageToTarget s r h p q ≫ X.targetConnecting s h hp hq :=
  X.d_ofPage (coreE₁Homological s) r h (homologicalShape_rel hp hq)

/-- The differentials of the pages are the differentials between the images. -/
theorem isImageDifferential_page_d : X.IsImageDifferential s h hp hq
    ((X.pageIsoImagePage s r h p q).inv ≫
      ((X.spectralSequence (coreE₁Homological s)).page r h).d (p, q) (p', q') ≫
        (X.pageIsoImagePage s r h p' q').hom) := by
  constructor
  · rw [← sourceToPage_pageIsoImagePage_hom, assoc, Iso.hom_inv_id_assoc,
      X.sourceToPage_d_assoc s h hp hq, sourceToPage_pageIsoImagePage_hom]
  · rw [assoc, assoc, pageIsoImagePage_hom_ι, X.d_pageToTarget s h hp hq,
      ← pageIsoImagePage_hom_ι, assoc, Iso.inv_hom_id_assoc]

variable (r p q)

/-- An isomorphism from the object on the next page to the homology of a short complex, whose
middle object is identified by `u` with an object on a page, is induced by the maps of `X`. -/
abbrev IsImageHomologyIso {S : ShortComplex A} (u : S.X₂ ≅ X.imagePage s r h p q)
    (φ : X.imagePage s (r + 1) (by lia) p q ≅ S.homology) : Prop :=
  ShortComplex.IsInducedHomologyIso u
    (X.nextSource s r h p q ≫ Limits.factorThruImage (X.transition s r h p q))
    (Limits.image.ι (X.transition s r h p q) ≫ X.nextTarget s r h p q)
    (Limits.factorThruImage (X.transition s (r + 1) (by lia) p q))
    (Limits.image.ι (X.transition s (r + 1) (by lia) p q)) φ

/-- A spectral sequence `S`, whose objects are identified by `u` with the images, is associated to
`X` if its differentials are induced by the connecting maps and its structure isomorphisms are
induced by the maps of `X`. -/
@[expose] def IsAssociated (S : SpectralSequence A homologicalShape 1)
    (u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ X.imagePage s r h p q) : Prop :=
  (∀ (r : ℤ) (h : 1 ≤ r) (p q p' q' : ℤ) (hp : p' = p - r) (hq : q' = q + r - 1),
    X.IsImageDifferential s h hp hq
      ((u r h p q).inv ≫ (S.page r h).d (p, q) (p', q') ≫ (u r h p' q').hom)) ∧
  ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), X.IsImageHomologyIso s r h p q (S := (S.page r h).sc (p, q))
    (u r h p q) ((u (r + 1) (by lia) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm)

/-- The homology of a page, formed with any two differentials into and out of `(p, q)`, is the next
page, and exactly one isomorphism is induced by the maps of `X`. -/
theorem existsUnique_isImageHomologyIso {p₀ q₀ p₁ q₁ : ℤ} (hp : p = p₀ - r) (hq : q = q₀ + r - 1)
    (hp₁ : p₁ = p - r) (hq₁ : q₁ = q + r - 1) {S : ShortComplex A}
    (v : S.X₁ ≅ X.imagePage s r h p₀ q₀) (u : S.X₂ ≅ X.imagePage s r h p q)
    (w : S.X₃ ≅ X.imagePage s r h p₁ q₁) {d₀ d}
    (hd₀ : X.IsImageDifferential s h hp hq d₀) (hd : X.IsImageDifferential s h hp₁ hq₁ d)
    (hf : S.f ≫ u.hom = v.hom ≫ d₀) (hg : S.g ≫ w.hom = u.hom ≫ d) :
    ∃! φ, X.IsImageHomologyIso s r h p q u φ := by
  obtain ⟨φ, hφ⟩ := X.exists_isInducedHomologyIso (coreE₁Homological s) r h
    (homologicalShape_rel hp hq) (homologicalShape_rel hp₁ hq₁) (r + 1) rfl
    (homMk₁ (homOfLE (s.monotone (by lia))) (𝟙 _)) (homMk₁ (𝟙 _) (homOfLE (s.monotone (by lia))))
  have key : ShortComplex.IsInducedHomologyIso (Iso.refl _)
    (X.nextSource s r h p q ≫ X.sourceToPage s r h p q)
    (X.pageToTarget s r h p q ≫ X.nextTarget s r h p q)
    (X.sourceToPage s (r + 1) (by lia) p q) (X.pageToTarget s (r + 1) (by lia) p q) φ := hφ
  let D := (X.spectralSequence (coreE₁Homological s)).page r h
  obtain rfl := (X.existsUnique_isImageDifferential s h hp hq).unique hd₀
    (X.isImageDifferential_page_d s h hp hq)
  obtain rfl := (X.existsUnique_isImageDifferential s h hp₁ hq₁).unique hd
    (X.isImageDifferential_page_d s h hp₁ hq₁)
  let e : D.sc' (p₀, q₀) (p, q) (p₁, q₁) ≅ S :=
    ShortComplex.isoMk (X.pageIsoImagePage s r h p₀ q₀ ≪≫ v.symm)
      (X.pageIsoImagePage s r h p q ≪≫ u.symm) (X.pageIsoImagePage s r h p₁ q₁ ≪≫ w.symm)
      (by
        rw [← cancel_mono u.hom, assoc, hf]
        simp [D])
      (by
        rw [← cancel_mono w.hom, assoc, hg]
        simp [D])
  have hu : e.hom.τ₂ ≫ u.hom = (X.pageIsoImagePage s r h p q).hom := by simp [e]
  have H : X.IsImageHomologyIso s r h p q u _ :=
    ((key.postcomp (X.pageIsoImagePage s r h p q) ?_ ?_ (id_comp _)).ofIso e hu).precomp
      (X.pageIsoImagePage s (r + 1) (by lia) p q).symm (t' := Limits.factorThruImage _)
      (i' := Limits.image.ι _) ?_ ?_
  · exact ⟨_, H, fun φ' h' ↦ h'.unique H⟩
  · simp
  · simp
  · simp [← sourceToPage_pageIsoImagePage_hom]
  · simp [Iso.inv_comp_eq]

/-- Every spectral object has an associated homological spectral sequence. -/
theorem exists_isAssociated : ∃ S u, X.IsAssociated s S u := by
  let D (r : ℤ) (h : 1 ≤ r) := (X.spectralSequence (coreE₁Homological s)).page r h
  have key (r : ℤ) (h : 1 ≤ r) (i : ℤ × ℤ) : ∃ φ, X.IsImageHomologyIso s r h i.1 i.2
      (S := (D r h).sc i) (X.pageIsoImagePage s r h i.1 i.2) φ := by
    have h₀ : (homologicalShape r).Rel (i - (-r, r - 1)) i := by simp
    have h₁ : (homologicalShape r).Rel i (i + (-r, r - 1)) := rfl
    have e₀ := (homologicalShape r).prev_eq' h₀
    have e₁ := (homologicalShape r).next_eq' h₁
    have a₀ := congrArg _root_.Prod.fst e₀
    have b₀ := congrArg _root_.Prod.snd e₀
    have a₁ := congrArg _root_.Prod.fst e₁
    have b₁ := congrArg _root_.Prod.snd e₁
    dsimp at a₀ b₀ a₁ b₁
    have hp : i.1 = ((homologicalShape r).prev i).1 - r := by lia
    have hq : i.2 = ((homologicalShape r).prev i).2 + r - 1 := by lia
    have hp₁ : ((homologicalShape r).next i).1 = i.1 - r := by lia
    have hq₁ : ((homologicalShape r).next i).2 = i.2 + r - 1 := by lia
    exact (X.existsUnique_isImageHomologyIso s r h i.1 i.2 hp hq hp₁ hq₁ (S := (D r h).sc i)
      (X.pageIsoImagePage s r h _ _) (X.pageIsoImagePage s r h _ _) (X.pageIsoImagePage s r h _ _)
      (X.isImageDifferential_page_d s h hp hq) (X.isImageDifferential_page_d s h hp₁ hq₁)
      (Iso.hom_inv_id_assoc _ _).symm (Iso.hom_inv_id_assoc _ _).symm).exists
  let S : SpectralSequence A homologicalShape 1 :=
    { page := D
      iso r r' i hrr' h := by
        subst hrr'
        exact (key r h i).choose.symm ≪≫ (X.pageIsoImagePage s (r + 1) (by lia) i.1 i.2).symm }
  refine ⟨S, X.pageIsoImagePage s, fun r h p q p' q' hp hq ↦ X.isImageDifferential_page_d s h hp hq,
    fun r h p q ↦ ?_⟩
  have e : (X.pageIsoImagePage s (r + 1) (by lia) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm =
      (key r h (p, q)).choose :=
    Iso.ext (Iso.inv_hom_id_assoc _ _)
  rw [e]
  exact (key r h (p, q)).choose_spec

/-- On the first page the map from the source to the image is an isomorphism. So the object at
`(p, q)` is `H_(p + q)(p - 1 ≤ p)`. -/
theorem isIso_factorThruImage_transition_one :
    IsIso (Limits.factorThruImage (X.transition s 1 le_rfl p q)) := by
  have : IsIso (X.transition s 1 le_rfl p q) := by
    refine ⟨(X.H _).map (homMk₁ (homOfLE (s.monotone (by lia))) (homOfLE (s.monotone (by lia)))),
      ?_, ?_⟩ <;>
    exact ((X.H _).map_comp _ _).symm.trans
      ((congrArg (X.H _).map (Subsingleton.elim _ (𝟙 _))).trans ((X.H _).map_id _))
  have : Mono (Limits.factorThruImage (X.transition s 1 le_rfl p q) ≫
      Limits.image.ι (X.transition s 1 le_rfl p q)) := by
    rw [Limits.image.fac]; infer_instance
  have := mono_of_mono (Limits.factorThruImage (X.transition s 1 le_rfl p q)) (Limits.image.ι _)
  exact isIso_of_mono_of_epi _

end Images

end CategoryTheory.Abelian.SpectralObject
