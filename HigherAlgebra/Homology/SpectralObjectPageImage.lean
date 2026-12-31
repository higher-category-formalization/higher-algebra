module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-!
# The pages of the spectral sequence of a spectral object as images

Let `X` be a spectral object in an abelian category. For composable morphisms `f₁`, `f₂`, `f₃` the
object `E^n(f₁, f₂, f₃)` is the image of the map `H^n(f₁ ≫ f₂) ⟶ H^n(f₂ ≫ f₃)`. We write down the
epimorphism onto it and the monomorphism out of it for the objects on the pages of the spectral
sequence of `X`. The differentials are then induced by the connecting maps of `X`, and the
isomorphism from the homology of a page to the next page is induced by the maps of `X`.

## Main definitions

* `SpectralObject.connecting`: the connecting map of `X` for `i ≤ j` and `j' ≤ k` with `j = j'`.
* `SpectralObject.toPage`, `SpectralObject.ofPage`: the epimorphism onto an object on a page and
  the monomorphism out of it.
* `ShortComplex.IsInducedHomologyIso`: an isomorphism to the homology of a short complex is induced
  by given maps to and from the middle object.

## Main results

* `SpectralObject.toPage_ofPage`: the composite is a map of `X`.
* `SpectralObject.toPage_d`, `SpectralObject.d_ofPage`: the differentials are induced by the
  connecting maps.
* `SpectralObject.exists_isInducedHomologyIso`: the homology of a page is the next page, by an
  isomorphism that is induced by the maps of `X`.
-/

public section

namespace CategoryTheory

open Category Limits ComposableArrows

variable {C : Type*} [Category* C] [Abelian C]

namespace ShortComplex

variable {S S' : ShortComplex C} {A B E H : C}

/-- Let `u` identify the middle object of `S` with `E`, let `a : A ⟶ E` and `b : E ⟶ B`, and let
`H` have maps `t : A ⟶ H` and `i : H ⟶ B`. The isomorphism `φ` from `H` to the homology of `S` is
induced by these maps if `a` lifts to the cycles and gives `t` in the homology, and `b` descends to
the opcycles and gives `i` on the homology. -/
@[expose] def IsInducedHomologyIso (u : S.X₂ ≅ E) (a : A ⟶ E) (b : E ⟶ B) (t : A ⟶ H) (i : H ⟶ B)
    (φ : H ≅ S.homology) : Prop :=
  (∃ z : A ⟶ S.cycles, z ≫ S.iCycles ≫ u.hom = a ∧ z ≫ S.homologyπ = t ≫ φ.hom) ∧
    ∃ y : S.opcycles ⟶ B, S.pOpcycles ≫ y = u.hom ≫ b ∧ S.homologyι ≫ y = φ.inv ≫ i

namespace IsInducedHomologyIso

variable {u : S.X₂ ≅ E} {a : A ⟶ E} {b : E ⟶ B} {t : A ⟶ H} {i : H ⟶ B} {φ φ' : H ≅ S.homology}

/-- There is at most one induced isomorphism if `A ⟶ H` is an epimorphism. -/
theorem unique [Epi t] (h : IsInducedHomologyIso u a b t i φ)
    (h' : IsInducedHomologyIso u a b t i φ') : φ = φ' := by
  obtain ⟨⟨z, hz, hφ⟩, -⟩ := h
  obtain ⟨⟨z', hz', hφ'⟩, -⟩ := h'
  have e : z = z' := by
    rw [← cancel_mono S.iCycles, ← cancel_mono u.hom, assoc, assoc, hz, hz']
  ext
  rw [← cancel_epi t, ← hφ, ← hφ', e]

/-- Induced isomorphisms are compatible with isomorphisms of short complexes. -/
theorem ofIso (h : IsInducedHomologyIso u a b t i φ) (e : S ≅ S') {u' : S'.X₂ ≅ E}
    (hu : e.hom.τ₂ ≫ u'.hom = u.hom) :
    IsInducedHomologyIso u' a b t i (φ ≪≫ homologyMapIso e) := by
  obtain ⟨⟨z, hz, hφ⟩, y, hy, hφ'⟩ := h
  refine ⟨⟨z ≫ cyclesMap e.hom, ?_, ?_⟩, opcyclesMap e.inv ≫ y, ?_, ?_⟩
  · rw [assoc, cyclesMap_i_assoc, hu, hz]
  · rw [assoc, ← homologyπ_naturality, reassoc_of% hφ]; rfl
  · rw [p_opcyclesMap_assoc, hy, ← hu, ← assoc, ← assoc, ← comp_τ₂, e.inv_hom_id, id_τ₂, id_comp]
  · rw [← homologyι_naturality_assoc, hφ']; simp

/-- The object `H` can be replaced by an isomorphic object. -/
theorem precomp (h : IsInducedHomologyIso u a b t i φ) {H' : C} (e : H' ≅ H) {t' : A ⟶ H'}
    {i' : H' ⟶ B} (ht : t' ≫ e.hom = t) (hi : e.hom ≫ i = i') :
    IsInducedHomologyIso u a b t' i' (e ≪≫ φ) := by
  obtain ⟨⟨z, hz, hφ⟩, y, hy, hφ'⟩ := h
  exact ⟨⟨z, hz, by simp [hφ, ← ht]⟩, y, hy, by simp [hφ', ← hi]⟩

/-- The middle object can be replaced by an isomorphic object. -/
theorem postcomp (h : IsInducedHomologyIso u a b t i φ) {E' : C} (e : E ≅ E') {a' : A ⟶ E'}
    {b' : E' ⟶ B} (ha : a ≫ e.hom = a') (hb : e.hom ≫ b' = b) {w : S.X₂ ≅ E'}
    (hw : u.hom ≫ e.hom = w.hom) : IsInducedHomologyIso w a' b' t i φ := by
  obtain ⟨⟨z, hz, hφ⟩, y, hy, hφ'⟩ := h
  exact ⟨⟨z, by simp [← ha, ← hz, ← hw], hφ⟩, y, by simp [hy, ← hb, ← hw], hφ'⟩

/-- Homology data for `S` give an induced isomorphism. -/
theorem of_homologyData (h : S.HomologyData) (s : A ⟶ h.left.K) (m : h.right.Q ⟶ B) :
    IsInducedHomologyIso (Iso.refl _) (s ≫ h.left.i) (h.right.p ≫ m) (s ≫ h.left.π)
      (h.iso.hom ≫ h.right.ι ≫ m) h.left.homologyIso.symm := by
  refine ⟨⟨s ≫ h.left.cyclesIso.inv, by simp, by simp⟩,
    h.right.opcyclesIso.hom ≫ m, by simp, ?_⟩
  rw [h.left_homologyIso_eq_right_homologyIso_trans_iso_symm]
  simp

end IsInducedHomologyIso

end ShortComplex

namespace Abelian.SpectralObject

section

variable {ι : Type*} [Category* ι] (X : SpectralObject C ι) {i₀ i₁ i₂ i₃ i₀' i₁' i₂' i₃' : ι}
  (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (f₁₂ : i₀ ⟶ i₂) (f₂₃ : i₁ ⟶ i₃)
  (h₁₂ : f₁ ≫ f₂ = f₁₂) (h₂₃ : f₂ ≫ f₃ = f₂₃)
  (f₁' : i₀' ⟶ i₁') (f₂' : i₁' ⟶ i₂') (f₃' : i₂' ⟶ i₃') (f₁₂' : i₀' ⟶ i₂') (f₂₃' : i₁' ⟶ i₃')
  (h₁₂' : f₁' ≫ f₂' = f₁₂') (h₂₃' : f₂' ≫ f₃' = f₂₃')
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The object `E^n(f₁, f₂, f₃)` is the image of the map `H^n(f₁ ≫ f₂) ⟶ H^n(f₂ ≫ f₃)`. -/
@[reassoc]
theorem toCycles_πE_ιE_fromOpcycles (γ : mk₁ f₁₂ ⟶ mk₁ f₂₃) (h₀ : γ.app 0 = f₁)
    (h₁ : γ.app 1 = f₃) :
    X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ ≫ X.ιE f₁ f₂ f₃ n₀ n₁ n₂ ≫
      X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁ = (X.H n₁).map γ := by
  rw [πE_ιE_assoc .., toCycles_i_assoc, p_fromOpcycles, ← Functor.map_comp]
  congr 1
  ext
  · simp [h₀]
  · simp [h₁]

/-- The epimorphism `H^n(f₁ ≫ f₂) ⟶ E^n(f₁, f₂, f₃)` is natural. -/
theorem toCycles_πE_map (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ f₁' f₂' f₃') (β : mk₁ f₁₂ ⟶ mk₁ f₁₂')
    (h₀ : β.app 0 = α.app 0) (h₁ : β.app 1 = α.app 2) :
    X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ ≫
        X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ =
      (X.H n₁).map β ≫ X.toCycles f₁' f₂' f₁₂' h₁₂' n₁ ≫ X.πE f₁' f₂' f₃' n₀ n₁ n₂ := by
  rw [X.πE_map f₁ f₂ f₃ f₁' f₂' f₃' α _ n₀ n₁ n₂ rfl,
    X.toCycles_cyclesMap_assoc f₁ f₂ f₁' f₂' f₁₂ h₁₂ f₁₂' h₁₂' _ β n₁ h₀ h₁]

/-- The monomorphism `E^n(f₁, f₂, f₃) ⟶ H^n(f₂ ≫ f₃)` is natural. -/
theorem map_ιE_fromOpcycles (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ f₁' f₂' f₃') (β : mk₁ f₂₃ ⟶ mk₁ f₂₃')
    (h₀ : β.app 0 = α.app 1) (h₁ : β.app 1 = α.app 3) :
    X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ ≫ X.ιE f₁' f₂' f₃' n₀ n₁ n₂ ≫
        X.fromOpcycles f₂' f₃' f₂₃' h₂₃' n₁ =
      X.ιE f₁ f₂ f₃ n₀ n₁ n₂ ≫ X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁ ≫ (X.H n₁).map β := by
  rw [X.map_ιE_assoc f₁ f₂ f₃ f₁' f₂' f₃' α _ n₀ n₁ n₂ rfl,
    X.opcyclesMap_fromOpcycles f₂ f₃ f₂' f₃' f₂₃ h₂₃ f₂₃' h₂₃' _ β n₁ h₀ h₁]

end

variable {ι : Type*} [Preorder ι] (X : SpectralObject C ι)

/-- The connecting map `H^n(j' ≤ k) ⟶ H^(n+1)(i ≤ j)` of a spectral object, where `j` and `j'` are
equal. -/
@[expose] def connecting {i j j' k : ι} (hij : i ≤ j) (hjk : j' ≤ k) (h : j = j') (n n' : ℤ)
    (hn : n + 1 = n') :
    (X.H n).obj (mk₁ (homOfLE hjk)) ⟶ (X.H n').obj (mk₁ (homOfLE hij)) :=
  (X.H n).map (homMk₁ (homOfLE h.ge) (𝟙 k) :
      mk₁ (homOfLE hjk) ⟶ mk₁ (homOfLE (h.le.trans hjk))) ≫
    X.δ (homOfLE hij) (homOfLE (h.le.trans hjk)) n n' hn

/-- If the two middle elements are the same, then `connecting` is the connecting map of `X`. -/
theorem connecting_rfl {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (n n' : ℤ) (hn : n + 1 = n') :
    X.connecting hij hjk rfl n n' hn = X.δ (homOfLE hij) (homOfLE hjk) n n' hn :=
  (congrArg (· ≫ _) ((congrArg (X.H n).map (by ext <;> rfl)).trans
    ((X.H n).map_id (mk₁ (homOfLE hjk))))).trans (id_comp _)

/-- The connecting maps are natural. -/
theorem map_connecting {i j j' k i₁ j₁ j₁' k₁ : ι} {hij : i ≤ j} {hjk : j' ≤ k} {h : j = j'}
    {hij₁ : i₁ ≤ j₁} {hjk₁ : j₁' ≤ k₁} {h₁ : j₁ = j₁'} {n n' : ℤ} (hn : n + 1 = n')
    (α : mk₁ (homOfLE hij) ⟶ mk₁ (homOfLE hij₁)) (β : mk₁ (homOfLE hjk) ⟶ mk₁ (homOfLE hjk₁)) :
    (X.H n).map β ≫ X.connecting hij₁ hjk₁ h₁ n n' hn =
      X.connecting hij hjk h n n' hn ≫ (X.H n').map α := by
  subst h h₁
  rw [connecting_rfl, connecting_rfl]
  exact X.δ_naturality _ _ _ _ α β n n' (Subsingleton.elim _ _) hn

/-- The composite of two connecting maps is zero. -/
theorem connecting_connecting {i j j' k k' l : ι} (hij : i ≤ j) (hjk : j' ≤ k) (hkl : k' ≤ l)
    (h : j = j') (h' : k = k') {n n' n'' : ℤ} (hn : n + 1 = n') (hn' : n' + 1 = n'') :
    X.connecting hjk hkl h' n n' hn ≫ X.connecting hij hjk h n' n'' hn' = 0 := by
  subst h h'
  rw [connecting_rfl, connecting_rfl]
  exact X.δ_δ _ _ _ n n' n'' hn hn'

section Page

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} (data : SpectralSequenceDataCore ι c r₀)
  [X.HasSpectralSequence data] (r : ℤ) (hr : r₀ ≤ r) (pq : κ)

/-- The map from `H^n(i₀ ≤ i₂)` to an object on the `r`th page, where `n` is the degree of the
position `pq`. The object is the image of `H^n(i₀ ≤ i₂) ⟶ H^n(i₁ ≤ i₃)`. -/
noncomputable def toPage :
    (X.H (data.deg pq)).obj (mk₁ (homOfLE ((data.le₀₁ r pq hr).trans (data.le₁₂ pq)))) ⟶
      ((X.spectralSequence data).page r hr).X pq :=
  X.toCycles (homOfLE (data.le₀₁ r pq hr)) (homOfLE (data.le₁₂ pq)) _ rfl _ ≫
    X.πE _ _ (homOfLE (data.le₂₃ r pq hr)) (data.deg pq - 1) _ (data.deg pq + 1) ≫
      (X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl).inv

/-- The map from an object on the `r`th page to `H^n(i₁ ≤ i₃)`, where `n` is the degree of the
position `pq`. The object is the image of `H^n(i₀ ≤ i₂) ⟶ H^n(i₁ ≤ i₃)`. -/
noncomputable def ofPage :
    ((X.spectralSequence data).page r hr).X pq ⟶
      (X.H (data.deg pq)).obj (mk₁ (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r pq hr)))) :=
  (X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl).hom ≫
    X.ιE (homOfLE (data.le₀₁ r pq hr)) _ _ (data.deg pq - 1) _ (data.deg pq + 1) ≫
      X.fromOpcycles (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr)) _ rfl _

instance : Epi (X.toPage data r hr pq) := by
  unfold toPage; infer_instance

instance : Mono (X.ofPage data r hr pq) := by
  unfold ofPage; infer_instance

/-- An object on a page is the image of `H^n(i₀ ≤ i₂) ⟶ H^n(i₁ ≤ i₃)`. -/
@[reassoc]
theorem toPage_ofPage (γ : mk₁ (homOfLE ((data.le₀₁ r pq hr).trans (data.le₁₂ pq))) ⟶
      mk₁ (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r pq hr)))) :
    X.toPage data r hr pq ≫ X.ofPage data r hr pq = (X.H _).map γ := by
  rw [toPage, ofPage, assoc, assoc, Iso.inv_hom_id_assoc]
  exact X.toCycles_πE_ιE_fromOpcycles _ _ _ _ _ _ _ _ _ _ (by lia) rfl γ (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- `toPage` does not depend on the names of the indices. -/
private theorem toCycles_πE_pageXIso_inv {i₀ i₁ i₂ i₃ : ι} (h₀ : i₀ = data.i₀ r pq)
    (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq) (f₁ : i₀ ⟶ i₁)
    (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (n₀ n₂ : ℤ) (hn₁ : n₀ + 1 = data.deg pq)
    (hn₂ : data.deg pq + 1 = n₂) (α : mk₁ (f₁ ≫ f₂) ⟶
      mk₁ (homOfLE ((data.le₀₁ r pq hr).trans (data.le₁₂ pq)))) :
    X.toCycles f₁ f₂ _ rfl _ ≫ X.πE f₁ f₂ f₃ n₀ _ n₂ hn₁ hn₂ ≫
        (X.spectralSequencePageXIso data r hr pq _ _ _ _ h₀ h₁ h₂ h₃ _ _ _ rfl hn₁ hn₂).inv =
      (X.H _).map α ≫ X.toPage data r hr pq := by
  obtain rfl : n₀ = data.deg pq - 1 := by lia
  subst h₀ h₁ h₂ h₃ hn₂
  exact ((congrArg (· ≫ _) ((congrArg (X.H _).map (Subsingleton.elim α (𝟙 _))).trans
    ((X.H _).map_id _))).trans (id_comp _)).symm

/-- `ofPage` does not depend on the names of the indices. -/
private theorem pageXIso_hom_ιE_fromOpcycles {i₀ i₁ i₂ i₃ : ι} (h₀ : i₀ = data.i₀ r pq)
    (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq) (f₁ : i₀ ⟶ i₁)
    (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (n₀ n₂ : ℤ) (hn₁ : n₀ + 1 = data.deg pq)
    (hn₂ : data.deg pq + 1 = n₂) (β : mk₁ (f₂ ≫ f₃) ⟶
      mk₁ (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r pq hr)))) :
    (X.spectralSequencePageXIso data r hr pq _ _ _ _ h₀ h₁ h₂ h₃ _ _ _ rfl hn₁ hn₂).hom ≫
        X.ιE f₁ f₂ f₃ n₀ _ n₂ hn₁ hn₂ ≫ X.fromOpcycles f₂ f₃ _ rfl _ ≫ (X.H _).map β =
      X.ofPage data r hr pq := by
  obtain rfl : n₀ = data.deg pq - 1 := by lia
  subst h₀ h₁ h₂ h₃ hn₂
  rw [show (X.H _).map β = 𝟙 _ from
    (congrArg (X.H _).map (Subsingleton.elim β (𝟙 _))).trans ((X.H _).map_id _), comp_id]
  rfl

variable {pq} {pq' : κ} (h : (c r).Rel pq pq')

/-- The differential of a page is induced by the connecting map on the sources. -/
@[reassoc]
theorem toPage_d :
    X.toPage data r hr pq ≫ ((X.spectralSequence data).page r hr).d pq pq' =
      X.connecting _ _ (data.hc₀₂ r pq pq' h hr).symm _ _ (data.hc r pq pq' h hr) ≫
        X.toPage data r hr pq' := by
  have e₂ := data.hc₀₂ r pq pq' h hr
  have e₃ := data.hc₁₃ r pq pq' h hr
  let f₁ := homOfLE (data.le₀₁ r pq' hr)
  let f₂ := homOfLE ((data.le₁₂ pq').trans e₂.ge)
  let f₃ := homOfLE (data.le₀₁ r pq hr)
  let f₄ := homOfLE (data.le₁₂ pq)
  let f₅ := homOfLE (data.le₂₃ r pq hr)
  let α : mk₁ (f₁ ≫ f₂) ⟶ mk₁ (homOfLE ((data.le₀₁ r pq' hr).trans (data.le₁₂ pq'))) :=
    homMk₁ (𝟙 _) (homOfLE e₂.le)
  have e := X.toCycles_πE_pageXIso_inv data r hr pq rfl rfl rfl rfl f₃ f₄ f₅ (data.deg pq - 1) _
    (by lia) (data.hc r pq pq' h hr) (𝟙 _)
  replace e := e.trans ((congrArg (· ≫ _) ((X.H _).map_id _)).trans (id_comp _))
  rw [← e, X.spectralSequence_page_d_eq data r hr pq pq' h f₁ f₂ f₃ f₄ f₅ rfl rfl rfl rfl rfl rfl
    (data.deg pq - 1) _ (data.deg pq') (data.deg pq' + 1) rfl (by lia) (data.hc r pq pq' h hr) rfl,
    assoc, assoc, Iso.inv_hom_id_assoc,
    X.toCycles_πE_d_assoc f₁ f₂ f₃ f₄ f₅ (f₁ ≫ f₂) rfl _ rfl _ _ _ _ _ _ _,
    X.toCycles_πE_pageXIso_inv data r hr pq' rfl rfl e₂ e₃ f₁ f₂ f₃ _ _ _ _ α, ← assoc]
  congr 1
  have key := X.map_connecting (h := rfl) (h₁ := e₂.symm) (hij := leOfHom (f₁ ≫ f₂))
    (hjk := leOfHom (f₃ ≫ f₄)) (data.hc r pq pq' h hr) α (𝟙 _)
  rw [connecting_rfl] at key
  exact key.symm.trans ((congrArg (· ≫ _) ((X.H _).map_id _)).trans (id_comp _))

/-- The differential of a page is induced by the connecting map on the targets. -/
@[reassoc]
theorem d_ofPage :
    ((X.spectralSequence data).page r hr).d pq pq' ≫ X.ofPage data r hr pq' =
      X.ofPage data r hr pq ≫
        X.connecting _ _ (data.hc₁₃ r pq pq' h hr).symm _ _ (data.hc r pq pq' h hr) := by
  have e₂ := data.hc₀₂ r pq pq' h hr
  have e₃ := data.hc₁₃ r pq pq' h hr
  let f₁ := homOfLE (data.le₀₁ r pq' hr)
  let f₂ := homOfLE ((data.le₁₂ pq').trans e₂.ge)
  let f₃ := homOfLE (data.le₀₁ r pq hr)
  let f₄ := homOfLE (data.le₁₂ pq)
  let f₅ := homOfLE (data.le₂₃ r pq hr)
  let β : mk₁ (f₂ ≫ f₃) ⟶ mk₁ (homOfLE ((data.le₁₂ pq').trans (data.le₂₃ r pq' hr))) :=
    homMk₁ (𝟙 _) (homOfLE e₃.le)
  have e := X.pageXIso_hom_ιE_fromOpcycles data r hr pq rfl rfl rfl rfl f₃ f₄ f₅ (data.deg pq - 1) _
    (by lia) (data.hc r pq pq' h hr) (𝟙 _)
  rw [show (X.H (data.deg pq)).map (𝟙 (mk₁ (f₄ ≫ f₅))) = 𝟙 _ from (X.H _).map_id _, comp_id] at e
  rw [← e, X.spectralSequence_page_d_eq data r hr pq pq' h f₁ f₂ f₃ f₄ f₅ rfl rfl rfl rfl rfl rfl
    (data.deg pq - 1) _ (data.deg pq') (data.deg pq' + 1) rfl (by lia) (data.hc r pq pq' h hr) rfl,
    ← X.pageXIso_hom_ιE_fromOpcycles data r hr pq' rfl rfl e₂ e₃ f₁ f₂ f₃ (data.deg pq)
      (data.deg pq' + 1) (data.hc r pq pq' h hr) rfl β]
  simp only [assoc, Iso.inv_hom_id_assoc]
  rw [X.d_ιE_fromOpcycles_assoc f₁ f₂ f₃ f₄ f₅ (f₂ ≫ f₃) rfl _ rfl (f₄ ≫ f₅) rfl _ _ _ _ _ _ _]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  have key := X.map_connecting (h := rfl) (h₁ := e₃.symm) (hij := leOfHom (f₂ ≫ f₃))
    (hjk := leOfHom (f₄ ≫ f₅)) (data.hc r pq pq' h hr) β (𝟙 _)
  rw [connecting_rfl] at key
  exact key.symm.trans ((congrArg (· ≫ _) ((X.H _).map_id _)).trans (id_comp _))

include h in
/-- The homology of the `r`th page at `pq'` is the object at `pq'` on the next page. The isomorphism
is induced by the maps `H^n(i₀' ≤ i₂) ⟶ H^n(i₀ ≤ i₂)` and `H^n(i₁ ≤ i₃) ⟶ H^n(i₁ ≤ i₃')`, where
`i₀'` and `i₃'` belong to the next page. -/
theorem exists_isInducedHomologyIso {pq'' : κ} (h' : (c r).Rel pq' pq'') (r' : ℤ)
    (hrr' : r + 1 = r')
    (α : mk₁ (homOfLE ((data.le₀₁ r' pq' (by lia)).trans (data.le₁₂ pq'))) ⟶
      mk₁ (homOfLE ((data.le₀₁ r pq' hr).trans (data.le₁₂ pq'))))
    (β : mk₁ (homOfLE ((data.le₁₂ pq').trans (data.le₂₃ r pq' hr))) ⟶
      mk₁ (homOfLE ((data.le₁₂ pq').trans (data.le₂₃ r' pq' (by lia))))) :
    ∃ φ, ShortComplex.IsInducedHomologyIso
      (S := ((X.spectralSequence data).page r hr).sc' pq pq' pq'') (Iso.refl _)
      ((X.H _).map α ≫ X.toPage data r hr pq') (X.ofPage data r hr pq' ≫ (X.H _).map β)
      (X.toPage data r' (by lia) pq') (X.ofPage data r' (by lia) pq') φ := by
  have hd := data.hc r pq pq' h hr
  have hd' := data.hc r pq' pq'' h' hr
  have e₀ := data.hc₀₂ r pq pq' h hr
  have e₁ := data.hc₁₃ r pq pq' h hr
  have e₂ := data.i₃_next r r' pq pq' h hrr' hr
  have e₀' := data.i₀_prev r r' pq' pq'' h' hrr' hr
  have e₁' := data.hc₀₂ r pq' pq'' h' hr
  have e₂' := data.hc₁₃ r pq' pq'' h' hr
  let f₁ := homOfLE ((data.le₀₁ r pq'' hr).trans e₀'.ge)
  let f₂ := homOfLE (data.i₀_le r r' pq')
  let f₃ := homOfLE (data.le₀₁ r pq' hr)
  let f₄ := homOfLE (data.le₁₂ pq')
  let f₅ := homOfLE (data.le₂₃ r pq' hr)
  let f₆ := homOfLE (data.i₃_le r r' pq')
  let f₇ := homOfLE (e₂.le.trans (data.le₂₃ r pq hr))
  let u := X.spectralSequencePageXIso data r hr pq' _ _ _ _ rfl rfl rfl rfl _ _ _ rfl hd hd'
  let v := X.spectralSequencePageXIso data r' (by lia) pq' _ _ _ _ rfl rfl rfl rfl _ _ _ rfl hd hd'
  let e : ((X.spectralSequence data).page r hr).sc' pq pq' pq'' ≅
      X.dShortComplex f₁ f₂ f₃ f₄ f₅ f₆ f₇ (data.deg pq - 1) _ _ _ (data.deg pq'' + 1) (by lia)
        hd hd' rfl :=
    ShortComplex.isoMk
      (X.spectralSequencePageXIso data r hr pq _ _ _ _ e₀.symm e₁.symm e₂ rfl _ _ _ rfl) u
      (X.spectralSequencePageXIso data r hr pq'' _ _ _ _ rfl e₀' e₁' e₂' _ _ _ rfl)
      ((Iso.eq_comp_inv _).1 ((X.spectralSequence_page_d_eq data r hr pq pq' h f₃ f₄ f₅ f₆ f₇ rfl
        rfl e₀.symm e₁.symm e₂ rfl (data.deg pq - 1) _ _ _ rfl (by lia) hd hd').trans
          (assoc _ _ _).symm)).symm
      ((Iso.eq_comp_inv _).1 ((X.spectralSequence_page_d_eq data r hr pq' pq'' h' f₁ f₂ f₃ f₄ f₅
        rfl e₀' rfl rfl rfl rfl _ _ _ (data.deg pq'' + 1) rfl hd hd' rfl).trans
          (assoc _ _ _).symm)).symm
  let D := X.dHomologyData f₁ f₂ f₃ f₄ f₅ f₆ f₇ _ rfl _ rfl (data.deg pq - 1) _ _ _
    (data.deg pq'' + 1) (by lia) hd hd' rfl
  have hu : e.symm.hom.τ₂ ≫ u.hom = (Iso.refl _).hom := u.inv_hom_id
  have key := ShortComplex.IsInducedHomologyIso.of_homologyData D
    (X.toCycles (f₂ ≫ f₃) f₄ _ rfl _ ≫ X.πE _ _ f₅ _ _ _ hd hd')
    (X.ιE f₃ _ _ _ _ _ hd hd' ≫ X.fromOpcycles f₄ (f₅ ≫ f₆) _ rfl _)
  have id₁ {x : ComposableArrows ι 1} {Z : C} (g : (X.H (data.deg pq')).obj x ⟶ Z) :
      (X.H _).map (𝟙 x) ≫ g = g := (congrArg (· ≫ g) ((X.H _).map_id x)).trans (id_comp g)
  have id₂ (x : ComposableArrows ι 1) : (X.H (data.deg pq')).map (𝟙 x) = 𝟙 _ := (X.H _).map_id x
  have eu : X.toCycles f₃ f₄ _ rfl _ ≫ X.πE f₃ f₄ f₅ _ _ _ hd hd' ≫ u.inv =
      X.toPage data r hr pq' :=
    (X.toCycles_πE_pageXIso_inv data r hr pq' rfl rfl rfl rfl _ _ _ _ _ _ _ (𝟙 _)).trans (id₁ _)
  have ev : X.toCycles (f₂ ≫ f₃) f₄ _ rfl _ ≫ X.πE (f₂ ≫ f₃) f₄ (f₅ ≫ f₆) _ _ _ hd hd' ≫ v.inv =
      X.toPage data r' (by lia) pq' :=
    (X.toCycles_πE_pageXIso_inv data r' (by lia) pq' rfl rfl rfl rfl _ _ _ _ _ _ _ (𝟙 _)).trans
      (id₁ _)
  have ou : u.hom ≫ X.ιE f₃ f₄ f₅ _ _ _ hd hd' ≫ X.fromOpcycles f₄ f₅ _ rfl _ =
      X.ofPage data r hr pq' := by
    have := X.pageXIso_hom_ιE_fromOpcycles data r hr pq' rfl rfl rfl rfl f₃ f₄ f₅ _ _ hd hd' (𝟙 _)
    rwa [id₂, comp_id] at this
  have ov : v.hom ≫ X.ιE (f₂ ≫ f₃) f₄ (f₅ ≫ f₆) _ _ _ hd hd' ≫ X.fromOpcycles f₄ _ _ rfl _ =
      X.ofPage data r' (by lia) pq' := by
    have := X.pageXIso_hom_ιE_fromOpcycles data r' (by lia) pq' rfl rfl rfl rfl (f₂ ≫ f₃) f₄
      (f₅ ≫ f₆) _ _ hd hd' (𝟙 _)
    rwa [id₂, comp_id] at this
  refine ⟨_, ((key.ofIso e.symm hu).postcomp u.symm (w := Iso.refl _) ?_ ?_
    u.hom_inv_id).precomp v ?_ ?_⟩
  · have := X.toCycles_πE_map (f₂ ≫ f₃) f₄ f₅ _ rfl f₃ f₄ f₅ _ rfl _ _ _ hd hd'
      (fourδ₁Toδ₀ f₂ f₃ f₄ f₅ _ rfl) α (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [← eu]
    refine (congrArg (· ≫ u.inv) ((assoc _ _ _).trans this)).trans ?_
    simp only [assoc]
  · have := X.map_ιE_fromOpcycles f₃ f₄ f₅ _ rfl f₃ f₄ (f₅ ≫ f₆) _ rfl _ _ _ hd hd'
      (fourδ₄Toδ₃ f₃ f₄ f₅ f₆ _ rfl) β (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    refine Eq.trans (?_ : u.inv ≫ X.ofPage data r hr pq' ≫ (X.H _).map β = _) this.symm
    rw [← ou, assoc, assoc, u.inv_hom_id_assoc]
  · have := X.toCycles_πE_map (f₂ ≫ f₃) f₄ f₅ _ rfl (f₂ ≫ f₃) f₄ (f₅ ≫ f₆) _ rfl _ _ _ hd hd'
      (fourδ₄Toδ₃ _ f₄ f₅ f₆ _ rfl) (𝟙 _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [id₁] at this
    refine Eq.trans (?_ : X.toPage data r' _ pq' ≫ v.hom = X.toCycles (f₂ ≫ f₃) f₄ _ rfl _ ≫
      X.πE (f₂ ≫ f₃) f₄ (f₅ ≫ f₆) _ _ _ hd hd') (this.symm.trans (assoc _ _ _).symm)
    rw [← ev]
    simp only [assoc, v.inv_hom_id]
    exact congrArg (_ ≫ ·) (comp_id _)
  · have := X.map_ιE_fromOpcycles (f₂ ≫ f₃) f₄ (f₅ ≫ f₆) _ rfl f₃ f₄ (f₅ ≫ f₆) _ rfl _ _ _ hd hd'
      (fourδ₁Toδ₀ f₂ f₃ f₄ _ _ rfl) (𝟙 _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [id₂, comp_id] at this
    exact (congrArg (v.hom ≫ ·) ((id_comp _).trans this)).trans ov

end Page

end Abelian.SpectralObject

end CategoryTheory
