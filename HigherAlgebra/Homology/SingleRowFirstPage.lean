module

public import HigherAlgebra.Homology.ExactFirstPage
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Filtrations whose first page has one row

Let `X` be a spectral object in an abelian category, let `x 0 ≤ x 1 ≤ ⋯` be a sequence of indices
and let `b` be a lower bound. Suppose that the stage `H(b ≤ x 0)` is zero and that the layer
`H(x p ≤ x (p + 1))` is concentrated in degree `p`. Then the homology of the stage `x (n + 1)` in
degree `n` is the kernel of the boundary map from the layer `n` to the layer `n - 1`
(`mono_layerMap`, `exact_layerMap_δ`). The homology of a later stage in degree `n` is the cokernel
of the boundary map from the layer `n + 1` to the stage `n + 1` (`epi_and_exact_of_isZero_of_ne`).

If the layers with the boundary maps are a chain complex `K`, this says that the stage `n + 1` is
the object of cycles of `K` and the later stages are the homology of `K`. The last theorem gives the
corresponding isomorphism to the homology, which is determined by the cycles
(`ChainComplex.existsUnique_iso_homology`).
-/

public section

open CategoryTheory CategoryTheory.Limits
open ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

section Stages

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] (X : SpectralObject A ι)
variable {x : ℕ → ι} (hx : ∀ p, x p ≤ x (p + 1)) {b : ι} (hb : ∀ p, b ≤ x p)

variable (h₀ : ∀ n : ℤ, IsZero ((X.H n).obj (mk₁ (homOfLE (hb 0)))))
  (hl : ∀ (n : ℤ) (p : ℕ), n ≠ p → IsZero ((X.H (-n)).obj (mk₁ (homOfLE (hx p)))))
include h₀ hl

/-- The stage `p` has no homology in degrees `n ≥ p`. -/
theorem isZero_stage {n p : ℕ} (hp : p ≤ n) :
    IsZero ((X.H (-(n : ℤ))).obj (mk₁ (homOfLE (hb p)))) := by
  induction p with
  | zero => exact h₀ _
  | succ p ih =>
    exact (X.exact₂ (homOfLE (hb p)) (homOfLE (hx p)) _ rfl (-(n : ℤ))).isZero_of_both_isZero
      (ih (by omega)) (hl _ _ (by omega))

/-- The homology of the stage `n + 1` in degree `n` is a subobject of the homology of the
layer `n`. -/
theorem mono_layerMap (n : ℕ) : Mono (layerMap X (-(n : ℤ)) (hb n) (hx n)) :=
  (X.exact₂ (homOfLE (hb n)) (homOfLE (hx n)) _ rfl (-(n : ℤ))).mono_g
    ((isZero_stage X hx hb h₀ hl le_rfl).eq_of_src _ _)

omit hl in
/-- The homology of the first stage is the homology of the layer `0`. -/
theorem isIso_layerMap_zero (n : ℤ) : IsIso (layerMap X n (hb 0) (hx 0)) := by
  have : Mono (layerMap X n (hb 0) (hx 0)) :=
    (X.exact₂ (homOfLE (hb 0)) (homOfLE (hx 0)) _ rfl n).mono_g ((h₀ _).eq_of_src _ _)
  have : Epi (layerMap X n (hb 0) (hx 0)) :=
    (X.exact₃ (homOfLE (hb 0)) (homOfLE (hx 0)) _ rfl n (n + 1)).epi_f ((h₀ _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The homology of the stage `n + 2` in degree `n + 1` is the kernel of the boundary map between
two layers. -/
theorem exact_layerMap_δ (n : ℕ) (hn : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ)) :
    ∃ h : layerMap X (-((n + 1 : ℕ) : ℤ)) (hb (n + 1)) (hx (n + 1)) ≫
        X.δ (homOfLE (hx n)) (homOfLE (hx (n + 1))) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) hn = 0,
      (ShortComplex.mk _ _ h).Exact := by
  have := mono_layerMap X hx hb h₀ hl n
  have e := X.exact₃ (homOfLE (hb (n + 1))) (homOfLE (hx (n + 1))) _ rfl _ _ hn
  have h := δ_layerMap X (hb n) (hx n) (hx (n + 1)) _ _ hn
  have h' : layerMap X (-((n + 1 : ℕ) : ℤ)) (hb (n + 1)) (hx (n + 1)) ≫
        X.δ (homOfLE (hx n)) (homOfLE (hx (n + 1))) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) hn = 0 := by
    rw [← h]
    exact (X.zero₃_assoc _ _ _ rfl _ _ hn _).trans zero_comp
  exact ⟨h', (ShortComplex.exact_comp_mono_iff h).1 e⟩

omit h₀ in
/-- The later stages in degree `n` are the cokernel of the boundary map. -/
theorem epi_and_exact_of_isZero_of_ne (n : ℕ) (hn : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ)) {N : ℕ}
    (hN : n + 2 ≤ N) :
    Epi (stageMap X (-(n : ℤ)) (hb (n + 1)) (monotone_nat_of_le_succ hx (by omega : n + 1 ≤ N))) ∧
      ∃ h : X.δ (homOfLE (hb (n + 1))) (homOfLE (hx (n + 1))) _ _ hn ≫
          stageMap X (-(n : ℤ)) (hb (n + 1))
            (monotone_nat_of_le_succ hx (by omega : n + 1 ≤ N)) = 0,
        (ShortComplex.mk _ _ h).Exact := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨(X.exact₂ (homOfLE (hb (n + 1))) (homOfLE (hx (n + 1))) _ rfl (-(n : ℤ))).epi_f
      ((hl _ _ (by omega)).eq_of_tgt _ _), X.zero₁ _ _ _ _ _ _ hn, X.exact₁ _ _ _ rfl _ _ hn⟩
  | succ N hN ih =>
    obtain ⟨_, h, he⟩ := ih
    let j := stageMap X (-(n : ℤ)) (hb N) (hx N)
    have hm : Mono j := (X.exact₁ (homOfLE (hb N)) (homOfLE (hx N)) _ rfl _ _ hn).mono_g
      ((hl _ _ (by omega)).eq_of_src _ _)
    have he' : Epi j := (X.exact₂ (homOfLE (hb N)) (homOfLE (hx N)) _ rfl (-(n : ℤ))).epi_f
      ((hl _ _ (by omega)).eq_of_tgt _ _)
    have hj := stageMap_comp X (-(n : ℤ)) (hb (n + 1))
      (monotone_nat_of_le_succ hx (by omega : n + 1 ≤ N)) (hx N)
    have h' : X.δ (homOfLE (hb (n + 1))) (homOfLE (hx (n + 1))) _ _ hn ≫
        stageMap X (-(n : ℤ)) (hb (n + 1))
          (monotone_nat_of_le_succ hx (by omega : n + 1 ≤ N + 1)) = 0 := by
      rw [← hj, reassoc_of% h, zero_comp]
    exact ⟨hj ▸ epi_comp _ j, h', (ShortComplex.exact_comp_mono_iff (j := j) hj).1 he⟩

end Stages

section Homology

variable {A : Type*} [Category* A] [Abelian A]

/-- If `D` is the object of cycles in degree `n` and `P` is the quotient by the boundaries, then `P`
is isomorphic to the homology, and the isomorphism is determined by the maps. -/
theorem _root_.ChainComplex.existsUnique_iso_homology (K : ChainComplex A ℕ) (n : ℕ) {D P : A}
    {u : D ⟶ K.X n}
    {ℓ : D ⟶ P} [Mono u] [Epi ℓ] (hu : u ≫ K.d n (n - 1) = 0)
    (hk : ∀ {T : A} (t : T ⟶ K.X n), t ≫ K.d n (n - 1) = 0 → ∃ y : T ⟶ D, y ≫ u = t)
    {b : K.X (n + 1) ⟶ D} (hb : b ≫ u = K.d (n + 1) n) {hℓ : b ≫ ℓ = 0}
    (he : (ShortComplex.mk b ℓ hℓ).Exact) :
    ∃! Φ : P ≅ K.homology n, ∃ z : D ⟶ K.cycles n,
      z ≫ K.iCycles n = u ∧ z ≫ K.homologyπ n = ℓ ≫ Φ.hom := by
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => simp
    | succ n => simp
  let z : D ⟶ K.cycles n := K.liftCycles u (n - 1) hn hu
  have hz : z ≫ K.iCycles n = u := K.liftCycles_i _ _ _ _
  obtain ⟨y, hy⟩ := hk (K.iCycles n) (K.iCycles_d _ _)
  have : IsIso z := ⟨y, by rw [← cancel_mono u, Category.assoc, hy, hz, Category.id_comp],
    by rw [← cancel_mono (K.iCycles n), Category.assoc, hz, hy, Category.id_comp]⟩
  have hbz : b ≫ z = K.toCycles (n + 1) n := by
    rw [← cancel_mono (K.iCycles n), Category.assoc, hz, hb, K.toCycles_i]
  have h₁ : b ≫ z ≫ K.homologyπ n = 0 := by
    rw [reassoc_of% hbz, K.toCycles_comp_homologyπ]
  have h₂ : K.toCycles (n + 1) n ≫ inv z ≫ ℓ = 0 := by
    rw [← hbz, Category.assoc, IsIso.hom_inv_id_assoc, hℓ]
  let f : P ⟶ K.homology n := he.gIsCokernel.desc (CokernelCofork.ofπ _ h₁)
  have hf : ℓ ≫ f = z ≫ K.homologyπ n := he.gIsCokernel.fac _ WalkingParallelPair.one
  let g : K.homology n ⟶ P := (K.homologyIsCokernel (n + 1) n (by simp)).desc
    (CokernelCofork.ofπ _ h₂)
  have hg : K.homologyπ n ≫ g = inv z ≫ ℓ :=
    (K.homologyIsCokernel (n + 1) n (by simp)).fac _ WalkingParallelPair.one
  have hfg : f ≫ g = 𝟙 _ := by
    rw [← cancel_epi ℓ, reassoc_of% hf, hg, IsIso.hom_inv_id_assoc, Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by
    rw [← cancel_epi (K.homologyπ n), reassoc_of% hg, hf, IsIso.inv_hom_id_assoc, Category.comp_id]
  refine ⟨⟨f, g, hfg, hgf⟩, ⟨z, hz, hf.symm⟩, ?_⟩
  rintro Φ ⟨z', hz', h⟩
  obtain rfl : z' = z := by rw [← cancel_mono (K.iCycles n), hz, hz']
  exact Iso.ext (by rw [← cancel_epi ℓ, ← h]; exact hf.symm)

end Homology

end CategoryTheory.Abelian.SpectralObject
