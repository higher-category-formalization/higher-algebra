module

public import HigherAlgebra.Homology.SingleRowFirstPage
public import HigherAlgebra.Homology.SpectralObjectPageImage

/-!
# Spectral objects whose first page is given by chain complexes

Let `X` be a spectral object in an abelian category with a filtration. The layers in the total
degrees `p + q` for a fixed `q` and the boundary maps between them are a row of the first page. We
suppose that isomorphisms from the rows to chain complexes `K q` are given (`IsFirstPageRow`), and
state two consequences for the homology of a stage `s N` of the filtration.

* If all complexes `K q` are exact in positive degrees and the next layer is zero, then the
  homology of the stage in degree `q` is the cokernel of the last differential of `K q`
  (`isIso_cokernel_desc_of_isFirstPageRow`).
* If only the row `K 0` is not zero, then the homology of the stage in degree `n < N` is the
  homology of `K 0` (`existsUnique_iso_homology_of_isFirstPageRow`).

In both statements the homology of the stage is replaced by an isomorphic object `P`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] {X : SpectralObject A ι}
  {a a' : ℕ → ι} {h : ∀ p, a p ≤ a' p} {e : ∀ p, a' p = a (p + 1)}

/-- The rows of the first page are the chain complexes `K q`, up to the isomorphisms `t q`. -/
@[expose] def IsFirstPageRow (h : ∀ p, a p ≤ a' p) (e : ∀ p, a' p = a (p + 1)) (q : ℤ)
    (K : ChainComplex A ℕ)
    (t : ∀ p : ℕ, (X.H (-(p + q))).obj (mk₁ (homOfLE (h p))) ≅ K.X p) : Prop :=
  ∀ p : ℕ, X.connecting (h p) (h (p + 1)) (e p) (-((p + 1 : ℕ) + q)) (-(p + q)) (by lia) ≫
    (t p).hom = (t (p + 1)).hom ≫ K.d (p + 1) p

omit [Preorder ι] in
private theorem exists_lift {K : ChainComplex A ℕ} {p : ℕ} (hK : K.ExactAt (p + 1)) {T : A}
    (t : T ⟶ K.X (p + 1)) (ht : t ≫ K.d (p + 1) p = 0) :
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ K.X (p + 2)), π ≫ t = y ≫ K.d (p + 2) (p + 1) :=
  ((K.exactAt_iff' (p + 2) (p + 1) p (by simp) (by simp)).1 hK).exact_up_to_refinements t ht

/-- If the complexes `K q` are exact in positive degrees, then the first page is exact at all layers
except the lowest one. -/
theorem isExactFirstPage_of_isFirstPageRow {K : ℤ → ChainComplex A ℕ}
    {t : ∀ (q : ℤ) (p : ℕ), (X.H (-(p + q))).obj (mk₁ (homOfLE (h p))) ≅ (K q).X p}
    (ht : ∀ q, IsFirstPageRow h e q (K q) (t q)) (hK : ∀ q p, (K q).ExactAt (p + 1))
    (n₀ n₁ n₂ : ℤ) (h₀ : n₀ + 1 = n₁) (h₁ : n₁ + 1 = n₂) :
    IsExactFirstPage X (x := a) (fun p ↦ (h p).trans (e p).le) n₀ n₁ n₂ h₀ h₁ := by
  obtain rfl : a' = fun p ↦ a (p + 1) := funext e
  intro p T x hx
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, n₁ = -((p + 1 : ℕ) + q) := ⟨-n₁ - (p + 1 : ℕ), by lia⟩
  obtain rfl : n₂ = -(p + q) := by lia
  obtain rfl : n₀ = -((p + 2 : ℕ) + q) := by lia
  have e₁ := ht q p
  have e₂ := ht q (p + 1)
  rw [X.connecting_rfl] at e₁ e₂
  obtain ⟨T', π, hπ, y, hy⟩ := exists_lift (hK q p) (x ≫ (t q (p + 1)).hom) (by
    rw [Category.assoc, ← e₁, ← Category.assoc]
    exact (congrArg (· ≫ _) hx).trans zero_comp)
  refine ⟨T', π, hπ, y ≫ (t q (p + 2)).inv, ?_⟩
  rw [← cancel_mono (t q (p + 1)).hom, Category.assoc, hy, Category.assoc, Category.assoc]
  exact congrArg (y ≫ ·) ((Iso.inv_hom_id_assoc _ _).symm.trans (congrArg (_ ≫ ·) e₂.symm))

/-- If the rows of the first page are exact in positive degrees, then the homology of a stage above
the last nonzero layer is the cokernel of the last differential of the row. -/
theorem isIso_cokernel_desc_of_isFirstPageRow {b : ι} (hb : ∀ p, b ≤ a p) {K : ℤ → ChainComplex A ℕ}
    {t : ∀ (q : ℤ) (p : ℕ), (X.H (-(p + q))).obj (mk₁ (homOfLE (h p))) ≅ (K q).X p}
    (ht : ∀ q, IsFirstPageRow h e q (K q) (t q)) (hK : ∀ q p, (K q).ExactAt (p + 1)) (q : ℤ)
    {N : ℕ} (hN : 1 ≤ N) (ha : a' 0 ≤ a' N)
    (hz : IsZero ((X.H (-((0 : ℕ) + q))).obj (mk₁ (homOfLE (h N)))))
    {R P : A} {u : R ⟶ (X.H (-((0 : ℕ) + q))).obj (mk₁ (homOfLE ((hb 0).trans (h 0))))}
    (hu : IsIso u) {w : R ⟶ (K q).X 0} (hw : IsIso w)
    (huw : u ≫ layerMap X _ (hb 0) (h 0) ≫ (t q 0).hom = w)
    {ℓ : (X.H (-((0 : ℕ) + q))).obj (mk₁ (homOfLE (((hb 0).trans (h 0)).trans ha))) ⟶ P}
    (hℓ : IsIso ℓ) {v : (K q).X 0 ⟶ P}
    (hv : w ≫ v = u ≫ stageMap X _ ((hb 0).trans (h 0)) ha ≫ ℓ) :
    ∃ h₀ : (K q).d 1 0 ≫ v = 0, IsIso (cokernel.desc ((K q).d 1 0) v h₀) := by
  have hE := isExactFirstPage_of_isFirstPageRow ht hK
  have e₁ := ht q 0
  obtain rfl : a' = fun p ↦ a (p + 1) := funext e
  obtain ⟨h₁, h₂, h₃⟩ := epi_and_exact_of_isExactFirstPage X (x := a) h hb
    (m := -((1 : ℕ) + q) - 1) (n₀ := -((1 : ℕ) + q)) (n₁ := -((0 : ℕ) + q)) (by lia) (by lia) rfl
    (hE _ _ _ _ _) (hE _ _ _ _ _) hN hz
  rw [X.connecting_rfl, ← δ_layerMap X (hb 0) (h 0) (h 1)] at e₁
  have hc : inv u ≫ w = layerMap X _ (hb 0) (h 0) ≫ (t q 0).hom := by
    rw [← huw, IsIso.inv_hom_id_assoc]
  have hd : (K q).d 1 0 = ((t q 1).inv ≫ X.δ (homOfLE (hb 1)) (homOfLE (h 1)) (-((1 : ℕ) + q))
      (-((0 : ℕ) + q)) (by lia)) ≫ inv u ≫ w := by
    rw [hc, Category.assoc, Iso.eq_inv_comp]
    exact e₁.symm.trans (Category.assoc _ _ _)
  have hv' : inv w ≫ u ≫ stageMap X _ ((hb 0).trans (h 0)) ha ≫ ℓ = v := by
    rw [← hv, IsIso.inv_hom_id_assoc]
  have hdv : (K q).d 1 0 ≫ v = 0 := by
    rw [hd, ← hv']
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]
    rw [reassoc_of% h₂]
    simp
  refine ⟨hdv, ?_⟩
  have : Epi (stageMap X (-((0 : ℕ) + q)) ((hb 0).trans (h 0)) ha) := h₁
  have hev : Epi v := by rw [← hv']; infer_instance
  have : Epi (cokernel.desc ((K q).d 1 0) v hdv) := by
    have : Epi (cokernel.π ((K q).d 1 0) ≫ cokernel.desc ((K q).d 1 0) v hdv) := by
      rwa [cokernel.π_desc]
    exact epi_of_epi (cokernel.π _) _
  have : Mono (cokernel.desc ((K q).d 1 0) v hdv) := by
    refine ShortComplex.Exact.mono_cokernelDesc (S := ShortComplex.mk _ _ hdv) ?_
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    dsimp at x hx
    have hx' : (x ≫ inv w ≫ u) ≫ stageMap X _ ((hb 0).trans (h 0)) ha = 0 := by
      rw [← cancel_mono ℓ, zero_comp, ← hx, ← hv']
      simp only [Category.assoc]
    obtain ⟨T', π, hπ, y, hy⟩ := h₃.exact_up_to_refinements _ hx'
    refine ⟨T', π, hπ, y ≫ (t q 1).hom, ?_⟩
    have hy' : π ≫ x = (y ≫ X.δ (homOfLE (hb 1)) (homOfLE (h 1)) (-((1 : ℕ) + q))
        (-((0 : ℕ) + q)) (by lia)) ≫ inv u ≫ w := by
      refine Eq.trans ?_ (congrArg (· ≫ inv u ≫ w) hy)
      simp
    refine hy'.trans ?_
    dsimp only
    rw [hd]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact isIso_of_mono_of_epi _

/-- If the first page has only the row `K`, then the homology in degree `n` of the later stages is
the homology of `K`, by the isomorphism which is given by the cycles. -/
theorem existsUnique_iso_homology_of_isFirstPageRow {b : ι} (hb : ∀ p, b ≤ a p)
    {K : ChainComplex A ℕ}
    {t : ∀ p : ℕ, (X.H (-(p + 0))).obj (mk₁ (homOfLE (h p))) ≅ K.X p}
    (ht : IsFirstPageRow h e 0 K t)
    (h₀ : ∀ n : ℤ, IsZero ((X.H n).obj (mk₁ (homOfLE (hb 0)))))
    (hl : ∀ (n : ℤ) (p : ℕ), n ≠ p → IsZero ((X.H (-n)).obj (mk₁ (homOfLE (h p)))))
    (n : ℕ) {N : ℕ} (hN : n + 1 ≤ N) (ha : a' n ≤ a' N) {P : A}
    {ℓ : (X.H (-(n + 0))).obj (mk₁ (homOfLE (((hb n).trans (h n)).trans ha))) ⟶ P} (hℓ : IsIso ℓ)
    {l : (X.H (-(n + 0))).obj (mk₁ (homOfLE ((hb n).trans (h n)))) ⟶ P}
    (hl' : stageMap X _ ((hb n).trans (h n)) ha ≫ ℓ = l) :
    ∃! Φ : P ≅ K.homology n, ∃ z : (X.H (-(n + 0))).obj (mk₁ (homOfLE ((hb n).trans (h n)))) ⟶
      K.cycles n, z ≫ K.iCycles n = layerMap X _ (hb n) (h n) ≫ (t n).hom ∧
        z ≫ K.homologyπ n = l ≫ Φ.hom := by
  have e₁ (p) := ht p
  obtain rfl : a' = fun p ↦ a (p + 1) := funext e
  have hm : Mono (layerMap X (-(n + 0)) (hb n) (h n)) := mono_layerMap X h hb h₀ hl n
  obtain ⟨h₁, h₂, h₃⟩ := epi_and_exact_of_isZero_of_ne X h hb hl n (by lia) (N := N + 1) (by omega)
  have : Epi (stageMap X (-(n + 0)) ((hb n).trans (h n)) ha) := h₁
  have : Epi l := hl' ▸ inferInstance
  let δ := X.δ (homOfLE (hb (n + 1))) (homOfLE (h (n + 1))) (-((n + 1 : ℕ) + 0)) (-(n + 0)) (by lia)
  have hδl : δ ≫ l = 0 := by
    rw [← hl']
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ℓ) h₂).trans zero_comp)
  have he : (ShortComplex.mk δ l hδl).Exact := (ShortComplex.exact_comp_mono_iff (j := ℓ) hl').1 h₃
  have hbl : ((t (n + 1)).inv ≫ δ) ≫ l = 0 := by rw [Category.assoc, hδl, comp_zero]
  have key : layerMap X (-(n + 0)) (hb n) (h n) ≫ (t n).hom ≫ K.d n (n - 1) = 0 ∧
      ∀ {T : A} (x : T ⟶ K.X n), x ≫ K.d n (n - 1) = 0 →
        ∃ y : T ⟶ _, y ≫ layerMap X (-(n + 0)) (hb n) (h n) ≫ (t n).hom = x := by
    cases n with
    | zero =>
      have := isIso_layerMap_zero X h hb h₀ (-((0 : ℕ) + 0))
      refine ⟨by rw [K.shape _ _ (by simp), comp_zero, comp_zero], fun x _ ↦
        ⟨x ≫ (t 0).inv ≫ inv (layerMap X (-((0 : ℕ) + 0)) (hb 0) (h 0)), by simp⟩⟩
    | succ n =>
      obtain ⟨h₄, h₅⟩ := exact_layerMap_δ X h hb h₀ hl n (by lia)
      have e₂ := e₁ n
      rw [X.connecting_rfl] at e₂
      have hd : (t (n + 1)).hom ≫ K.d (n + 1) (n + 1 - 1) = X.δ (homOfLE (h n))
        (homOfLE (h (n + 1))) (-((n + 1 : ℕ) + 0)) (-(n + 0)) (by lia) ≫ (t n).hom := e₂.symm
      refine ⟨?_, fun {T} x hx ↦ ?_⟩
      · rw [hd]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans zero_comp)
      · have hx' : (x ≫ (t (n + 1)).inv) ≫ X.δ (homOfLE (h n))
            (homOfLE (h (n + 1))) (-((n + 1 : ℕ) + 0)) (-(n + 0)) (by lia) = 0 := by
          rw [← cancel_mono (t n).hom, Category.assoc, ← hd, Category.assoc,
            Iso.inv_hom_id_assoc, hx, zero_comp]
        have : Mono (ShortComplex.mk _ _ h₄).f := hm
        refine ⟨h₅.lift _ hx', ?_⟩
        have h₆ := h₅.lift_f _ hx'
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (t (n + 1)).hom) h₆).trans ?_)
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine K.existsUnique_iso_homology n (b := (t (n + 1)).inv ≫ δ) (hℓ := hbl)
    ((Category.assoc _ _ _).trans key.1) key.2 ?_ ?_
  · have e₂ := e₁ n
    rw [X.connecting_rfl, ← δ_layerMap X (hb n) (h n) (h (n + 1))] at e₂
    rw [Category.assoc, Iso.inv_comp_eq]
    exact (Category.assoc _ _ _).symm.trans e₂
  · refine ShortComplex.exact_of_epi_comp (π := (t (n + 1)).hom) (f := δ) (Iso.hom_inv_id_assoc _ _)
      he hbl

end CategoryTheory.Abelian.SpectralObject
