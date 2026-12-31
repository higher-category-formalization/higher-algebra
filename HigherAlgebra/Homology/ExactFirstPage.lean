module

public import Mathlib.Algebra.Homology.SpectralObject.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Filtrations with an exact first page

Let `X` be a spectral object in an abelian category, let `x 0 ≤ x 1 ≤ ⋯` be a sequence of indices
and let `b` be a lower bound. The objects `H(b ≤ x p)` are the homology of the stages of a
filtration, and the objects `H(x p ≤ x (p + 1))` are the homology of its layers. The boundary maps
between the layers are the differentials of the first page.

Suppose that the first page is exact at all layers except the lowest one, in two successive total
degrees (`IsExactFirstPage`). By induction on the stage, the kernel of the map from the lowest stage
`x 1` to a later stage is the image of the first boundary map, and the image of this map is the
kernel of the map to the next layer. If the next layer is zero, then the map is an epimorphism
(`epi_and_exact_of_isExactFirstPage`). So the homology of the late stages is the cokernel of the
first boundary map.
-/

public section

open CategoryTheory CategoryTheory.Limits
open ComposableArrows

namespace CategoryTheory

namespace ShortComplex

variable {A : Type*} [Category* A] [Abelian A]

/-- An epimorphism before the first map does not change exactness. -/
theorem exact_of_epi_comp {E E' D G : A} {π : E ⟶ E'} [Epi π] {j : E' ⟶ D} {b : D ⟶ G}
    {f : E ⟶ D} (hf : π ≫ j = f) {h : f ≫ b = 0} (he : (ShortComplex.mk f b h).Exact)
    (h' : j ≫ b = 0) : (ShortComplex.mk j b h').Exact := by
  let φ : ShortComplex.mk f b h ⟶ ShortComplex.mk j b h' :=
    { τ₁ := π, τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := hf.trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have h₁ : Epi φ.τ₁ := ‹_›
  have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h₃ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 he

/-- A monomorphism after the last map does not change exactness. -/
theorem exact_comp_mono_iff {E D G G' : A} {f : E ⟶ D} {b : D ⟶ G} {j : G ⟶ G'} [Mono j]
    {g : D ⟶ G'} (hg : b ≫ j = g) {h : f ≫ b = 0} {h' : f ≫ g = 0} :
    (ShortComplex.mk f b h).Exact ↔ (ShortComplex.mk f g h').Exact := by
  let φ : ShortComplex.mk f b h ⟶ ShortComplex.mk f g h' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := j
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans hg.symm }
  have h₁ : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h₃ : Mono φ.τ₃ := ‹_›
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ

end ShortComplex

namespace Abelian.SpectralObject

section Exact

variable {A : Type*} [Category* A] [Abelian A]

/-- One step of the comparison of the stages of a filtration whose first page is exact. In the
application `D ⟶ D'` is the map between two stages, `G` and `G'` are the layers, and `K`, `M`, `L`
are the objects one degree higher. -/
private theorem exact_step {E D D' G G' K M L Dm N : A} {j : E ⟶ D} {a : D ⟶ D'} {b : D ⟶ G}
    {b' : D' ⟶ G'} {δ : K ⟶ D} {c : M ⟶ K} {δ' : L ⟶ M} {δ₀ : G ⟶ Dm} {β : Dm ⟶ N}
    [Mono j] {hjb : j ≫ b = 0} (hj : (ShortComplex.mk j b hjb).Exact)
    {hδa : δ ≫ a = 0} (hδ : (ShortComplex.mk δ a hδa).Exact)
    {hab : a ≫ b' = 0} (ha : (ShortComplex.mk a b' hab).Exact)
    (hbδ : b ≫ δ₀ = 0) (hcδ : c ≫ δ = 0)
    (h₁ : ∀ {T : A} (x : T ⟶ K), x ≫ δ ≫ b = 0 →
      ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ L), π ≫ x = y ≫ δ' ≫ c)
    (h₂ : ∀ {T : A} (x : T ⟶ G), x ≫ δ₀ ≫ β = 0 →
      ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ K), π ≫ x = y ≫ δ ≫ b) :
    Mono (j ≫ a) ∧ ∃ h : (j ≫ a) ≫ b' = 0, (ShortComplex.mk (j ≫ a) b' h).Exact := by
  constructor
  · rw [Preadditive.mono_iff_cancel_zero]
    intro T t ht
    obtain ⟨T₁, π₁, _, y, hy⟩ := hδ.exact_up_to_refinements (t ≫ j) (by simpa using ht)
    dsimp at y hy
    obtain ⟨T₂, π₂, _, z, hz⟩ := h₁ y (by
      rw [← Category.assoc, ← hy, Category.assoc, Category.assoc, hjb, comp_zero, comp_zero])
    have h : (π₂ ≫ π₁) ≫ t ≫ j = 0 := by
      rw [Category.assoc, hy, reassoc_of% hz, hcδ, comp_zero, comp_zero]
    rw [← cancel_mono j, zero_comp, ← cancel_epi (π₂ ≫ π₁), comp_zero]
    simpa using h
  · have h : (j ≫ a) ≫ b' = 0 := by rw [Category.assoc, hab, comp_zero]
    refine ⟨h, ?_⟩
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    dsimp at x hx
    obtain ⟨T₁, π₁, _, y, hy⟩ := ha.exact_up_to_refinements x hx
    dsimp at y hy
    obtain ⟨T₂, π₂, _, z, hz⟩ := h₂ (y ≫ b) (by
      rw [Category.assoc, reassoc_of% hbδ, zero_comp, comp_zero])
    obtain ⟨T₃, π₃, _, w, hw⟩ := hj.exact_up_to_refinements (π₂ ≫ y - z ≫ δ) (by
      dsimp; rw [Preadditive.sub_comp, Category.assoc, hz, Category.assoc, sub_self])
    dsimp at w hw
    refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, inferInstance, w, ?_⟩
    dsimp
    rw [← reassoc_of% hw, Preadditive.sub_comp, Category.assoc z, Category.assoc, hδa, comp_zero,
      sub_zero, Category.assoc, Category.assoc, hy]

end Exact

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] (X : SpectralObject A ι)

/-- The maps `H(b ≤ i) ⟶ H(b ≤ j)`. -/
abbrev stageMap (n : ℤ) {b i j : ι} (hi : b ≤ i) (hij : i ≤ j) :
    (X.H n).obj (mk₁ (homOfLE hi)) ⟶ (X.H n).obj (mk₁ (homOfLE (hi.trans hij))) :=
  (X.H n).map (twoδ₂Toδ₁ (homOfLE hi) (homOfLE hij) _ rfl)

/-- The maps `H(b ≤ j) ⟶ H(i ≤ j)`. -/
abbrev layerMap (n : ℤ) {b i j : ι} (hi : b ≤ i) (hij : i ≤ j) :
    (X.H n).obj (mk₁ (homOfLE (hi.trans hij))) ⟶ (X.H n).obj (mk₁ (homOfLE hij)) :=
  (X.H n).map (twoδ₁Toδ₀ (homOfLE hi) (homOfLE hij) _ rfl)

/-- The maps between the stages are compatible with composition. -/
theorem stageMap_comp (n : ℤ) {b i j k : ι} (hi : b ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    stageMap X n hi hij ≫ stageMap X n (hi.trans hij) hjk = stageMap X n hi (hij.trans hjk) := by
  rw [← Functor.map_comp]
  exact congrArg _ (by ext <;> rfl)

/-- The composite of the maps to the next stage and to the layer is zero. -/
theorem stageMap_layerMap (n : ℤ) {b i j : ι} (hi : b ≤ i) (hij : i ≤ j) :
    stageMap X n hi hij ≫ layerMap X n hi hij = 0 :=
  X.zero₂ _ _ _ _ _

/-- The boundary map to a layer is the boundary map to a stage followed by the projection. -/
theorem δ_layerMap {b i j k : ι} (hi : b ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (n₀ n₁ : ℤ)
    (hn : n₀ + 1 = n₁) :
    X.δ (homOfLE (hi.trans hij)) (homOfLE hjk) n₀ n₁ hn ≫ layerMap X n₁ hi hij =
      X.δ (homOfLE hij) (homOfLE hjk) n₀ n₁ hn := by
  have h := X.δ_naturality (homOfLE (hi.trans hij)) (homOfLE hjk) (homOfLE hij) (homOfLE hjk)
    (twoδ₁Toδ₀ (homOfLE hi) (homOfLE hij) _ rfl) (𝟙 _) n₀ n₁ rfl hn
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.symm

variable {x : ℕ → ι} (hx : ∀ p, x p ≤ x (p + 1)) {b : ι} (hb : ∀ p, b ≤ x p)

/-- The rows of the first page of the filtration `x` are exact in the degrees `p + 1`, for the total
degree `n₁`. -/
@[expose] def IsExactFirstPage (n₀ n₁ n₂ : ℤ) (h₀ : n₀ + 1 = n₁) (h₁ : n₁ + 1 = n₂) : Prop :=
  ∀ (p : ℕ) {T : A} (t : T ⟶ (X.H n₁).obj (mk₁ (homOfLE (hx (p + 1))))),
    t ≫ X.δ (homOfLE (hx p)) (homOfLE (hx (p + 1))) n₁ n₂ h₁ = 0 →
      ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ (X.H n₀).obj (mk₁ (homOfLE (hx (p + 2))))),
        π ≫ t = y ≫ X.δ (homOfLE (hx (p + 1))) (homOfLE (hx (p + 2))) n₀ n₁ h₀

private theorem exists_mono_stage {m n₀ n₁ n₂ : ℤ} (hm : m + 1 = n₀) (h₀ : n₀ + 1 = n₁)
    (h₁ : n₁ + 1 = n₂)
    (hE : IsExactFirstPage X hx n₀ n₁ n₂ h₀ h₁) (hE' : IsExactFirstPage X hx m n₀ n₁ hm h₀) :
    ∃ (E : A) (π : (X.H n₁).obj (mk₁ (homOfLE (hb 1))) ⟶ E) (_ : Epi π)
      (h : X.δ (homOfLE (hb 1)) (homOfLE (hx 1)) n₀ n₁ h₀ ≫ π = 0)
      (_ : (ShortComplex.mk _ _ h).Exact),
      ∀ p : ℕ, ∃ (j : E ⟶ (X.H n₁).obj (mk₁ (homOfLE (hb (p + 2))))) (_ : Mono j)
        (h : j ≫ layerMap X n₁ (hb (p + 1)) (hx (p + 1)) = 0), (ShortComplex.mk _ _ h).Exact ∧
          π ≫ j = stageMap X n₁ (hb 1) (monotone_nat_of_le_succ hx (by omega : 1 ≤ p + 2)) := by
  let δ := X.δ (homOfLE (hb 1)) (homOfLE (hx 1)) n₀ n₁ h₀
  have e₁ := X.exact₁ (homOfLE (hb 1)) (homOfLE (hx 1)) _ rfl n₀ n₁ h₀
  refine ⟨cokernel δ, cokernel.π δ, inferInstance, cokernel.condition δ,
    ShortComplex.exact_cokernel δ, fun p ↦ ?_⟩
  induction p with
  | zero =>
    let j : cokernel δ ⟶ _ := cokernel.desc δ (stageMap X n₁ (hb 1) (hx 1)) (X.zero₁ _ _ _ _ _ _ _)
    have hj : cokernel.π δ ≫ j = stageMap X n₁ (hb 1) (hx 1) := cokernel.π_desc _ _ _
    have hm : Mono j := e₁.mono_cokernelDesc
    have h : j ≫ layerMap X n₁ (hb 1) (hx 1) = 0 := by
      rw [← cancel_epi (cokernel.π δ), reassoc_of% hj, comp_zero]
      exact stageMap_layerMap X n₁ (hb 1) (hx 1)
    refine ⟨j, hm, h, ?_, hj⟩
    exact ShortComplex.exact_of_epi_comp hj (X.exact₂ _ _ _ rfl n₁) h
  | succ p ih =>
    obtain ⟨j, hj, h, he, hπ⟩ := ih
    obtain ⟨hm, h', he'⟩ := exact_step (j := j)
      (a := stageMap X n₁ (hb (p + 2)) (hx (p + 2))) (b := layerMap X n₁ (hb (p + 1)) (hx (p + 1)))
      (b' := layerMap X n₁ (hb (p + 2)) (hx (p + 2)))
      (δ := X.δ (homOfLE (hb (p + 2))) (homOfLE (hx (p + 2))) n₀ n₁ h₀)
      (c := layerMap X n₀ (hb (p + 2)) (hx (p + 2)))
      (δ' := X.δ (homOfLE (hb (p + 3))) (homOfLE (hx (p + 3))) m n₀ hm)
      (δ₀ := X.δ (homOfLE (hb (p + 1))) (homOfLE (hx (p + 1))) n₁ n₂ h₁)
      (β := layerMap X n₂ (hb p) (hx p)) he (X.exact₁ _ _ _ rfl n₀ n₁ h₀) (X.exact₂ _ _ _ rfl n₁)
      (X.zero₃ _ _ _ _ _ _ _) (X.zero₃ _ _ _ _ _ _ _)
      (fun {T} t ht ↦ by
        rw [δ_layerMap] at ht
        rw [δ_layerMap]
        exact hE' (p + 1) t ht)
      (fun {T} t ht ↦ by
        rw [δ_layerMap] at ht
        rw [δ_layerMap]
        exact hE p t ht)
    · refine ⟨j ≫ stageMap X n₁ (hb (p + 2)) (hx (p + 2)), hm, h', he',
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans (stageMap_comp X n₁ _ _ _))⟩

/-- If the first page of a filtration is exact in positive filtration degrees, then the lowest stage
maps onto every stage above the last nonzero layer, and the kernel is the image of the first
boundary map. -/
theorem epi_and_exact_of_isExactFirstPage {m n₀ n₁ n₂ : ℤ} (hm : m + 1 = n₀) (h₀ : n₀ + 1 = n₁)
    (h₁ : n₁ + 1 = n₂) (hE : IsExactFirstPage X hx n₀ n₁ n₂ h₀ h₁)
    (hE' : IsExactFirstPage X hx m n₀ n₁ hm h₀)
    {N : ℕ} (hN : 1 ≤ N) (hz : IsZero ((X.H n₁).obj (mk₁ (homOfLE (hx N))))) :
    Epi (stageMap X n₁ (hb 1) (monotone_nat_of_le_succ hx (by omega : 1 ≤ N + 1))) ∧
      ∃ h : X.δ (homOfLE (hb 1)) (homOfLE (hx 1)) n₀ n₁ h₀ ≫
          stageMap X n₁ (hb 1) (monotone_nat_of_le_succ hx (by omega : 1 ≤ N + 1)) = 0,
        (ShortComplex.mk _ _ h).Exact := by
  obtain ⟨p, rfl⟩ : ∃ p, N = p + 1 := ⟨N - 1, by omega⟩
  obtain ⟨E, π, _, h, he, H⟩ := exists_mono_stage X hx hb hm h₀ h₁ hE hE'
  obtain ⟨j, _, h', he', hj⟩ := H p
  have : Epi j := he'.epi_f (hz.eq_of_tgt _ _)
  rw [← hj]
  refine ⟨inferInstance, by rw [reassoc_of% h, zero_comp], ?_⟩
  exact (ShortComplex.exact_comp_mono_iff rfl).1 he

end Abelian.SpectralObject

end CategoryTheory
