module

public import HigherAlgebra.Homology.SpectralSequenceConvergence
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# First quadrant spectral sequences

Let `X` be a spectral object in an abelian category, let `s` be a monotone map from the integers to
the indices, and let `b` be a lower bound of the values of `s`. We write `H_n` for `H^(-n)`. Suppose
that `H_n(b ≤ s m)` is zero for `m < 0` and that `H_n(s i ≤ s m)` is zero for `n ≤ i`. An example is
the homology of a filtered object whose step from `m - 1` to `m` adds only classes in degrees `≥ m`.

We prove that the homological spectral sequence lies in the first quadrant and converges in the
strong sense. No assumption on colimits in the abelian category is needed.

* The map `H_n(b ≤ s m) ⟶ H_n(b ≤ s m')` is an isomorphism if `n < m`, and an epimorphism if
  `n = m`. So for fixed `n` the objects `H_n(b ≤ s m)` have a stable value.
* For fixed `(p, q)` the differentials into and out of `(p, q)` are zero on all late pages, so the
  late pages are isomorphic.
* The late pages at `(p, q)` are the quotients of the filtration of the stable value in degree
  `p + q` by the images of the objects `H_(p + q)(b ≤ s p)`.
-/

public section

namespace CategoryTheory

open Category Limits ComposableArrows

/-- The kernel of a map that factors through a monomorphism `v` after `c ≫ φ` does not depend on
`v`. -/
private theorem comp_eq_zero_iff_of_mono {A : Type*} [Category* A] [Abelian A]
    {V W R I Y Z : A} (x : V ⟶ W) (c : W ⟶ R) (φ : R ⟶ I) (v : I ⟶ Y) (i : I ⟶ Z) (ψ : R ⟶ Z)
    (h : φ ≫ i = ψ) [Mono v] [Mono i] : x ≫ c ≫ φ ≫ v = 0 ↔ x ≫ c ≫ ψ = 0 := by
  have key {Y : A} (v : I ⟶ Y) [Mono v] : x ≫ c ≫ φ ≫ v = 0 ↔ x ≫ c ≫ φ = 0 := by
    rw [← Category.assoc c, ← Category.assoc x]
    exact ⟨zero_of_comp_mono v, fun h ↦ by rw [h, zero_comp]⟩
  rw [key v, ← h, key i]

namespace Abelian.SpectralObject

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] {X : SpectralObject A ι} {s : ℤ →o ι}
  {b : ι} {hb : ∀ m, b ≤ s m}

/-- The homology of the part between equal steps is zero. -/
private theorem isZero_H_of_eq {n i m : ℤ} (h : i = m) (h' : i ≤ m) :
    IsZero ((X.H n).obj (mk₁ (homOfLE (s.monotone h')))) := by
  subst h
  have h₁ := X.zero₂ (𝟙 (s i)) (𝟙 (s i)) (𝟙 (s i)) (Category.comp_id _) n
  rw [← Functor.map_comp] at h₁
  rw [IsZero.iff_id_eq_zero]
  exact ((X.H n).map_id _).symm.trans ((congrArg (X.H n).map (Subsingleton.elim _ _)).trans h₁)

variable (X s hb) in
/-- The condition that the homology of the spectral object is that of a filtration which is zero in
negative steps and whose step to `m` adds only classes in degrees `≥ m`: the object `H_n(b ≤ s m)`
is zero for `m < 0`, and `H_n(s i ≤ s m)` is zero for `n ≤ i`. -/
structure IsConnectiveFiltration : Prop where
  /-- The filtration is zero in negative steps. -/
  isZero_column (n : ℤ) {m : ℤ} (hm : m < 0) : IsZero ((X.column s hb n).obj m)
  /-- The part of the filtration after the step `i` has homology only in degrees `> i`. -/
  isZero_H {n i m : ℤ} (h : i ≤ m) (hn : n ≤ i) :
    IsZero ((X.H (-n)).obj (mk₁ (homOfLE (s.monotone h))))

namespace IsConnectiveFiltration

/-- It suffices to consider the steps `m < 0` and the parts between two successive steps `m` and
`m + 1` with `m ≥ -1`. -/
theorem of_layers (h₀ : ∀ n m : ℤ, m < 0 → IsZero ((X.column s hb n).obj m))
    (h₁ : ∀ n m : ℤ, -1 ≤ m → n ≤ m →
      IsZero ((X.H (-n)).obj (mk₁ (homOfLE (s.monotone (show m ≤ m + 1 by lia)))))) :
    X.IsConnectiveFiltration s hb where
  isZero_column n _ hm := h₀ n _ hm
  isZero_H {n i m} h hn := by
    have key {m m' : ℤ} (hm : m + 1 = m') (hn : n ≤ m) :
        IsZero ((X.H (-n)).obj (mk₁ (homOfLE (s.monotone (show m ≤ m' by lia))))) := by
      subst hm
      by_cases hm : m < -1
      · exact isZero_H_of_le (N := -1) (fun n m hm ↦ h₀ n m (by lia)) (by lia) (by lia)
      · exact h₁ n m (by lia) hn
    obtain ⟨k, rfl⟩ := Int.le.dest h
    induction k with
    | zero => exact isZero_H_of_eq (by lia) h
    | succ k ih =>
      exact (X.exact₂ (homOfLE (s.monotone (show i ≤ i + k by lia)))
        (homOfLE (s.monotone (show i + k ≤ i + (k + 1 : ℕ) by lia)))
        (homOfLE (s.monotone (by lia))) rfl (-n)).isZero_of_both_isZero (ih (by lia))
          (key (by lia) (by lia))

variable (hX : X.IsConnectiveFiltration s hb)
include hX

/-! ### The stable range -/

/-- The map `H_n(b ≤ s m) ⟶ H_n(b ≤ s m')` is an epimorphism for `n ≤ m`. -/
theorem epi_column_map {n m m' : ℤ} (hn : n ≤ m) (h : m ≤ m') :
    Epi ((X.column s hb (-n)).map (homOfLE h)) :=
  (X.exact₂ (homOfLE (hb m)) (homOfLE (s.monotone h)) (homOfLE (hb m')) rfl (-n)).epi_f
    ((hX.isZero_H h hn).eq_zero_of_tgt _)

/-- The map `H_n(b ≤ s m) ⟶ H_n(b ≤ s m')` is an isomorphism for `n < m`. -/
theorem isIso_column_map {n m m' : ℤ} (hn : n < m) (h : m ≤ m') :
    IsIso ((X.column s hb (-n)).map (homOfLE h)) := by
  have := hX.epi_column_map hn.le h
  have : Mono ((X.column s hb (-n)).map (homOfLE h)) :=
    (X.exact₁ (homOfLE (hb m)) (homOfLE (s.monotone h)) (homOfLE (hb m')) rfl (-(n + 1)) (-n)
      (by lia)).mono_g ((hX.isZero_H h (show n + 1 ≤ m by lia)).eq_zero_of_src _)
  exact isIso_of_mono_of_epi _

/-- Whether two maps to the column agree after passing to a stable step does not depend on this
step. -/
private theorem comp_column_map_eq_iff {n M N a a' : ℤ} (hM : n < M) (hN : n < N) (ha : a ≤ M)
    (ha' : a' ≤ M) (hb₁ : a ≤ N) (hb₂ : a' ≤ N) {V : A} (x : V ⟶ (X.column s hb (-n)).obj a)
    (y : V ⟶ (X.column s hb (-n)).obj a') :
    x ≫ (X.column s hb (-n)).map (homOfLE ha) = y ≫ (X.column s hb (-n)).map (homOfLE ha') ↔
      x ≫ (X.column s hb (-n)).map (homOfLE hb₁) = y ≫ (X.column s hb (-n)).map (homOfLE hb₂) := by
  have key {L : ℤ} (hL : n < L) (h₁ : a ≤ L) (h₂ : a' ≤ L) (h : L ≤ max M N) :
      x ≫ (X.column s hb (-n)).map (homOfLE h₁) = y ≫ (X.column s hb (-n)).map (homOfLE h₂) ↔
        x ≫ (X.column s hb (-n)).map (homOfLE (h₁.trans h)) =
          y ≫ (X.column s hb (-n)).map (homOfLE (h₂.trans h)) := by
    have := hX.isIso_column_map hL h
    rw [← homOfLE_comp h₁ h, ← homOfLE_comp h₂ h, Functor.map_comp, Functor.map_comp,
      ← Category.assoc, ← Category.assoc, cancel_mono]
  exact (key hM ha ha' (le_max_left _ _)).trans (key hN hb₁ hb₂ (le_max_right _ _)).symm

/-! ### The filtration of the stable value -/

section Filtration

variable {n N : ℤ} {T : A} (t : (X.column s hb (-n)).obj N ⟶ T)

/-- The images of the steps `m < 0` are zero. -/
theorem imageSubobject_eq_bot {m : ℤ} (hm : m < 0) (h : m ≤ N) :
    imageSubobject ((X.column s hb (-n)).map (homOfLE h) ≫ t) = ⊥ := by
  rw [(hX.isZero_column (-n) hm).eq_of_src (_ ≫ t) 0, imageSubobject_zero]

omit hX in
/-- The images of the steps form an increasing family. -/
theorem _root_.CategoryTheory.Abelian.SpectralObject.imageSubobject_column_le {m m' : ℤ}
    (hm : m ≤ m') (h : m' ≤ N) :
    imageSubobject ((X.column s hb (-n)).map (homOfLE (hm.trans h)) ≫ t) ≤
      imageSubobject ((X.column s hb (-n)).map (homOfLE h) ≫ t) := by
  rw [← homOfLE_comp hm h, Functor.map_comp, Category.assoc]
  exact imageSubobject_comp_le _ _

/-- The image of a step `m ≥ n` is everything. -/
theorem imageSubobject_eq_top (ht : IsIso t) {m : ℤ} (hm : n ≤ m) (h : m ≤ N) :
    imageSubobject ((X.column s hb (-n)).map (homOfLE h) ≫ t) = ⊤ := by
  have := hX.epi_column_map hm h
  have h₁ := epi_comp ((X.column s hb (-n)).map (homOfLE h)) t
  have : Epi (imageSubobject ((X.column s hb (-n)).map (homOfLE h) ≫ t)).arrow :=
    epi_of_epi_fac (h := (X.column s hb (-n)).map (homOfLE h) ≫ t) (imageSubobject_arrow_comp _)
  have := isIso_of_mono_of_epi (imageSubobject ((X.column s hb (-n)).map (homOfLE h) ≫ t)).arrow
  exact Subobject.eq_top_of_isIso_arrow _

end Filtration

/-! ### The pages -/

variable {S : SpectralSequence A homologicalShape 1}
  {u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ X.imagePage s r h p q}
  {r : ℤ} (h : 1 ≤ r) {p q : ℤ}

include u in
/-- The pages are zero outside the first quadrant. -/
theorem isZero_page (hpq : ¬ (0 ≤ p ∧ 0 ≤ q)) : IsZero ((S.page r h).X (p, q)) := by
  refine IsZero.of_iso ?_ (u r h p q)
  by_cases hp : p < 0
  · exact .of_epi (factorThruImage (X.transition s r h p q))
      (isZero_H_of_le (N := -1) (fun n m hm ↦ hX.isZero_column n (by lia))
        (show p - r ≤ p by lia) (by lia))
  · exact .of_mono (Limits.image.ι (X.transition s r h p q))
      (hX.isZero_H (show p - 1 ≤ p + r - 1 by lia) (by lia))

include u in
/-- The differentials out of `(p, q)` are zero on the pages `r > p`. -/
theorem d_eq_zero_of_lt (hr : p < r) (i : ℤ × ℤ) : (S.page r h).d (p, q) i = 0 :=
  page_d_eq_zero (N := -1) (u := u) (fun n m hm ↦ hX.isZero_column n (by lia)) h (by lia) i

include u in
/-- The differentials into `(p, q)` are zero on the pages `r > q + 1`. -/
theorem d_eq_zero_of_add_one_lt (hr : q + 1 < r) (i : ℤ × ℤ) : (S.page r h).d i (p, q) = 0 := by
  by_cases hi : (homologicalShape r).Rel i (p, q)
  · obtain ⟨p', q'⟩ := i
    obtain ⟨rfl, rfl⟩ : p' + -r = p ∧ q' + (r - 1) = q := Prod.ext_iff.1 hi
    exact (hX.isZero_page (u := u) h (by lia)).eq_zero_of_src _
  · exact (S.page r h).shape _ _ hi

/-- **Convergence.** Let `r₀` be a page with `p < r₀` and `q + 1 < r₀`, let `E` be an object with
maps from the pages `r₀, r₀ + 1, …` at `(p, q)` that are compatible with the maps to the next pages,
and suppose that the map from the page `r₀` is an isomorphism. Let `t` be an isomorphism from the
stable value `H_(p + q)(b ≤ s N)` to `T`. Then `E` is isomorphic to the quotient of the images of
`H_(p + q)(b ≤ s p)` and `H_(p + q)(b ≤ s (p - 1))` in `T`, by exactly one isomorphism compatible
with the maps from `H_(p + q)(b ≤ s p)`. -/
theorem existsUnique_cokernel_iso (hS : X.IsAssociated s S u) (hq : 0 ≤ q) {r₀ : ℤ} (h₀ : 1 ≤ r₀)
    (hp₀ : p < r₀) (hq₀ : q + 1 < r₀)
    {ε : ∀ k : ℕ, (S.page (r₀ + k) (by lia)).X (p, q) ⟶
      (S.page (r₀ + (k + 1 : ℕ)) (by lia)).X (p, q)}
    (hε : ∀ k : ℕ, S.IsNextPageMap (show r₀ + (k : ℤ) + 1 = r₀ + ((k + 1 : ℕ) : ℤ) by lia)
      (by lia) (p, q) (ε k))
    {E : A} (e : ∀ k : ℕ, (S.page (r₀ + k) (by lia)).X (p, q) ⟶ E) (he : ∀ k, ε k ≫ e (k + 1) = e k)
    (he₀ : IsIso (e 0)) {N : ℤ} (hN : p + q < N) {T : A} (t : (X.column s hb (-(p + q))).obj N ⟶ T)
    (ht : IsIso t)
    (le : imageSubobject ((X.column s hb (-(p + q))).map (homOfLE (show p - 1 ≤ N by lia)) ≫ t) ≤
      imageSubobject ((X.column s hb (-(p + q))).map (homOfLE (show p ≤ N by lia)) ≫ t)) :
    ∃! Φ : cokernel (Subobject.ofLE _ _ le) ≅ E, ∀ k : ℕ,
      factorThruImageSubobject
          ((X.column s hb (-(p + q))).map (homOfLE (show p ≤ N by lia)) ≫ t) ≫
        cokernel.π _ ≫ Φ.hom =
      X.columnMap s hb (-(p + q)) (show p - (r₀ + k) ≤ p by lia) ≫
        factorThruImage (X.transition s (r₀ + k) (by lia) p q) ≫
          (u (r₀ + k) (by lia) p q).inv ≫ e k := by
  let a (k : ℕ) : (X.column s hb (-(p + q))).obj p ⟶ E :=
    X.columnMap s hb (-(p + q)) (show p - (r₀ + k) ≤ p by lia) ≫
      factorThruImage (X.transition s (r₀ + k) (by lia) p q) ≫
        (u (r₀ + k) (by lia) p q).inv ≫ e k
  have ha (k : ℕ) : a k = a 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have h₁ := congrArg (· ≫ e (k + 1)) (columnMap_comp_nextPageMap (hb := hb) hS
        (show 1 ≤ r₀ + ((k + 1 : ℕ) : ℤ) by lia) (hε k))
      simp only [Category.assoc, he] at h₁
      exact h₁.symm
  let f := a 0
  have hf : Epi f := by
    have := epi_columnMap (N := -1) (fun n m hm ↦ hX.isZero_column n (by lia))
      (n := -(p + q)) (show p - (r₀ + (0 : ℕ)) ≤ p by lia) (by lia)
    exact epi_comp' this (epi_comp _ _)
  let g := (X.column s hb (-(p + q))).map (homOfLE (show p ≤ N by lia)) ≫ t
  let g' := (X.column s hb (-(p + q))).map (homOfLE (show p - 1 ≤ N by lia)) ≫ t
  let M : ℤ := p + (r₀ + (0 : ℕ)) - 1
  have hpM : p ≤ M := by lia
  have hpM' : p - 1 ≤ M := by lia
  have hM : p + q < M := by lia
  -- The kernel of `f` is the preimage of the step `p - 1`.
  have hf₀ (V : A) (x : V ⟶ (X.column s hb (-(p + q))).obj p) : x ≫ f = 0 ↔
      (x ≫ (X.column s hb (-(p + q))).map (homOfLE hpM)) ≫
        X.columnMap s hb (-(p + q)) hpM' = 0 := by
    have h₁ : X.columnMap s hb (-(p + q)) (show p - (r₀ + (0 : ℕ)) ≤ p by lia) ≫
        X.transition s (r₀ + (0 : ℕ)) (by lia) p q = _ :=
      X.columnMap_comp s hb _ hpM' (by lia) hpM
    rw [Category.assoc, ← h₁]
    exact comp_eq_zero_iff_of_mono x _ _ _ _ _ (Limits.image.fac _)
  have hker (V : A) (x : V ⟶ (X.column s hb (-(p + q))).obj p) :
      x ≫ factorThruImageSubobject g ≫ cokernel.π (Subobject.ofLE _ _ le) = 0 ↔ x ≫ f = 0 := by
    rw [HigherAlgebra.Homology.comp_factorThruImageSubobject_comp_cokernel_π_eq_zero_iff, hf₀]
    obtain ⟨w, hw⟩ := X.exact_columnMap s hb (n := -(p + q)) hpM'
    have h₁ {V' : A} (z : V' ⟶ V) (y : V' ⟶ (X.column s hb (-(p + q))).obj (p - 1)) :
        z ≫ x ≫ g = y ≫ g' ↔ z ≫ x ≫ (X.column s hb (-(p + q))).map (homOfLE hpM) =
          y ≫ (X.column s hb (-(p + q))).map (homOfLE hpM') := by
      simp only [g, g', ← Category.assoc, cancel_mono]
      exact hX.comp_column_map_eq_iff hN hM _ _ _ _ _ _
    refine ⟨fun ⟨V', z, _, y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← cancel_epi z, comp_zero, ← Category.assoc, (h₁ z y).1 hy,
        Category.assoc, w, comp_zero]
    · obtain ⟨V', z, hz, y, hy⟩ := hw.exact_up_to_refinements _ h
      exact ⟨V', z, hz, y, (h₁ z y).2 hy⟩
  refine (existsUnique_congr fun Φ ↦ ?_).1 (existsUnique_iso_of_epi
    (factorThruImageSubobject g ≫ cokernel.π (Subobject.ofLE _ _ le)) f hker)
  rw [Category.assoc]
  exact ⟨fun h k ↦ h.trans (ha k).symm, fun h ↦ h 0⟩

end IsConnectiveFiltration

end Abelian.SpectralObject

/-- If the differentials into and out of `pq` are zero, then the map to the next page that sends a
cycle to its homology class is an isomorphism. -/
theorem SpectralSequence.IsNextPageMap.isIso {A : Type*} [Category* A] [Abelian A] {κ : Type*}
    {c : ℤ → ComplexShape κ} {r₁ : ℤ} {S : SpectralSequence A c r₁} {r r' : ℤ} {hrr' : r + 1 = r'}
    {h : r₁ ≤ r} {pq : κ} {ε : (S.page r h).X pq ⟶ (S.page r' (by lia)).X pq}
    (hε : S.IsNextPageMap hrr' h pq ε) (hd : ∀ i, (S.page r h).d pq i = 0)
    (hd' : ∀ i, (S.page r h).d i pq = 0) : IsIso ε := by
  have := ShortComplex.isIso_iCycles ((S.page r h).sc pq) (hd _)
  have := ShortComplex.isIso_homologyπ ((S.page r h).sc pq) (hd' _)
  have : IsIso (((S.page r h).sc pq).iCycles ≫ ε) := by
    rw [hε]
    infer_instance
  exact IsIso.of_isIso_comp_left ((S.page r h).sc pq).iCycles ε

end CategoryTheory
