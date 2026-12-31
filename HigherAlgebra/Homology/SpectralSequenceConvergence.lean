module

public import HigherAlgebra.Homology.HomologicalSpectralSequence
public import HigherAlgebra.Homology.ImageFiltration
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Convergence of the homological spectral sequence

Let `X` be a spectral object in an abelian category, indexed by a preorder, let `s` be a monotone
map from the integers to this preorder, and let `b` be a lower bound of the values of `s`. We write
`H_n` for `H^(-n)`. Suppose that the objects `H_n(b ≤ s m)` are zero for all sufficiently small `m`,
and that sequential colimits are exact. We prove that the homological spectral sequence of `X`
converges to the colimit `T n` of the objects `H_n(b ≤ s m)`.

* For fixed `(p, q)` the differentials out of `(p, q)` are zero on all late pages.
* So the late pages are connected by epimorphisms, which send a cycle to its homology class.
* The colimit of these epimorphisms is the quotient of the images of `H_(p + q)(b ≤ s p)` and of
  `H_(p + q)(b ≤ s (p - 1))` in `T (p + q)`.

For the last statement, note that the object `H_(p + q)(b ≤ s p)` maps onto every late page. A late
page is a subobject of `H_(p + q)(s (p - 1) ≤ s (p + r - 1))`. So the colimit of the late pages is a
subobject of the colimit `V` of these objects. By exactness the kernel of the map from `T (p + q)`
to `V` is the image of `H_(p + q)(b ≤ s (p - 1))`.

## Main definitions

* `SpectralSequence.IsNextPageMap`: a map to the next page sends cycles to their homology classes.
* `SpectralObject.column`: the functor `m ↦ H^n(b ≤ s m)`.

## Main results

* `SpectralSequence.existsUnique_isNextPageMap`: the map to the next page exists and is unique if
  the differentials out of the position are zero.
* `SpectralObject.page_d_eq_zero`: the differentials out of a position are zero on late pages.
* `SpectralObject.existsUnique_iso_cokernel_imageSubobject`: the limit page is the quotient of two
  steps of the filtration by images.
-/

public section

open CategoryTheory.Limits CategoryTheory.ComposableArrows HigherAlgebra.Homology

namespace CategoryTheory

/-! ### Pages without outgoing differentials -/

namespace SpectralSequence

variable {A κ : Type*} [Category* A] [Abelian A] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (S : SpectralSequence A c r₀) {r r' : ℤ} (hrr' : r + 1 = r') (h : r₀ ≤ r) (pq : κ)

/-- The map `ε` from the object at `pq` on the page `r` to the object on the next page sends a cycle
to its homology class. -/
@[expose] def IsNextPageMap (ε : (S.page r h).X pq ⟶ (S.page r' (by lia)).X pq) : Prop :=
  ((S.page r h).sc pq).iCycles ≫ ε =
    ((S.page r h).sc pq).homologyπ ≫ (S.iso r r' pq hrr' h).hom

variable {S hrr' h pq}

/-- A map to the next page that sends a cycle to its homology class is an epimorphism. -/
theorem IsNextPageMap.epi {ε} (hε : S.IsNextPageMap hrr' h pq ε) : Epi ε := by
  have : Epi (((S.page r h).sc pq).iCycles ≫ ε) := by
    rw [hε]
    infer_instance
  exact epi_of_epi ((S.page r h).sc pq).iCycles ε

variable (hrr') in
/-- If the differentials out of `pq` are zero, then there is exactly one map to the next page that
sends a cycle to its homology class. -/
theorem existsUnique_isNextPageMap (hd : ∀ i, (S.page r h).d pq i = 0) :
    ∃! ε, S.IsNextPageMap hrr' h pq ε := by
  have := ShortComplex.isIso_iCycles ((S.page r h).sc pq) (hd _)
  exact ⟨inv ((S.page r h).sc pq).iCycles ≫ ((S.page r h).sc pq).homologyπ ≫
    (S.iso r r' pq hrr' h).hom, IsIso.hom_inv_id_assoc _ _, fun ε hε ↦
      (IsIso.eq_inv_comp _).2 hε⟩

end SpectralSequence

/-- The maps to the colimit of a sequence of epimorphisms are epimorphisms. -/
private theorem epi_ι_app_of_ofSequence {A : Type*} [Category* A] {X : ℕ → A}
    (ε : ∀ k, X k ⟶ X (k + 1)) (hε : ∀ k, Epi (ε k)) {c : Cocone (Functor.ofSequence ε)}
    (hc : IsColimit c) (k : ℕ) : Epi (c.ι.app k) := by
  have hm (i n : ℕ) : Epi ((Functor.ofSequence ε).map (homOfLE (Nat.le_add_right i n))) := by
    induction n with
    | zero =>
      rw [Subsingleton.elim (homOfLE _) (𝟙 i), CategoryTheory.Functor.map_id]
      infer_instance
    | succ n ih =>
      rw [Subsingleton.elim (homOfLE _) (homOfLE (Nat.le_add_right i n) ≫
        homOfLE (Nat.le_add_right (i + n) 1)), Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ]
      have := hε (i + n)
      exact epi_comp' ih this
  refine ⟨fun {Z} f g h ↦ hc.hom_ext fun j ↦ ?_⟩
  have h₂ : c.ι.app (k + j) ≫ f = c.ι.app (k + j) ≫ g := by
    have := hm k j
    rw [← cancel_epi ((Functor.ofSequence ε).map (homOfLE (Nat.le_add_right k j))), c.w_assoc,
      c.w_assoc, h]
  rw [← c.w (homOfLE (Nat.le_add_left j k)), Category.assoc, Category.assoc, h₂]

/-- Two epimorphisms with the same kernel differ by exactly one isomorphism. -/
theorem existsUnique_iso_of_epi {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
    (f : X ⟶ Y) (g : X ⟶ Z) [Epi f] [Epi g]
    (h : ∀ (T : A) (x : T ⟶ X), x ≫ f = 0 ↔ x ≫ g = 0) : ∃! Φ : Y ≅ Z, f ≫ Φ.hom = g := by
  let a := Abelian.epiDesc f g ((h _ _).1 (kernel.condition f))
  let b := Abelian.epiDesc g f ((h _ _).2 (kernel.condition g))
  have ha : f ≫ a = g := Abelian.comp_epiDesc _ _ _
  have hb : g ≫ b = f := Abelian.comp_epiDesc _ _ _
  refine ⟨⟨a, b, by rw [← cancel_epi f, reassoc_of% ha, hb, Category.comp_id],
    by rw [← cancel_epi g, reassoc_of% hb, ha, Category.comp_id]⟩, ha, fun Φ hΦ ↦ Iso.ext ?_⟩
  rw [← cancel_epi f, hΦ]
  exact ha.symm

/-- A short complex of functors is exact if it is exact at every object. -/
private theorem exact_of_forall_exact_evaluation {A : Type*} [Category* A] [Abelian A]
    (S : ShortComplex (ℕ ⥤ A)) (h : ∀ k, (S.map ((evaluation ℕ A).obj k)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine (Functor.isZero_iff _).2 fun k ↦ ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h k)).of_iso
    (S.mapHomologyIso ((evaluation ℕ A).obj k)).symm

/-- Let `P`, `W` and `V` be sequences with colimits `E`, `c` and `d`, let `e : P ⟶ V` consist of
monomorphisms, and let the kernels of the maps `W k ⟶ V k` be the images of a fixed object `B`.
Let `R` be an object with maps to `P 0` and `W 0` that agree in `V 0`, such that the map from `R` to
`E` is an epimorphism. Then `E` is the quotient of the images of `R` and `B` in the colimit of
`W`. -/
private theorem existsUnique_iso_cokernel_of_sequences {A : Type*} [Category* A] [Abelian A]
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] {P W V : ℕ ⥤ A} (e : P ⟶ V)
    (he : ∀ k, Mono (e.app k)) (κ : W ⟶ V) {B R : A} (β : (Functor.const ℕ).obj B ⟶ W)
    (w : β ≫ κ = 0) (hβ : ∀ k, (ShortComplex.mk (β.app k) (κ.app k)
      ((NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app w k))).Exact)
    {E : Cocone P} (hE : IsColimit E) {c : Cocone W} (hc : IsColimit c) (a : R ⟶ P.obj 0)
    (l : R ⟶ W.obj 0) (hl : a ≫ e.app 0 = l ≫ κ.app 0) (ha : Epi (a ≫ E.ι.app 0)) {i : B ⟶ c.pt}
    (hi : ∀ k, β.app k ≫ c.ι.app k = i) {g : R ⟶ c.pt} (hg : l ≫ c.ι.app 0 = g)
    (le : imageSubobject i ≤ imageSubobject g) :
    ∃! Φ : E.pt ≅ cokernel (Subobject.ofLE _ _ le), (a ≫ E.ι.app 0) ≫ Φ.hom =
      factorThruImageSubobject g ≫ cokernel.π _ := by
  let ω : c.pt ⟶ colimit V := hc.desc ((Cocone.precompose κ).obj (colimit.cocone V))
  have hω (k : ℕ) : c.ι.app k ≫ ω = κ.app k ≫ colimit.ι V k := hc.fac _ k
  let j : E.pt ⟶ colimit V := hE.desc ((Cocone.precompose e).obj (colimit.cocone V))
  have hj (k : ℕ) : E.ι.app k ≫ j = e.app k ≫ colimit.ι V k := hE.fac _ k
  have : Mono e := NatTrans.mono_of_mono_app e
  have : Mono j := colim.map_mono' e hE (colimit.isColimit V) j hj
  have hfj : (a ≫ E.ι.app 0) ≫ j = g ≫ ω := by
    rw [Category.assoc, hj, reassoc_of% hl, ← hω, reassoc_of% hg]
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  have hex := colim.exact_mapShortComplex (S := ShortComplex.mk β κ w)
    (exact_of_forall_exact_evaluation _ hβ) (isColimitConstCocone ℕ _) hc (colimit.isColimit V) i ω
    (fun k ↦ (Category.id_comp _).trans (hi k).symm) hω
  refine existsUnique_iso_of_epi _ _ fun T x ↦ ?_
  rw [comp_factorThruImageSubobject_comp_cokernel_π_eq_zero_iff, ← cancel_mono j, zero_comp,
    Category.assoc, hfj]
  constructor
  · intro h
    exact hex.exact_up_to_refinements (x ≫ g) ((Category.assoc _ _ _).trans h)
  · rintro ⟨T', π, _, y, hy⟩
    have h : i ≫ ω = 0 := by rw [← hi 0, Category.assoc, hω, ← Category.assoc,
      ← NatTrans.comp_app, w, zero_app, zero_comp]
    rw [← cancel_epi π, comp_zero, ← Category.assoc x, ← Category.assoc π, hy, Category.assoc, h,
      comp_zero]

namespace Abelian.SpectralObject

variable {A ι : Type*} [Category* A] [Abelian A] [Preorder ι] (X : SpectralObject A ι) (s : ℤ →o ι)
  {b : ι} (hb : ∀ m, b ≤ s m)

/-! ### The column of a lower bound -/

/-- The functor `m ↦ H^n(b ≤ s m)` for a lower bound `b` of the values of `s`. -/
@[expose, simps] def column (n : ℤ) : ℤ ⥤ A where
  obj m := (X.H n).obj (mk₁ (homOfLE (hb m)))
  map f := (X.H n).map (homMk₁ (𝟙 _) (homOfLE (s.monotone (leOfHom f))))
  map_id m := (congrArg (X.H n).map (Subsingleton.elim _ _)).trans ((X.H n).map_id _)
  map_comp f g := (congrArg (X.H n).map (Subsingleton.elim _ _)).trans ((X.H n).map_comp _ _)

/-- The map `H^n(b ≤ s m) ⟶ H^n(s i ≤ s m)` for `i ≤ m`. -/
abbrev columnMap (n : ℤ) {i m : ℤ} (h : i ≤ m) :
    (X.column s hb n).obj m ⟶ (X.H n).obj (mk₁ (homOfLE (s.monotone h))) :=
  (X.H n).map (homMk₁ (homOfLE (hb i)) (𝟙 _))

variable {n : ℤ}

/-- The maps out of the column are natural. -/
theorem columnMap_comp {i m i' m' : ℤ} (h : i ≤ m) (h' : i' ≤ m') (hi : i ≤ i')
    (hm : m ≤ m') : X.columnMap s hb n h ≫ (X.H n).map
      (homMk₁ (homOfLE (s.monotone hi)) (homOfLE (s.monotone hm)) :
        mk₁ (homOfLE (s.monotone h)) ⟶ mk₁ (homOfLE (s.monotone h'))) =
      (X.column s hb n).map (homOfLE hm) ≫ X.columnMap s hb n h' :=
  ((X.H n).map_comp _ _).symm.trans
    ((congrArg (X.H n).map (Subsingleton.elim _ _)).trans ((X.H n).map_comp _ _))

/-- The sequence `H^n(b ≤ s i) ⟶ H^n(b ≤ s m) ⟶ H^n(s i ≤ s m)` is exact. -/
theorem exact_columnMap {i m : ℤ} (h : i ≤ m) :
    ∃ w, (ShortComplex.mk ((X.column s hb n).map (homOfLE h)) (X.columnMap s hb n h) w).Exact :=
  ⟨_, X.exact₂ (homOfLE (hb i)) (homOfLE (s.monotone h)) (homOfLE (hb m)) rfl n⟩

variable {X s hb} {N : ℤ} (hN : ∀ n, ∀ m ≤ N, IsZero ((X.column s hb n).obj m))
include hN

/-- If `H^n(b ≤ s m)` is zero for all `n` and all `m ≤ N`, then so is `H^n(s i ≤ s m)` for
`i ≤ m ≤ N`. -/
theorem isZero_H_of_le {i m : ℤ} (h : i ≤ m) (hm : m ≤ N) :
    IsZero ((X.H n).obj (mk₁ (homOfLE (s.monotone h)))) :=
  (X.exact₃ (homOfLE (hb i)) (homOfLE (s.monotone h)) (homOfLE (hb m)) rfl n (n + 1)
    rfl).isZero_of_both_isZero (hN _ _ hm) (hN _ _ (h.trans hm))

/-- If `H^n(b ≤ s i)` is zero for all `n` and all `i ≤ N`, then the map
`H^n(b ≤ s m) ⟶ H^n(s i ≤ s m)` is an epimorphism for all `i ≤ N`. -/
theorem epi_columnMap {i m : ℤ} (h : i ≤ m) (hi : i ≤ N) : Epi (X.columnMap s hb n h) :=
  (X.exact₃ (homOfLE (hb i)) (homOfLE (s.monotone h)) (homOfLE (hb m)) rfl n (n + 1)
    rfl).epi_f ((hN _ _ hi).eq_zero_of_tgt _)

variable {S : SpectralSequence A homologicalShape 1}
  {u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ X.imagePage s r h p q}

include u in
/-- Suppose that `H^n(b ≤ s m)` is zero for all `n` and all `m ≤ N`. Then the differentials out of
the position `(p, q)` are zero on all pages `r` with `p - r ≤ N`. -/
theorem page_d_eq_zero {p q r : ℤ} (h : 1 ≤ r) (hr : p - r ≤ N) (i : ℤ × ℤ) :
    (S.page r h).d (p, q) i = 0 := by
  by_cases hi : (homologicalShape r).Rel (p, q) i
  · obtain rfl : (p, q) + (-r, r - 1) = i := hi
    have h₁ : IsZero (X.imagePage s r h (p + -r) (q + (r - 1))) :=
      .of_epi (factorThruImage (X.transition s r h _ _))
        (isZero_H_of_le hN (show p + -r - r ≤ p + -r by lia) (by lia))
    exact (h₁.of_iso (u r h (p + -r) (q + (r - 1)))).eq_zero_of_tgt _
  · exact (S.page r h).shape _ _ hi

omit hN

section Step

variable (hS : X.IsAssociated s S u) {p q r r' : ℤ} {hrr' : r + 1 = r'} {h : 1 ≤ r} (h' : 1 ≤ r')
  {ε : (S.page r h).X (p, q) ⟶ (S.page r' h').X (p, q)}
  (hε : S.IsNextPageMap hrr' h (p, q) ε)
include hS hε

/-- The map to the next page is compatible with the maps from the sources. -/
theorem factorThruImage_comp_nextPageMap :
    (X.H (-(p + q))).map (homMk₁ (homOfLE (s.monotone (show p - r' ≤ p - r by lia))) (𝟙 _) :
        mk₁ (homOfLE (s.monotone (show p - r' ≤ p by lia))) ⟶
          mk₁ (homOfLE (s.monotone (show p - r ≤ p by lia)))) ≫
      factorThruImage (X.transition s r h p q) ≫ (u r h p q).inv ≫ ε =
        factorThruImage (X.transition s r' h' p q) ≫ (u r' h' p q).inv := by
  subst hrr'
  obtain ⟨⟨z, z₁, z₂⟩, -⟩ := hS.2 r h p q
  rw [← reassoc_of% z₁, Iso.hom_inv_id_assoc, hε, reassoc_of% z₂]
  simp

/-- The map to the next page is compatible with the maps from the column. -/
theorem columnMap_comp_nextPageMap :
    X.columnMap s hb (-(p + q)) (show p - r ≤ p by lia) ≫
      factorThruImage (X.transition s r h p q) ≫ (u r h p q).inv ≫ ε =
        X.columnMap s hb (-(p + q)) (show p - r' ≤ p by lia) ≫
          factorThruImage (X.transition s r' h' p q) ≫ (u r' h' p q).inv := by
  have h₁ := X.columnMap_comp s hb (n := -(p + q)) (show p - r' ≤ p by lia)
    (show p - r ≤ p by lia) (by lia) le_rfl
  have h₂ : (X.column s hb (-(p + q))).map (homOfLE (le_refl p)) = 𝟙 _ :=
    (X.column s hb (-(p + q))).map_id p
  rw [h₂, Category.id_comp] at h₁
  rw [← factorThruImage_comp_nextPageMap hS h' hε, ← h₁, Category.assoc]
  rfl

/-- The map to the next page is compatible with the maps to the targets. -/
private theorem nextPageMap_comp_ι (hd : ∀ i, (S.page r h).d (p, q) i = 0) :
    ε ≫ (u r' h' p q).hom ≫ Limits.image.ι (X.transition s r' h' p q) =
      (u r h p q).hom ≫ Limits.image.ι (X.transition s r h p q) ≫ (X.H (-(p + q))).map
        (homMk₁ (𝟙 _) (homOfLE (s.monotone (show p + r - 1 ≤ p + r' - 1 by lia))) :
          mk₁ (homOfLE (s.monotone (show p - 1 ≤ p + r - 1 by lia))) ⟶
            mk₁ (homOfLE (s.monotone (show p - 1 ≤ p + r' - 1 by lia)))) := by
  subst hrr'
  have := ShortComplex.isIso_iCycles ((S.page r h).sc (p, q)) (hd _)
  obtain ⟨-, y, y₁, y₂⟩ := hS.2 r h p q
  rw [← cancel_epi ((S.page r h).sc (p, q)).iCycles, ← y₁, reassoc_of% hε,
    ← ShortComplex.homology_π_ι_assoc, y₂]
  simp

end Step

/-! ### The limit page -/

/-- **Convergence.** Let `S` be a homological spectral sequence associated to the spectral object
`X`. Suppose that `H^n(b ≤ s m)` is zero for all `n` and all sufficiently small `m`, and that
sequential colimits are exact. Let `T` be a colimit of the objects `H_(p + q)(b ≤ s m)`, and let
`r₀` be a page after which the differentials out of `(p, q)` are zero. The limit page at `(p, q)` is
the colimit of the epimorphisms to the next pages. It is isomorphic to the quotient of the images of
`H_(p + q)(b ≤ s p)` and `H_(p + q)(b ≤ s (p - 1))` in `T`, by exactly one isomorphism compatible
with the maps from `H_(p + q)(b ≤ s p)`. -/
theorem existsUnique_iso_cokernel_imageSubobject [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] (hN : ∀ n, ∀ m ≤ N, IsZero ((X.column s hb n).obj m))
    (hS : X.IsAssociated s S u) {p q : ℤ} {c : Cocone (X.column s hb (-(p + q)))}
    (hc : IsColimit c) {r₀ : ℤ} (h₀ : 1 ≤ r₀)
    (hd : ∀ (r : ℤ) (h : 1 ≤ r), r₀ ≤ r → ∀ i, (S.page r h).d (p, q) i = 0)
    {ε : ∀ k : ℕ, (S.page (r₀ + k) (by lia)).X (p, q) ⟶
      (S.page (r₀ + (k + 1 : ℕ)) (by lia)).X (p, q)}
    (hε : ∀ k : ℕ, S.IsNextPageMap (show r₀ + (k : ℤ) + 1 = r₀ + ((k + 1 : ℕ) : ℤ) by lia)
      (by lia) (p, q) (ε k))
    {E : Cocone (Functor.ofSequence ε)} (hE : IsColimit E)
    (le : imageSubobject (c.ι.app (p - 1)) ≤ imageSubobject (c.ι.app p)) :
    ∃! Φ : E.pt ≅ cokernel (Subobject.ofLE _ _ le), ∀ k : ℕ,
      X.columnMap s hb (-(p + q)) (show p - (r₀ + k) ≤ p by lia) ≫
        factorThruImage (X.transition s (r₀ + k) (by lia) p q) ≫
          (u (r₀ + k) (by lia) p q).inv ≫ E.ι.app k ≫ Φ.hom =
        factorThruImageSubobject (c.ι.app p) ≫ cokernel.π _ := by
  have hr (k : ℕ) : 1 ≤ r₀ + (k : ℤ) := by lia
  have hdk (k : ℕ) := hd (r₀ + k) (hr k) (by lia)
  -- The maps from the column to the pages.
  let a (k : ℕ) : (X.column s hb (-(p + q))).obj p ⟶ (S.page (r₀ + k) (hr k)).X (p, q) :=
    X.columnMap s hb (-(p + q)) (show p - (r₀ + k) ≤ p by lia) ≫
      factorThruImage (X.transition s (r₀ + k) (hr k) p q) ≫ (u (r₀ + k) (hr k) p q).inv
  have ha (k : ℕ) : a k ≫ ε k = a (k + 1) := by
    simp only [a, Category.assoc]
    exact columnMap_comp_nextPageMap hS (hr (k + 1)) (hε k)
  have hw (k : ℕ) : a k ≫ E.ι.app k = a 0 ≫ E.ι.app 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← ha, ← E.w (homOfLE (Nat.le_add_right k 1)),
        Functor.ofSequence_map_homOfLE_succ]
      exact Category.assoc _ _ _
  let f := a 0 ≫ E.ι.app 0
  have hf : Epi f := by
    let k : ℕ := (p - r₀ - N).toNat
    have h₁ : Epi (a k) := epi_comp' (epi_columnMap hN _ (by lia)) (epi_comp _ _)
    have h₂ := epi_ι_app_of_ofSequence ε (fun k ↦ (hε k).epi) hE k
    rw [show f = a k ≫ E.ι.app k from (hw k).symm]
    exact epi_comp' h₁ h₂
  -- The sequence of the targets of the pages, which receives the column.
  let T : ℕ ⥤ ℤ := Monotone.functor (f := fun k : ℕ ↦ p + (r₀ + k) - 1) fun i j h ↦ by
    have := Int.ofNat_le.2 h
    dsimp only
    lia
  have hT : T.Final := (Monotone.final_functor_iff _).2 fun x ↦ ⟨(x - p - r₀ + 1).toNat, by lia⟩
  let V : ℕ ⥤ A :=
    { obj k := X.pageTarget s (r₀ + k) (hr k) p q
      map h := (X.H (-(p + q))).map (homMk₁ (𝟙 _) (homOfLE (s.monotone (leOfHom (T.map h)))))
      map_id m := (congrArg (X.H _).map (Subsingleton.elim _ _)).trans ((X.H _).map_id _)
      map_comp f g := (congrArg (X.H _).map (Subsingleton.elim _ _)).trans ((X.H _).map_comp _ _) }
  let e : Functor.ofSequence ε ⟶ V := NatTrans.ofSequence
    (fun k ↦ (u (r₀ + k) (hr k) p q).hom ≫ Limits.image.ι (X.transition s (r₀ + k) (hr k) p q))
    fun k ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (nextPageMap_comp_ι hS (hr (k + 1)) (hε k) (hdk k)).trans (Category.assoc _ _ _).symm
  let κ : T ⋙ X.column s hb (-(p + q)) ⟶ V :=
    { app k := X.columnMap s hb (-(p + q)) (show p - 1 ≤ p + (r₀ + k) - 1 by lia)
      naturality i j h := (X.columnMap_comp s hb _ _ le_rfl (leOfHom (T.map h))).symm }
  let β : (Functor.const ℕ).obj ((X.column s hb (-(p + q))).obj (p - 1)) ⟶
      T ⋙ X.column s hb (-(p + q)) :=
    { app k := (X.column s hb (-(p + q))).map (homOfLE (show p - 1 ≤ p + (r₀ + k) - 1 by lia))
      naturality i j h := (Category.id_comp _).trans ((congrArg _ (Subsingleton.elim _ _)).trans
        ((X.column s hb (-(p + q))).map_comp _ (T.map h))) }
  have hT₀ : p ≤ T.obj 0 := by
    change p ≤ p + (r₀ + (0 : ℕ)) - 1
    lia
  have hl : a 0 ≫ e.app 0 = (X.column s hb (-(p + q))).map (homOfLE hT₀) ≫ κ.app 0 := by
    refine Eq.trans ?_ (X.columnMap_comp s hb (show p - (r₀ + (0 : ℕ)) ≤ p by lia)
      (show p - 1 ≤ p + (r₀ + (0 : ℕ)) - 1 by lia) (by lia) (by lia))
    change (_ ≫ _ ≫ _) ≫ _ ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.image.fac]
  have hT' (k : ℕ) : p - 1 ≤ T.obj k := by
    change p - 1 ≤ p + (r₀ + k) - 1
    lia
  have key := existsUnique_iso_cokernel_of_sequences e
    (fun k ↦ inferInstanceAs (Mono ((u (r₀ + k) (hr k) p q).hom ≫ _))) κ β
    (NatTrans.ext (funext fun k ↦ (X.exact_columnMap s hb (hT' k)).choose))
    (fun k ↦ (X.exact_columnMap s hb (hT' k)).choose_spec) hE
    ((Functor.Final.isColimitWhiskerEquiv T c).symm hc) (a 0) _ hl hf
    (fun k ↦ c.w (homOfLE (hT' k)))
    (c.w (homOfLE hT₀)) le
  refine (existsUnique_congr fun Φ ↦ ?_).1 key
  have hk (k : ℕ) : X.columnMap s hb (-(p + q)) (show p - (r₀ + k) ≤ p by lia) ≫
      factorThruImage (X.transition s (r₀ + k) (hr k) p q) ≫
        (u (r₀ + k) (hr k) p q).inv ≫ E.ι.app k ≫ Φ.hom = f ≫ Φ.hom := by
    refine Eq.trans ?_ (congrArg (· ≫ Φ.hom) (hw k))
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm
  exact ⟨fun h k ↦ (hk k).trans h, fun h ↦ (hk 0).symm.trans (h 0)⟩

end Abelian.SpectralObject

end CategoryTheory
