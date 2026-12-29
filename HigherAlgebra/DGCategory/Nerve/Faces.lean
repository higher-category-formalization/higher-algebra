module

public import HigherAlgebra.DGCategory.Nerve.Functor
public import HigherAlgebra.DGCategory.Nerve.Quasicategory
public import Mathlib.Algebra.Homology.QuasiIso

import HigherAlgebra.DGCategory.Nerve.LowSimplices
import HigherAlgebra.Homology.CyclesAndBoundaries

/-!
# Families with given faces

Let `x` be a coherent family on `Fin (M + 1)` and let `0 < i < M`. The faces of `x` opposite to the
other elements `j ≠ i` contain the elements of `x` at all subsets except the full one and the
complement of `i`. We may add an arbitrary element `w` to the element of `x` at the full subset if
we add the differential of `w`, up to a sign, to the element at the complement of `i`. The new
family `D.changeTop x i w` is coherent, and we show that all coherent families with the same faces
opposite to `j ≠ i` are of this form.

We deduce two lifting properties for a differential graded functor `F` that is surjective on
homogeneous elements. A coherent family can be lifted along `F` if its faces opposite to `j ≠ i` are
lifted to the faces of a coherent family. If `F` is also a quasi-isomorphism on all complexes of
morphisms, the face opposite to `i` can be prescribed as well.
-/

public section

open CategoryTheory Finset

universe w₁ w₂ w v u

namespace HigherAlgebra

namespace DGNerve

variable {M : ℕ} {i : Fin (M + 1)}

/-- The ends of the full subset. -/
theorem HasEnds.eq_zero_and_eq_last {a b : Fin (M + 1)} {m : ℤ}
    (s : HasEnds (univ : Finset (Fin (M + 1))) a b m) : a = 0 ∧ b = Fin.last M :=
  ⟨le_antisymm (s.2.2.2.1 0 (mem_univ _)).1 (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (s.2.2.2.1 (Fin.last M) (mem_univ _)).2⟩

/-- The full subset does not lie in a horn. -/
theorem not_inHorn_univ : ¬ InHorn i univ := fun ⟨j, _, h⟩ => h (mem_univ j)

/-- The complement of `i` does not lie in the horn at `i`. -/
theorem not_inHorn_erase : ¬ InHorn i (univ.erase i) := fun ⟨_, hj, h⟩ =>
  h (mem_erase.2 ⟨hj, mem_univ _⟩)

/-- Only the full subset and the complement of `i` do not lie in the horn at `i`. -/
theorem eq_univ_or_eq_erase_or_inHorn (i : Fin (M + 1)) (I : Finset (Fin (M + 1))) :
    I = univ ∨ I = univ.erase i ∨ InHorn i I := by
  by_cases h : InHorn i I
  · exact .inr (.inr h)
  simp only [InHorn, not_exists, not_and, not_not] at h
  by_cases hi : i ∈ I
  · refine .inl (eq_univ_of_forall fun j => ?_)
    by_cases hj : j = i
    · exact hj ▸ hi
    · exact h j hj
  · refine .inr (.inl (ext fun j => ?_))
    rw [mem_erase, and_iff_left (mem_univ j)]
    exact ⟨fun hj e => hi (e ▸ hj), h j⟩

/-- A proper subset of the complement of `i` lies in the horn at `i`. -/
theorem inHorn_of_ssubset_erase {I : Finset (Fin (M + 1))} (h : I ⊂ univ.erase i) :
    InHorn i I := by
  obtain ⟨j, hj, h'⟩ := (ssubset_iff_exists_subset_erase.1 h)
  exact ⟨j, (mem_erase.1 hj).1, fun hI => (mem_erase.1 (h' hI)).1 rfl⟩

/-- The ends of the complement of `i` are the ends of the full subset if `i` is not an end. -/
theorem HasEnds.of_erase {a b : Fin (M + 1)} {m : ℤ} (s : HasEnds (univ.erase i) a b m)
    (h₀ : 0 < i) (h₁ : i < Fin.last M) : HasEnds univ a b (m + 1) := by
  have h₂ := (s.2.2.2.1 0 (by simp [h₀.ne])).1
  have h₃ := (s.2.2.2.1 (Fin.last M) (by simp [h₁.ne'])).2
  have h₄ := card_erase_add_one (mem_univ i)
  have h₅ := s.2.2.2.2
  exact ⟨mem_univ _, mem_univ _, s.2.2.1,
    fun j _ => ⟨h₂.trans (Fin.zero_le _), (Fin.le_last _).trans h₃⟩, by lia⟩

end DGNerve

open DGNerve

namespace DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The family `D.changeTop x i w` is obtained from `x` by adding `w` to the element at the full
subset and the differential of `w`, up to a sign, to the element at the complement of `i`. -/
@[expose]
def changeTop {M : ℕ} (x : D.Family M) (i : Fin (M + 1))
    (w : ∀ (a b : Fin (M + 1)) (m : ℤ), (D.Map (x.1 a) (x.1 b)).X m) : D.Family M :=
  ⟨x.1, fun I {a b m} s => x.2 I s + if I = univ then w a b m else if I = univ.erase i then
    signAt univ i • (D.Map (x.1 a) (x.1 b)).d (m + 1) m (w a b (m + 1)) else 0⟩

variable {D}

section

variable {M : ℕ} {x : D.Family M} {i : Fin (M + 1)}
  {w : ∀ (a b : Fin (M + 1)) (m : ℤ), (D.Map (x.1 a) (x.1 b)).X m}
  {I : Finset (Fin (M + 1))} {a b : Fin (M + 1)} {m : ℤ}

private theorem coeff_eq_zero (x : D.Family M) (s : ¬ HasEnds I a b m) : D.coeff x I a b m = 0 :=
  dite_eq_right s

private theorem coeff_changeTop_univ (s : HasEnds univ a b m) :
    D.coeff (D.changeTop x i w) univ a b m = D.coeff x univ a b m + w a b m := by
  rw [coeff_of _ s, coeff_of _ s]
  exact congrArg _ (ite_eq_left rfl)

private theorem coeff_changeTop_erase (s : HasEnds (univ.erase i) a b m) :
    D.coeff (D.changeTop x i w) (univ.erase i) a b m =
      D.coeff x (univ.erase i) a b m + signAt univ i • (D.Map _ _).d (m + 1) m (w a b (m + 1)) := by
  rw [coeff_of _ s, coeff_of _ s]
  exact congrArg _ ((ite_eq_right (by simp)).trans (ite_eq_left rfl))

private theorem coeff_changeTop (h : InHorn i I) :
    D.coeff (D.changeTop x i w) I a b m = D.coeff x I a b m := by
  by_cases s : HasEnds I a b m
  · rw [coeff_of _ s, coeff_of _ s]
    refine (congrArg _ ((ite_eq_right ?_).trans (ite_eq_right ?_))).trans (add_zero _)
    · rintro rfl
      exact not_inHorn_univ h
    · rintro rfl
      exact not_inHorn_erase h
  · exact (coeff_eq_zero _ s).trans (coeff_eq_zero x s).symm

private theorem inHorn_above (_ : HasEnds univ a b m) (hi : i ∈ between univ a b) {j}
    (hj : j ∈ between univ a b) : InHorn i (above univ j) :=
  ⟨a, by grind, by grind⟩

private theorem inHorn_below (_ : HasEnds univ a b m) (hi : i ∈ between univ a b) {j}
    (hj : j ∈ between univ a b) : InHorn i (below univ j) :=
  ⟨b, by grind, by grind⟩

private theorem boundary_changeTop_univ (s : HasEnds univ a b m) (hi : i ∈ between univ a b) :
    D.boundary x.1 (D.coeff (D.changeTop x i w)) univ a b m =
      D.boundary x.1 (D.coeff x) univ a b m + D.diff (w a b m) := by
  have hd (m' : ℤ) (h : m' = m) : (D.Map _ _).d m' (m - 1) (w a b m') = D.diff (w a b m) := by
    subst h
    rfl
  unfold boundary
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, add_right_comm]
  congr 1
  · rw [coeff_changeTop_erase (s.erase hi), hd _ (sub_add_cancel m 1),
      coeff_changeTop (inHorn_above s hi hi), coeff_changeTop (inHorn_below s hi hi),
      add_sub_right_comm, smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hji, hj⟩ := mem_erase.1 hj
    rw [coeff_changeTop ⟨j, hji, by simp⟩, coeff_changeTop (inHorn_above s hi hj),
      coeff_changeTop (inHorn_below s hi hj)]

variable (w) in
/-- Changing the top of a coherent family gives a coherent family. -/
theorem IsCoherent.changeTop (hx : D.IsCoherent x) (h₀ : 0 < i) (h₁ : i < Fin.last M) :
    D.IsCoherent (D.changeTop x i w) := by
  refine (isCoherent_iff _).2 fun I a b m s => ?_
  have h := (isCoherent_iff x).1 hx I a b m s
  change D.diff _ = D.boundary x.1 _ I a b m
  obtain rfl | rfl | hI := eq_univ_or_eq_erase_or_inHorn i I
  · obtain ⟨rfl, rfl⟩ := s.eq_zero_and_eq_last
    rw [boundary_changeTop_univ s (by simp [h₀, h₁]), coeff_changeTop_univ s, ← h]
    exact map_add _ _ _
  · rw [coeff_changeTop_erase s, boundary_congr x.1 _ s fun I' a b m hI _ =>
      coeff_changeTop (inHorn_of_ssubset_erase hI), ← h]
    refine (map_add _ _ _).trans ((congrArg _ ?_).trans (add_zero _))
    refine (map_zsmul ((D.Map _ _).d m (m - 1)).hom _ _).trans ?_
    exact (congrArg _ (D.d_d _ _ _ _)).trans (smul_zero _)
  · rw [coeff_changeTop hI, boundary_congr x.1 _ s fun I' a b m hI' _ =>
      coeff_changeTop (hI.mono hI'.1), ← h]

private theorem changeTop_zero : D.changeTop x i (fun _ _ _ => 0) = x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m s
  refine (congrArg (x.2 I s + ·) ?_).trans (add_zero _)
  split_ifs
  · rfl
  · exact (congrArg _ (map_zero _)).trans (smul_zero _)
  · rfl

/-- Changing the top does not change the faces opposite to the elements `j ≠ i`. -/
theorem pullback_changeTop {l : ℕ} (α : Fin (l + 1) →o Fin (M + 1)) (hα : Function.Injective α)
    (h : InHorn i (univ.image α)) : D.pullback α (D.changeTop x i w) = D.pullback α x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b m s
  rw [pullback_snd_of_injOn α _ s hα.injOn, pullback_snd_of_injOn α _ s hα.injOn]
  exact (coeff_of _ _).symm.trans ((coeff_changeTop
    (h.mono (image_subset_image (subset_univ J)))).trans (coeff_of _ _))

end

/-- Two families agree at the subsets contained in a common face. -/
theorem exists_eq_mk_of_faces {n : ℕ} {x y : D.Family (n + 1)} (P : Fin (n + 2) → Prop)
    (hP : ∀ a, ∃ j, P j ∧ j ≠ a)
    (h : ∀ j, P j → D.pullback (SimplexCategory.δ j).toOrderHom x =
      D.pullback (SimplexCategory.δ j).toOrderHom y) :
    ∃ f : (∀ (I : Finset (Fin (n + 2))) {a b : Fin (n + 2)} {m : ℤ}, HasEnds I a b m →
        (D.Map (x.1 a) (x.1 b)).X m), y = ⟨x.1, f⟩ ∧
      ∀ j I a b m (s : HasEnds I a b m), P j → j ∉ I → f I s = x.2 I s := by
  obtain ⟨X, g⟩ := x
  obtain ⟨Y, f⟩ := y
  obtain rfl : X = Y := by
    funext a
    obtain ⟨j, hj, hja⟩ := hP a
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hja.symm
    exact congrArg (fun z => z.1 a) (h j hj)
  refine ⟨f, rfl, fun j I a b m s hj hI => ?_⟩
  obtain ⟨l, α, a, b, hα, rfl, rfl, rfl, s₀⟩ := s.exists_orderHom
  obtain ⟨β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (SimplexCategory.Hom.mk α) j
    fun a ha => hI (mem_image.2 ⟨a, mem_univ a, ha⟩)
  obtain rfl : α = (SimplexCategory.δ j).toOrderHom.comp β.toOrderHom :=
    congrArg SimplexCategory.Hom.toOrderHom hβ
  have h' : D.pullback _ (⟨X, f⟩ : D.Family (n + 1)) = D.pullback _ ⟨X, g⟩ :=
    (pullback_comp _ _ β.toOrderHom).trans
      ((congrArg _ (h j hj).symm).trans (pullback_comp _ _ _).symm)
  have := eq_of_heq (heq_snd h' s₀ s₀ rfl rfl rfl)
  rwa [pullback_snd_of_injOn _ _ s₀ hα.injOn, pullback_snd_of_injOn _ _ s₀ hα.injOn] at this

/-- The element of a coherent family at the complement of `i` is determined by the elements at the
full subset and at the subsets in the horn. -/
private theorem coeff_erase_eq {M : ℕ} {X : Fin (M + 1) → C}
    {F G : ∀ (_ : Finset (Fin (M + 1))) (a b : Fin (M + 1)) (m : ℤ), (D.Map (X a) (X b)).X m}
    {i a b : Fin (M + 1)} {m : ℤ} (s : HasEnds univ a b (m + 1)) (hi : i ∈ between univ a b)
    (hF : ∀ I a b m, InHorn i I → F I a b m = G I a b m)
    (h : D.boundary X F univ a b (m + 1) = D.boundary X G univ a b (m + 1)) :
    F (univ.erase i) a b m = G (univ.erase i) a b m := by
  unfold boundary at h
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, hF _ _ _ _ (inHorn_above s hi hi),
    hF _ _ _ _ (inHorn_below s hi hi), sum_congr rfl fun j hj => by
      obtain ⟨hji, hj⟩ := mem_erase.1 hj
      rw [hF _ _ _ _ ⟨j, hji, by simp⟩, hF _ _ _ _ (inHorn_above s hi hj),
        hF _ _ _ _ (inHorn_below s hi hj)], add_left_inj] at h
  have h' := congrArg (fun z => signAt univ i • z) h
  simp only [smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul, sub_left_inj] at h'
  have key (m' : ℤ) (e : m' = m) (h : F (univ.erase i) a b m' = G (univ.erase i) a b m') :
      F (univ.erase i) a b m = G (univ.erase i) a b m := e ▸ h
  exact key _ (add_sub_cancel_right m 1) h'

/-- Two coherent families with the same faces opposite to the elements `j ≠ i` differ by a change of
the top. -/
theorem exists_eq_changeTop {n : ℕ} {x y : D.Family (n + 2)} (hx : D.IsCoherent x)
    (hy : D.IsCoherent y) {i : Fin (n + 3)} (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    (h : ∀ j, j ≠ i → D.pullback (SimplexCategory.δ j).toOrderHom x =
      D.pullback (SimplexCategory.δ j).toOrderHom y) :
    ∃ w, y = D.changeTop x i w := by
  obtain ⟨f, rfl, hf⟩ := exists_eq_mk_of_faces (· ≠ i) (fun a => by
    obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, a}) (t := univ)
      (card_le_two.trans_lt (by simp))
    exact ⟨j, by grind⟩) h
  let y : D.Family (n + 2) := ⟨x.1, f⟩
  let w (a b : Fin (n + 3)) (m : ℤ) : (D.Map (x.1 a) (x.1 b)).X m :=
    D.coeff y univ a b m - D.coeff x univ a b m
  let z : D.Family (n + 2) := D.changeTop x i w
  have hz : D.IsCoherent z := hx.changeTop w h₀ h₁
  have hI' I a b m (hI : InHorn i I) : D.coeff y I a b m = D.coeff z I a b m := by
    refine Eq.trans ?_ (coeff_changeTop (x := x) (w := w) hI).symm
    by_cases s : HasEnds I a b m
    · obtain ⟨j, hj, hjI⟩ := hI
      rw [coeff_of y s, coeff_of x s]
      exact hf j I a b m s hj hjI
    · exact (coeff_eq_zero y s).trans (coeff_eq_zero x s).symm
  have hu {a b m} (s : HasEnds univ a b m) : D.coeff y univ a b m = D.coeff z univ a b m :=
    ((coeff_changeTop_univ (x := x) (w := w) s).trans (add_sub_cancel _ _)).symm
  refine ⟨w, Sigma.ext rfl (heq_of_eq ?_)⟩
  funext I a b m s
  refine (coeff_of y s).symm.trans (Eq.trans ?_ (coeff_of z s))
  obtain rfl | rfl | hI := eq_univ_or_eq_erase_or_inHorn i I
  · exact hu s
  · have s' := s.of_erase h₀ h₁
    obtain ⟨rfl, rfl⟩ := s'.eq_zero_and_eq_last
    refine coeff_erase_eq s' (by simp [h₀, h₁]) hI' ?_
    exact ((isCoherent_iff y).1 hy _ _ _ _ s').symm.trans
      ((congrArg D.diff (hu s')).trans ((isCoherent_iff z).1 hz _ _ _ _ s'))
  · exact hI' _ _ _ _ hI

end DGCategory

namespace DGFunctor

open DGCategory

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂} {D₁ : DGCategory.{w₁, v} k C₁}
  {D₂ : DGCategory.{w₂, v} k C₂} (F : DGFunctor D₁ D₂)

private theorem mapFamily_changeTop {M : ℕ} (x : D₁.Family M) (i : Fin (M + 1))
    (w : ∀ (a b : Fin (M + 1)) (m : ℤ), (D₁.Map (x.1 a) (x.1 b)).X m) :
    F.mapFamily (D₁.changeTop x i w) =
      D₂.changeTop (F.mapFamily x) i fun a b m => F.mapHom (w a b m) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m s
  refine (F.mapHom_add _ _).trans (congrArg _ ?_)
  refine (apply_ite F.mapHom _ _ _).trans (congrArg (ite _ _) ?_)
  refine (apply_ite F.mapHom _ _ _).trans (congrArg₂ (ite _) ?_ F.mapHom_zero)
  exact (map_zsmul ((F.map _ _).f _).hom _ _).trans (congrArg _ (F.mapHom_d _ _))

variable {F}

/-- Let `F` be surjective on homogeneous elements and a quasi-isomorphism on all complexes of
morphisms. A coherent family of dimension `1` can be lifted to one with given objects. -/
theorem exists_lift_one (hF : ∀ X Y n, Function.Surjective ((F.map X Y).f n))
    (hF' : ∀ X Y, QuasiIso (F.map X Y)) {y : D₂.Family 1} (hy : D₂.IsCoherent y) {X₀ X₁ : C₁}
    (h₀ : F.obj X₀ = y.1 0) (h₁ : F.obj X₁ = y.1 1) :
    ∃ x : D₁.Family 1, D₁.IsCoherent x ∧ F.mapFamily x = y ∧ x.1 0 = X₀ ∧ x.1 1 = X₁ := by
  replace hy : D₂.diff (edgeData y).2.2 = 0 := (isCoherent_one_iff y).1 hy
  change _ = (edgeData y).1 at h₀
  change _ = (edgeData y).2.1 at h₁
  suffices ∃ x : D₁.Family 1, D₁.IsCoherent x ∧ edgeData (F.mapFamily x) = edgeData y ∧
      x.1 0 = X₀ ∧ x.1 1 = X₁ from
    this.imp fun _ h => ⟨h.1, edgeData_bijective.1 h.2.1, h.2.2⟩
  generalize edgeData y = e at hy h₀ h₁ ⊢
  obtain ⟨_, _, g⟩ := e
  subst h₀ h₁
  have := hF' X₀ X₁
  obtain ⟨f, hf, rfl⟩ := exists_lift_of_quasiIso_of_surjective (F.map X₀ X₁) (hF _ _)
    (sub_add_cancel 0 1) 0 isCycle_zero g (hy.trans (map_zero _).symm)
  obtain ⟨x, hx⟩ := edgeData_bijective.2 (⟨X₀, X₁, f⟩ : Σ X Y, (D₁.Map X Y).X 0)
  have hx' : D₁.diff (edgeData x).2.2 = 0 := by
    rw [hx]
    exact hf
  refine ⟨x, (isCoherent_one_iff x).2 hx', ?_, congrArg (fun e => e.1) hx,
    congrArg (fun e => e.2.1) hx⟩
  exact congrArg (fun e : Σ X Y, (D₁.Map X Y).X 0 =>
    (⟨F.obj e.1, F.obj e.2.1, F.mapHom e.2.2⟩ : Σ X Y, (D₂.Map X Y).X 0)) hx

variable {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
  {x : D₁.Family (n + 2)} (hx : D₁.IsCoherent x)

include h₀ h₁ hx

/-- Let `F` be surjective on homogeneous elements. A coherent family `y` can be lifted along `F` if
its faces opposite to the elements `j ≠ i` are lifted to the faces of a coherent family `x`. -/
theorem exists_lift_of_faces (hF : ∀ X Y n, Function.Surjective ((F.map X Y).f n))
    {y : D₂.Family (n + 2)} (hy : D₂.IsCoherent y)
    (h : ∀ j, j ≠ i → F.mapFamily (D₁.pullback (SimplexCategory.δ j).toOrderHom x) =
      D₂.pullback (SimplexCategory.δ j).toOrderHom y) :
    ∃ x' : D₁.Family (n + 2), D₁.IsCoherent x' ∧ F.mapFamily x' = y ∧
      ∀ j, j ≠ i → D₁.pullback (SimplexCategory.δ j).toOrderHom x' =
        D₁.pullback (SimplexCategory.δ j).toOrderHom x := by
  obtain ⟨w, rfl⟩ := exists_eq_changeTop (F.isCoherent_mapFamily hx) hy h₀ h₁ fun j hj =>
    (F.pullback_mapFamily _ x).trans (h j hj)
  choose w' hw using fun a b m => hF (x.1 a) (x.1 b) m (w a b m)
  refine ⟨D₁.changeTop x i w', hx.changeTop w' h₀ h₁, ?_, fun j hj => ?_⟩
  · rw [mapFamily_changeTop]
    exact congrArg _ (funext₃ hw)
  · exact pullback_changeTop _ Fin.succAbove_right_injective ⟨j, hj, fun h => by
      obtain ⟨a, -, ha⟩ := mem_image.1 h
      exact Fin.succAbove_ne j a ha⟩

/-- Let `F` be surjective on homogeneous elements and a quasi-isomorphism on all complexes of
morphisms. A coherent family `x` can be changed in such a way that its image and its faces opposite
to the elements `j ≠ i` do not change and that its face opposite to `i` is a given coherent family
with the same image and the same boundary. -/
theorem exists_lift_of_face (hF : ∀ X Y n, Function.Surjective ((F.map X Y).f n))
    (hF' : ∀ X Y, QuasiIso (F.map X Y)) {y : D₁.Family (n + 1)} (hy : D₁.IsCoherent y)
    (h : F.mapFamily y = F.mapFamily (D₁.pullback (SimplexCategory.δ i).toOrderHom x))
    (h' : ∀ j : Fin (n + 2), D₁.pullback (SimplexCategory.δ j).toOrderHom y =
      D₁.pullback (SimplexCategory.δ j).toOrderHom
        (D₁.pullback (SimplexCategory.δ i).toOrderHom x)) :
    ∃ x' : D₁.Family (n + 2), D₁.IsCoherent x' ∧ F.mapFamily x' = F.mapFamily x ∧
      (∀ j, j ≠ i → D₁.pullback (SimplexCategory.δ j).toOrderHom x' =
        D₁.pullback (SimplexCategory.δ j).toOrderHom x) ∧
      D₁.pullback (SimplexCategory.δ i).toOrderHom x' = y := by
  let δ := (SimplexCategory.δ i).toOrderHom
  have hδ : Function.Injective δ := Fin.succAbove_right_injective
  let z := D₁.pullback δ x
  have hz : D₁.IsCoherent z := hx.pullback _
  obtain ⟨f, rfl, hf⟩ := exists_eq_mk_of_faces (x := z) (fun _ => True)
    (fun a => (exists_ne a).imp fun _ hj => ⟨trivial, hj⟩) fun j _ => (h' j).symm
  let y : D₁.Family (n + 1) := ⟨z.1, f⟩
  -- `c` is the difference of the top elements of `y` and `z`
  let c (a b : Fin (n + 2)) (m : ℤ) : (D₁.Map (x.1 (δ a)) (x.1 (δ b))).X m :=
    D₁.coeff y univ a b m - D₁.coeff z univ a b m
  have hc {a b m} (s : HasEnds univ a b m) : IsCycle (c a b m) ∧ F.mapHom (c a b m) = 0 := by
    refine ⟨(isCycle_iff (j := m - 1) (by simp) _).2 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_)), ?_⟩
    · refine ((isCoherent_iff y).1 hy _ _ _ _ s).trans (Eq.trans ?_
        ((isCoherent_iff z).1 hz _ _ _ _ s).symm)
      refine boundary_congr z.1 _ s fun I a b m hI s => ?_
      obtain ⟨j, hj, hI⟩ := ssubset_iff_exists_subset_erase.1 hI
      rw [coeff_of y s, coeff_of z s]
      exact hf j I a b m s trivial fun hh => (mem_erase.1 (hI hh)).1 rfl
    · refine (F.mapHom_sub _ _).trans (sub_eq_zero.2 ?_)
      rw [coeff_of y s, coeff_of z s]
      exact eq_of_heq (heq_snd h s s rfl rfl rfl)
  have hw (a b : Fin (n + 3)) (m : ℤ) : ∃ w : (D₁.Map (x.1 a) (x.1 b)).X m, F.mapHom w = 0 ∧
      ∀ a' b', δ a' = a → δ b' = b → ∀ m', m' + 1 = m → HasEnds univ a' b' m' →
        HEq ((D₁.Map _ _).d m m' w) (signAt univ i • c a' b' m') := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (sub_add_cancel m 1).symm⟩
    by_cases h : ∃ a' b', δ a' = a ∧ δ b' = b ∧ HasEnds univ a' b' m
    · obtain ⟨a, b, rfl, rfl, s⟩ := h
      have := hF' (x.1 (δ a)) (x.1 (δ b))
      obtain ⟨w, h₁, h₂⟩ := exists_lift_of_quasiIso_of_surjective (F.map _ _) (hF _ _) rfl
        (signAt univ i • c a b m) (fun j => by rw [map_zsmul, (hc s).1, smul_zero]) 0 (by
          rw [map_zero, map_zsmul]
          exact ((congrArg _ (hc s).2).trans (smul_zero _)).symm)
      refine ⟨w, h₂, fun a' b' ha hb m' hm _ => ?_⟩
      obtain rfl := hδ ha
      obtain rfl := hδ hb
      obtain rfl : m' = m := add_right_cancel hm
      exact heq_of_eq h₁
    · refine ⟨0, F.mapHom_zero, fun a' b' ha hb m' hm s => (h ⟨a', b', ha, hb, ?_⟩).elim⟩
      obtain rfl : m' = m := add_right_cancel hm
      exact s
  choose w hw₀ hw using hw
  refine ⟨D₁.changeTop x i w, hx.changeTop w h₀ h₁, ?_, fun j hj => ?_, ?_⟩
  · rw [mapFamily_changeTop]
    exact (congrArg _ (funext₃ hw₀)).trans changeTop_zero
  · exact pullback_changeTop _ Fin.succAbove_right_injective ⟨j, hj, fun h => by
      obtain ⟨a, -, ha⟩ := mem_image.1 h
      exact Fin.succAbove_ne j a ha⟩
  · refine Sigma.ext rfl (heq_of_eq ?_)
    funext I a b m s
    have s' := s.image δ hδ.injOn
    have hz' : D₁.coeff z I a b m = D₁.coeff x (I.image δ) (δ a) (δ b) m :=
      pullbackCoeff_of_injOn δ x s hδ.injOn
    rw [pullback_snd_of_injOn _ _ s hδ.injOn, ← coeff_of _ s']
    by_cases hI : I = univ
    · subst hI
      have im : univ.image δ = univ.erase i := by
        ext j
        simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
        exact Fin.exists_succAbove_eq_iff
      rw [im] at s' hz' ⊢
      rw [coeff_changeTop_erase s', eq_of_heq (hw _ _ _ a b rfl rfl m rfl s), smul_smul, ← pow_add,
        Even.neg_one_pow ⟨_, rfl⟩, one_smul, ← hz']
      exact (add_sub_cancel _ _).trans (coeff_of y s)
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by simpa [eq_univ_iff_forall] using hI
      rw [coeff_changeTop ⟨δ j, Fin.succAbove_ne i j, by simpa [hδ.eq_iff] using hj⟩, ← hz',
        coeff_of z s]
      exact (hf j I a b m s trivial hj).symm

end DGFunctor

end HigherAlgebra
