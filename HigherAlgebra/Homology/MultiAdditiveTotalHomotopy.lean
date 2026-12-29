module

public import HigherAlgebra.Homology.MultiAdditiveTotalDesc
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic.Ring

/-!
# The total complex and chain homotopies

Let `T` be the extension of a multi-additive functor `F` to nonnegatively graded chain complexes. We
show that `T` sends families of homotopic chain maps to homotopic chain maps. So it preserves
homotopy equivalences.

It is enough to change the chain map in one variable `i`. On the summand of a family of degrees `p`
the homotopy is `F` applied to the given homotopy in the variable `i` and to the chain maps in the
other variables, with the sign `(-1) ^ ∑ j with j < i, p j`. The terms with the differentials of the
other variables cancel, because the homotopy raises the degree of `i` by one.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w

namespace HigherAlgebra.MultiAdditive

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]
  {F : (∀ j, A j) ⥤ B} {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ}

namespace TotalComplexData

variable (t : NatTotalComplexData F T) {K L : ∀ j, ChainComplex (A j) ℕ}

section Homotopy

variable (f : K ⟶ L) (i : J) {g : K i ⟶ L i} (h : Homotopy (f i) g)

/-- The family of degrees `p` with `p i` replaced by `p i + 1`. -/
private abbrev raise (p : J → ℕ) : J → ℕ := Function.update p i (p i + 1)

private lemma sum_raise (p : J → ℕ) : ∑ j, raise i p j = ∑ j, p j + 1 := by
  rw [raise, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p]
  omega

omit [Fintype J] in
private lemma lowerDegree_raise_self (p : J → ℕ) : lowerDegree (raise i p) i = p := by
  simp

omit [Fintype J] in
private lemma lowerDegree_raise (p : J → ℕ) {k : J} (hk : k ≠ i) :
    lowerDegree (raise i p) k = raise i (lowerDegree p k) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hk.symm]
  · by_cases hj' : j = k
    · subst hj'
      simp [hj]
    · simp [hj, hj']

/-- The homotopy in the variable `i` and the chain maps in the other variables. -/
private def homMap (p : J → ℕ) : termFamily K p ⟶ termFamily L (raise i p) := fun j =>
  if e : j = i then by subst e; exact h.hom _ _
  else (f j).f (p j) ≫ ((L j).XIsoOfEq (Function.update_of_ne e _ _).symm).hom

private lemma comp_XIsoOfEq {C : Type*} [Category* C] [Preadditive C] {M N : ChainComplex C ℕ}
    (x : ∀ m n, M.X m ⟶ N.X n) {a a' b b' : ℕ} (ha : a = a') (hb : b = b') :
    x a b ≫ (N.XIsoOfEq hb).hom = (M.XIsoOfEq ha).hom ≫ x a' b' := by
  subst ha hb
  simp

/-- The homotopy on the total complex. -/
private noncomputable def homotopyHom (m n : ℕ) : (T.obj K).X m ⟶ (T.obj L).X n :=
  t.desc fun p _ => if hq : ∑ j, raise i p j = n then
    (-1 : ℤ) ^ (∑ j with j < i, p j) • F.map (homMap f i h p) ≫ t.ι L n (raise i p) hq else 0


private lemma sum_lt_update (p : J → ℕ) {k l : J} (hkl : l ≤ k) (c : ℕ) :
    ∑ j with j < l, Function.update p k c j = ∑ j with j < l, p j :=
  Finset.sum_congr rfl fun _ hj =>
    Function.update_of_ne ((Finset.mem_filter.1 hj).2.trans_le hkl).ne _ _

private lemma sum_lt_raise (p : J → ℕ) {l : J} (hl : i < l) :
    ∑ j with j < l, raise i p j = ∑ j with j < l, p j + 1 := by
  have h : i ∈ Finset.univ.filter (· < l) := by simpa using hl
  rw [raise, Finset.sum_update_of_mem h, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h p]
  omega

/-- The term of the variable `k` in the homotopy after the differential. -/
private noncomputable def termL (n : ℕ) (p : J → ℕ) (k : J) :
    F.obj (termFamily K p) ⟶ (T.obj L).X n :=
  if hq : p k ≠ 0 ∧ ∑ j, raise i (lowerDegree p k) j = n then
    ((-1 : ℤ) ^ (∑ j with j < k, p j) * (-1) ^ (∑ j with j < i, lowerDegree p k j)) •
      F.map (partialDifferential K p k ≫ homMap f i h (lowerDegree p k)) ≫ t.ι L n _ hq.2 else 0

/-- The term of the variable `k` in the differential after the homotopy. -/
private noncomputable def termR (n : ℕ) (p : J → ℕ) (k : J) :
    F.obj (termFamily K p) ⟶ (T.obj L).X n :=
  if hq : ∑ j, lowerDegree (raise i p) k j = n then
    ((-1 : ℤ) ^ (∑ j with j < i, p j) * (-1) ^ (∑ j with j < k, raise i p j)) •
      F.map (homMap f i h p ≫ partialDifferential L (raise i p) k) ≫ t.ι L n _ hq else 0

private lemma ι_dNext (n : ℕ) (p : J → ℕ) (hp : ∑ j, p j = n) :
    t.ι K n p hp ≫ dNext n (t.homotopyHom f i h) = ∑ k, t.termL f i h n p k := by
  obtain _ | m := n
  · rw [Homotopy.dNext_zero_chainComplex, comp_zero]
    refine (Finset.sum_eq_zero fun k _ => dite_eq_right fun hk => hk.1 ?_).symm
    exact (Finset.sum_eq_zero_iff.1 hp) k (Finset.mem_univ k)
  · rw [Homotopy.dNext_succ_chainComplex, ← Category.assoc, t.ι_d, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : ∑ j, lowerDegree p k j = m
    · have hk' := (sum_lowerDegree_eq_iff hp k).1 hk
      have hq : ∑ j, raise i (lowerDegree p k) j = m + 1 := by rw [sum_raise, hk]
      rw [dite_eq_left hk, termL, dite_eq_left ⟨by omega, hq⟩, Preadditive.zsmul_comp,
        Category.assoc, homotopyHom, ι_desc, dite_eq_left hq, Preadditive.comp_zsmul, smul_smul,
        F.map_comp, Category.assoc]
    · have hk' := mt (sum_lowerDegree_eq_iff hp k).2 hk
      rw [dite_eq_right hk, zero_comp, termL, dite_eq_right fun hq => hk' (by omega)]

private lemma ι_prevD (n : ℕ) (p : J → ℕ) (hp : ∑ j, p j = n) :
    t.ι K n p hp ≫ prevD n (t.homotopyHom f i h) = ∑ k, t.termR f i h n p k := by
  have hq : ∑ j, raise i p j = n + 1 := by rw [sum_raise, hp]
  rw [Homotopy.prevD_chainComplex, ← Category.assoc, homotopyHom, ι_desc, dite_eq_left hq,
    Preadditive.zsmul_comp, Category.assoc, t.ι_d, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [termR]
  split_ifs
  · rw [Preadditive.comp_zsmul, smul_smul, F.map_comp, Category.assoc]
  · rw [comp_zero, smul_zero]

private lemma termL_add_termR (n : ℕ) (p : J → ℕ) (hp : ∑ j, p j = n) {k : J} (hk : k ≠ i) :
    t.termL f i h n p k + t.termR f i h n p k = 0 := by
  have e := lowerDegree_raise i p hk
  by_cases h₀ : p k = 0
  · rw [termL, dite_eq_right fun hq => hq.1 h₀, termR, dite_eq_right fun hq => ?_, add_zero]
    have := (sum_lowerDegree_eq_iff (p := raise i p) (m := n) (by rw [sum_raise, hp]) k).1 hq
    rw [raise, Function.update_of_ne hk] at this
    omega
  have hq : ∑ j, lowerDegree (raise i p) k j = n := by
    refine (sum_lowerDegree_eq_iff (by rw [sum_raise, hp]) k).2 ?_
    rw [raise, Function.update_of_ne hk]
    omega
  have hq' : ∑ j, raise i (lowerDegree p k) j = n := by rw [← e, hq]
  rw [termL, dite_eq_left ⟨h₀, hq'⟩, termR, dite_eq_left hq]
  have h₁ := t.map_comp_ι_congr L e rfl hq hq'
    (homMap f i h p ≫ partialDifferential L (raise i p) k)
    (partialDifferential K p k ≫ homMap f i h (lowerDegree p k)) fun j => by
      by_cases hj : j = i
      · subst hj
        simpa [homMap, partialDifferential, hk.symm] using comp_XIsoOfEq h.hom _ _
      · by_cases hj' : j = k
        · subst hj'
          simp [homMap, partialDifferential, hj, HomologicalComplex.XIsoOfEq_hom_naturality]
        · simp [homMap, partialDifferential, hj, hj', HomologicalComplex.XIsoOfEq_hom_naturality]
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at h₁
  rw [h₁, ← add_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [← sum_lt_lowerDegree p hk h₀, raise, sum_lt_update p hk.le, pow_succ]
    ring
  · rw [sum_lt_raise i p hk, lowerDegree, sum_lt_update p hk.le, pow_succ]
    ring

variable (hF : IsMultiAdditive F)

include hF in
private lemma termL_add_termR_self (n : ℕ) (p : J → ℕ) (hp : ∑ j, p j = n) :
    t.termL f i h n p i + t.termR f i h n p i +
        F.map (fun j => (Function.update f i g j).f (p j)) ≫ t.ι L n p hp =
      F.map (fun j => (f j).f (p j)) ≫ t.ι L n p hp := by
  let φ : termFamily K p ⟶ termFamily L p := fun j => (f j).f (p j)
  have h₀ (x : (K i).X (p i) ⟶ (L i).X (p i)) (y) : F.map (Function.update φ i (x + y)) =
    F.map (Function.update φ i x) + F.map (Function.update φ i y) := hF _ _ φ i x y
  have hg : F.map (fun j => (Function.update f i g j).f (p j)) =
      F.map (Function.update φ i (g.f (p i))) := by
    refine congrArg F.map (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, φ]
  have hf : F.map (fun j => (f j).f (p j)) = F.map (Function.update φ i ((f i).f (p i))) :=
    congrArg F.map (Function.update_eq_self i φ).symm
  have hs (a : ℕ) : (-1 : ℤ) ^ a * (-1) ^ a = 1 := by rw [← mul_pow]; simp
  have hR : t.termR f i h n p i =
      F.map (Function.update φ i (prevD (p i) h.hom)) ≫ t.ι L n p hp := by
    have hq : ∑ j, lowerDegree (raise i p) i j = n := by rw [lowerDegree_raise_self, hp]
    have h₁ := t.map_comp_ι_congr L (lowerDegree_raise_self i p) rfl hq hp
      (homMap f i h p ≫ partialDifferential L (raise i p) i)
      (Function.update φ i (prevD (p i) h.hom)) fun j => by
        by_cases hj : j = i
        · subst hj
          have := prevD_eq h.hom (j := p j) (j' := raise j p j) (by simp)
          simp [homMap, partialDifferential, this]
        · simp [homMap, partialDifferential, hj, φ]
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at h₁
    rw [termR, dite_eq_left hq, h₁, raise, sum_lt_update p le_rfl, hs, one_smul]
  have hL : t.termL f i h n p i =
      F.map (Function.update φ i (dNext (p i) h.hom)) ≫ t.ι L n p hp := by
    by_cases hi : p i = 0
    · rw [termL, dite_eq_right fun hq => hq.1 hi, hF.map_eq_zero _ i, zero_comp]
      rw [Function.update_self, dNext_eq_zero]
      rw [hi]
      simp
    · have e : raise i (lowerDegree p i) = p := by
        funext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      have hq : ∑ j, raise i (lowerDegree p i) j = n := by rw [e, hp]
      have h₁ := t.map_comp_ι_congr L e rfl hq hp
        (partialDifferential K p i ≫ homMap f i h (lowerDegree p i))
        (Function.update φ i (dNext (p i) h.hom)) fun j => by
          by_cases hj : j = i
          · subst hj
            have h₂ := dNext_eq h.hom (i := p j) (i' := lowerDegree p j j) (by simp; omega)
            have h₃ := comp_XIsoOfEq h.hom (Eq.refl (lowerDegree p j j)) (congrFun e j)
            rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] at h₃
            rw [Function.update_self, h₂, ← h₃]
            simp only [homMap, partialDifferential, Pi.comp_apply, dite_true, Category.assoc]
          · simp [homMap, partialDifferential, hj, φ, HomologicalComplex.XIsoOfEq_hom_naturality]
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at h₁
      rw [termL, dite_eq_left ⟨hi, hq⟩, h₁, lowerDegree, sum_lt_update p le_rfl, hs, one_smul]
  rw [hg, hf, hL, hR, h.comm (p i), h₀, h₀, Preadditive.add_comp, Preadditive.add_comp]

/-- A homotopy in one variable gives a homotopy between the maps of total complexes. -/
noncomputable def mapHomotopyUpdate :
    Homotopy (T.map f) (T.map (Function.update f i g)) where
  hom := t.homotopyHom f i h
  zero m n hmn := t.hom_ext fun p hp => by
    rw [homotopyHom, ι_desc, comp_zero, dite_eq_right fun hq => hmn ?_]
    rw [sum_raise, hp] at hq
    exact hq
  comm n := t.hom_ext fun p hp => by
    rw [Preadditive.comp_add, Preadditive.comp_add, ι_dNext, ι_prevD, ← Finset.sum_add_distrib,
      Finset.sum_eq_single i (fun k _ hk => t.termL_add_termR f i h n p hp hk) (by simp),
      t.ι_map, t.ι_map]
    exact (t.termL_add_termR_self f i h hF n p hp).symm

end Homotopy

include t in
/-- The total complex functor sends families of homotopic chain maps to homotopic chain maps. -/
theorem nonempty_homotopy_map (hF : IsMultiAdditive F) {f g : K ⟶ L}
    (h : ∀ j, Homotopy (f j) (g j)) : Nonempty (Homotopy (T.map f) (T.map g)) := by
  have key (s : Finset J) : Nonempty (Homotopy (T.map f) (T.map fun j => if j ∈ s then g j
      else f j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.ofEq (congrArg T.map (by simp))⟩
    | insert i s hi ih =>
      let f' : K ⟶ L := fun j => if j ∈ s then g j else f j
      have h' : Homotopy (f' i) (g i) := (Homotopy.ofEq (ite_eq_right hi)).trans (h i)
      refine ⟨ih.some.trans ((t.mapHomotopyUpdate f' i h' hF).trans (.ofEq (congrArg T.map ?_)))⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [f', hj]
  simpa using key Finset.univ

end TotalComplexData

end HigherAlgebra.MultiAdditive
