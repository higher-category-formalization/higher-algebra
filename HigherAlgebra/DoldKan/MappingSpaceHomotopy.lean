module

public import HigherAlgebra.DoldKan.MappingSpaceFamilies
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Homotopies of normalized families of maps

Let `X` be a simplicial object of an additive category `A` and let `L` be a chain complex in degrees
`≥ 0`. Let `f` and `g` be normalized families of maps from `X` to `L`, indexed by the simplices of a
simplicial set `K`. A `MapFamily.Homotopy f g` is a family of maps `X _⦋m⦌ ⟶ L.X (m + 1)`, one for
each `m`-simplex of `K`, that kills degeneracies and satisfies the equation of a chain homotopy. We
show that it gives a simplicial homotopy between the corresponding maps from `K` to the simplicial
set of maps from `X` to `Γ₀.obj L`.

The homotopy is a family `MapFamily.Homotopy.cylinder` indexed by the simplices of `K ⊗ Δ[1]`. Its
value at `(k, s)` is the value of `g` if `s` begins with `1`, and the value of `f` if `s` begins
with `0, 0`. If `s` begins with `0, 1`, then the value of `f` is corrected by the homotopy on the
face of `k` opposite to the first vertex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicTopology.DoldKan
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan.MapFamily

variable {A : Type u} [Category.{v} A] [Preadditive A] {K : SSet.{v}} {X : SimplicialObject A}
  {L : ChainComplex A ℕ}

/-- A chain homotopy between two normalized families of maps. -/
structure Homotopy (f g : MapFamily K X L) where
  /-- The map of a simplex. -/
  val (m : ℕ) (k : K _⦋m⦌) : X _⦋m⦌ ⟶ L.X (m + 1)
  /-- The homotopy kills degeneracies. -/
  σ_val (m : ℕ) (k : K _⦋m⦌) (j : Fin (m + 1)) : X.σ j ≫ val (m + 1) (K.σ j k) = 0
  /-- The equation of a homotopy in degree `0`. -/
  val_d_zero (k : K _⦋0⦌) : val 0 k ≫ L.d 1 0 = g.val 0 k - f.val 0 k
  /-- The equation of a homotopy in positive degrees. -/
  val_d_succ (m : ℕ) (k : K _⦋m + 1⦌) : val (m + 1) k ≫ L.d (m + 2) (m + 1) =
    g.val (m + 1) k - f.val (m + 1) k -
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i ≫ val m (K.δ i k)

namespace Homotopy

variable {f g : MapFamily K X L} (H : Homotopy f g)

/-- The correction term on the simplices of `Δ[1]` that begin with `0`. -/
def correction : ∀ m : ℕ, K _⦋m⦌ → (Δ[1] : SSet.{v}) _⦋m⦌ → (X _⦋m⦌ ⟶ L.X m)
  | 0, _, _ => 0
  | m + 1, k, s => if s 1 = 1 then X.δ 0 ≫ H.val m (K.δ 0 k) else 0

private theorem σ_correction (m : ℕ) (k : K _⦋m⦌) (s : (Δ[1] : SSet.{v}) _⦋m⦌)
    (j : Fin (m + 1)) (hs : s 0 = 0) :
    X.σ j ≫ H.correction (m + 1) (K.σ j k) (Δ[1].σ j s) = 0 := by
  rw [correction]
  split_ifs with h
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · exact absurd (hs.symm.trans h) (by decide)
    · cases m with
      | zero => exact j.elim0
      | succ m =>
        have h₁ : K.δ 0 (K.σ j.succ k) = K.σ j (K.δ 0 k) :=
          K.δ_comp_σ_of_le_apply (i := 0) (Fin.zero_le _) k
        have h₂ : X.σ j.succ ≫ X.δ 0 = X.δ 0 ≫ X.σ j :=
          X.δ_comp_σ_of_le (i := 0) (Fin.zero_le _)
        rw [reassoc_of% h₂, h₁, H.σ_val, comp_zero]
  · exact comp_zero

private theorem sum_correction_of_eq_one (m : ℕ) (k : K _⦋m + 1⦌) (s : (Δ[1] : SSet.{v}) _⦋m + 1⦌)
    (hs : s 1 = 1) :
    H.correction (m + 1) k s ≫ L.d (m + 1) m =
      X.δ 0 ≫ (g.val m (K.δ 0 k) - f.val m (K.δ 0 k)) + ∑ j : Fin (m + 1),
        (-1 : ℤ) ^ (j.succ : ℕ) • X.δ j.succ ≫ H.correction m (K.δ j.succ k) (Δ[1].δ j.succ s) := by
  rw [correction, ite_eq_left hs, Category.assoc]
  cases m with
  | zero => rw [H.val_d_zero]; simp [correction]
  | succ m =>
    rw [H.val_d_succ, Preadditive.comp_sub, sub_eq_add_neg, Preadditive.comp_sum,
      ← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hs' : (Δ[1] : SSet.{v}).δ j.succ s 1 = 1 := by
      have : s 1 ≤ (Δ[1] : SSet.{v}).δ j.succ s 1 :=
        SSet.stdSimplex.monotone_apply s
          (Fin.one_le_of_ne_zero (Fin.succAbove_ne_zero _ one_ne_zero))
      lia
    have h₁ : K.δ 0 (K.δ j.succ k) = K.δ j (K.δ 0 k) := K.δ_comp_δ_apply (i := 0) (Fin.zero_le _) k
    have h₂ : X.δ j.succ ≫ X.δ 0 = X.δ 0 ≫ X.δ j := X.δ_comp_δ (i := 0) (Fin.zero_le _)
    rw [correction, ite_eq_left hs', h₁, reassoc_of% h₂, Preadditive.comp_zsmul, Fin.val_succ,
      pow_succ, mul_neg_one, neg_smul]

private theorem sum_correction_of_eq_zero (m : ℕ) (k : K _⦋m + 1⦌) (s : (Δ[1] : SSet.{v}) _⦋m + 1⦌)
    (hs : s 1 = 0) :
    X.δ 0 ≫ H.correction m (K.δ 0 k) (Δ[1].δ 0 s) + ∑ j : Fin (m + 1),
      (-1 : ℤ) ^ (j.succ : ℕ) • X.δ j.succ ≫ H.correction m (K.δ j.succ k) (Δ[1].δ j.succ s) =
        0 := by
  cases m with
  | zero => simp [correction]
  | succ m =>
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have h₀ : (Δ[1] : SSet.{v}).δ (Fin.succ 0) s 1 = (Δ[1] : SSet.{v}).δ 0 s 1 := rfl
      have h₁ : K.δ 0 (K.δ (Fin.succ 0) k) = K.δ 0 (K.δ 0 k) := K.δ_comp_δ_apply (i := 0) le_rfl k
      have h₂ : X.δ (Fin.succ 0) ≫ X.δ 0 = X.δ 0 ≫ X.δ 0 :=
        X.δ_comp_δ (n := m) (i := 0) le_rfl
      rw [correction, correction, h₀]
      split_ifs
      · rw [reassoc_of% h₂, h₁]; simp
      · simp
    · intro j _
      have h : (Δ[1] : SSet.{v}).δ j.succ.succ s 1 = 0 := hs
      rw [correction, ite_eq_right (by rw [h]; decide), comp_zero, smul_zero]

/-- The family of the homotopy, indexed by the simplices of `K ⊗ Δ[1]`. -/
def cylinder : MapFamily (K ⊗ Δ[1]) X L where
  val m x := if x.2 0 = 1 then g.val m x.1 else f.val m x.1 + H.correction m x.1 x.2
  σ_val m x j := by
    obtain ⟨k, s⟩ := x
    have h : (Δ[1] : SSet.{v}).σ j s 0 = s 0 := congrArg s (Fin.predAbove_right_zero (i := j))
    change X.σ j ≫ (if (Δ[1] : SSet.{v}).σ j s 0 = 1 then g.val _ (K.σ j k) else
      f.val _ (K.σ j k) + H.correction _ (K.σ j k) (Δ[1].σ j s)) = 0
    rw [h]
    split_ifs with h'
    · exact g.σ_val m k j
    · rw [Preadditive.comp_add, f.σ_val, H.σ_correction m k s j (by lia), add_zero]
  val_d m x := by
    obtain ⟨k, s⟩ := x
    change (if s 0 = 1 then g.val _ k else f.val _ k + H.correction _ k s) ≫ _ =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i ≫ (if (Δ[1] : SSet.{v}).δ i s 0 = 1 then
        g.val _ (K.δ i k) else f.val _ (K.δ i k) + H.correction _ (K.δ i k) (Δ[1].δ i s))
    have h₀ : (Δ[1] : SSet.{v}).δ 0 s 0 = s 1 := rfl
    have h₁ (j : Fin (m + 1)) : (Δ[1] : SSet.{v}).δ j.succ s 0 = s 0 := rfl
    rw [Fin.sum_univ_succ, h₀]
    simp only [h₁]
    have hs : s 0 ≤ s 1 := SSet.stdSimplex.monotone_apply s (Fin.zero_le _)
    by_cases h : s 0 = 1
    · have h' : s 1 = 1 := by lia
      simp only [ite_eq_left h, ite_eq_left h']
      rw [g.val_d, Fin.sum_univ_succ]
    · simp only [ite_eq_right h, Preadditive.comp_add, smul_add, Finset.sum_add_distrib,
        Preadditive.add_comp]
      rw [f.val_d, Fin.sum_univ_succ]
      by_cases h' : s 1 = 1
      · rw [ite_eq_left h', H.sum_correction_of_eq_one m k s h', Preadditive.comp_sub]
        simp only [Fin.val_zero, pow_zero, one_smul]
        abel
      · have := H.sum_correction_of_eq_zero m k s (by lia)
        rw [ite_eq_right h', correction, ite_eq_right h', zero_comp, add_zero, Preadditive.comp_add]
        simp only [Fin.val_zero, pow_zero, one_smul]
        rw [add_add_add_comm, this, add_zero]

/-- A chain homotopy between normalized families gives a simplicial homotopy between the
corresponding maps to the mapping space. -/
theorem exists_homotopy [HasFiniteCoproducts A] {f g : K ⟶ (X ⟶[SSet.{v}] Γ₀.obj L)}
    (H : Homotopy (mapFamilyEquiv X L K f) (mapFamilyEquiv X L K g)) :
    ∃ F : K ⊗ Δ[1] ⟶ (X ⟶[SSet.{v}] Γ₀.obj L), SSet.ι₀ ≫ F = f ∧ SSet.ι₁ ≫ F = g := by
  refine ⟨(mapFamilyEquiv X L _).symm H.cylinder, ?_, ?_⟩ <;>
    refine (mapFamilyEquiv X L K).injective (MapFamily.ext (funext₂ fun m k => ?_)) <;>
    rw [mapFamilyEquiv_comp, Equiv.apply_symm_apply]
  · refine (add_eq_left (a := (mapFamilyEquiv X L K f).val m k)).2 ?_
    cases m with
    | zero => rfl
    | succ m => rfl
  · rfl

end Homotopy

end HigherAlgebra.DoldKan.MapFamily
